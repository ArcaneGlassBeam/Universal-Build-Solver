// The search: finds the best build and proves nothing beats it.
//
// HOW IT WORKS
// 1. Ceiling. Put a price on every rule (so much goal per point of Defense, and so on) and the best
//    build splits into independent choices: the best chest, the best legs, the best three accessories,
//    the best jewel. For ANY prices the sum of those is a ceiling on the goal. A tiny linear program
//    finds the prices with the lowest ceiling. What Atlantean adds is worked out exactly per piece.
// 2. Shortlist. With those prices, using a piece other than the best one costs a known amount. Pieces
//    that would drop the ceiling below the target can't be in a build that reaches it, and neither can
//    pieces that are never better than three others. That leaves about 100 of 580,000 in the default search.
// 3. Branch. Fix the chest, find new prices for what is left, shortlist again, and so on for legs and
//    shield. The accessories come last and are tried against 16 sets of prices at once ("lanes"): each
//    set gives a ceiling, and one below the target is enough to move on. A few instructions per piece.
// 4. Jewels. Once the pieces are fixed, count jewels. A fused jewel is two halves, rounded down, so
//    count halves first (few kinds) and pair them up after. Jewels come in steps, so whatever a rule
//    gets beyond its minimum is wasted and comes off the ceiling. Most sets of pieces fail here.
// 5. The site adds each slot up in floating point, so 3 x 11.2 can show as 33.5. What survives is
//    filled slot by slot with the site's own math, in every order that shows something different.
//
// The proof needs every ceiling to be a true one, so all rounding here goes in the safe direction.
// The first target is the ceiling itself; if nothing reaches it the target drops, further every time.
//
// With tight rules the best build can be far below the ceiling, and going down that far takes long.
// So after a quarter of a second half the threads go out hunting: simulated annealing over the pieces,
// with steps 3 to 5 to judge them. It finds good builds in seconds but proves nothing. What it finds
// becomes the target of the rest of the search, which then only has to prove that nothing beats it.
#pragma once
#include "engine.hpp"
#include <atomic>
#include <bit>
#include <chrono>
#include <cstring>
#include <condition_variable>
#include <deque>
#include <functional>
#include <limits>
#include <mutex>
#include <random>
#include <optional>
#include <thread>
#include <unordered_map>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

constexpr int EP = NS;                                      // stands for EP where a stat is expected
constexpr double INF = std::numeric_limits<double>::infinity();
using Clock = std::chrono::steady_clock;

// =================================================================== what to search for
struct Limits {
    std::vector<std::pair<int, double>> v;                  // in the order they were given
    const double* find(int s) const { for (auto& x : v) if (x.first == s) return &x.second; return nullptr; }
    void set(int s, double x) { for (auto& y : v) if (y.first == s) { y.second = x; return; } v.emplace_back(s, x); }
    void erase(int s) { std::erase_if(v, [&](auto& x) { return x.first == s; }); }
};

struct Ask {
    std::vector<std::pair<int, Frac>> goal = {{POW, {1, 1}}};                           // stat or EP -> weight
    Limits low{{{DEF, 1000}, {DEX, 200}, {SIZ, 200}, {EP, 1100}}}, high;                // EP must be ABOVE its minimum
    bool shields = false, class_gear = false, warded = false;
    std::optional<std::vector<int>> magics, styles;         // nothing: pick the best
    double drawback = 0;
    int insanity = 0, tier = 5;
    std::vector<std::set<int>> force;                       // one set of items (by index) per forced name
    std::set<int> ban;
    bool atlantean() const { return warded || insanity > 0; }
};

struct Units { i64 k[NS] = {}; double per = 1; };           // whole-number weights: value = units / per

inline Units to_units(const Frac (&w)[NS]) {
    i64 size = 1, share = 0; Units u;
    for (auto& x : w) size = std::lcm(size, x.d);
    for (int s = 0; s < NS; s++) { u.k[s] = w[s].n * (size / w[s].d); share = std::gcd(share, u.k[s]); }
    if (!share) share = 1;
    for (auto& x : u.k) x /= share;
    u.per = double(10 * size) / double(share);
    return u;
}
inline Units goal_units(const Engine& eng, const Ask& ask) {
    Frac w[NS];
    for (auto& [s, x] : ask.goal) {
        if (s != EP) w[s] = w[s] + x;
        else for (int k = 0; k < NS; k++) w[k] = w[k] + x * eng.ep_exact[k];
    }
    return to_units(w);
}
inline Units ep_units(const Engine& eng) {
    i64 size = 1; Units u;
    for (auto& x : eng.ep_exact) size = std::lcm(size, x.d);
    for (int s = 0; s < NS; s++) u.k[s] = eng.ep_exact[s].n * (size / eng.ep_exact[s].d);
    u.per = double(10 * size);
    return u;
}
/// Smallest EP in units that shows as more than value, or the largest that shows as at most value.
inline i64 ep_limit(double per, double value, bool above) {
    auto shown = [&](i64 k) { return std::floor(double(k) / per * 100 + 0.5) / 100; };
    i64 k = i64(std::floor(value * per)) - 2;
    while (shown(k) <= value) k++;
    return above ? k : k - 1;
}
inline i64 in_units(const Units& u, const Totals& t) {
    i64 v = 0;
    for (int s = 0; s < NS; s++) v += u.k[s] * t.tenths[s];
    return v;
}

struct Kit { Points points{}; std::vector<int> magics, styles; };                       // what the player needs for a build
inline Kit kit_for(const Engine& eng, const Ask& ask, const Slots& build) {
    std::map<std::string, int> mag, sty; bool spirit = false; Kit k;
    for (auto& p : build) {
        if (!p) continue;
        const Item& it = eng.items[p.item];
        if (it.magic >= 0) mag[eng.magics[it.magic].id] = it.magic;
        if (it.style >= 0) sty[eng.styles[it.style].id] = it.style;
        spirit |= it.type == SPIRIT;
    }
    if (ask.magics) k.magics = *ask.magics; else for (auto& [id, v] : mag) k.magics.push_back(v);
    if (ask.styles) k.styles = *ask.styles; else for (auto& [id, v] : sty) k.styles.push_back(v);
    k.points = eng.points_for(int(k.magics.size()), int(k.styles.size()), spirit);
    return k;
}

/// Rebuilds the build with the site's math. Returns everything wrong with it, normally nothing.
inline std::vector<std::string> check(const Engine& eng, const Ask& ask, const Slots& build) {
    std::vector<std::string> out;
    Kit kit = kit_for(eng, ask, build);
    Totals t = eng.total(build, kit.points);
    auto value = [&](int s) { return s == EP ? t.ep : t.tenths[s] / 10.0; };
    auto name = [](int s) { return std::string(s == EP ? "EP" : STATS[s]); };
    for (auto [s, v] : ask.low.v) if (!(s == EP ? t.ep > v : value(s) >= v)) out.push_back(name(s) + " too low");
    for (auto [s, v] : ask.high.v) if (value(s) > v) out.push_back(name(s) + " too high");
    for (auto& why : eng.problems(build, kit.magics, kit.styles)) for (auto& w : why) out.push_back(w);
    double bad = 0, good = 0;
    std::set<int> used;
    for (auto& p : build) {
        if (!p) continue;
        const Item& it = eng.items[p.item];
        used.insert(p.item);
        Bag b = eng.slot_total(p);
        bad += b.get(INS); good += b.get(WAR);
        if (int(p.jewels.size()) > it.sockets + (p.modifier == eng.gilded)) out.push_back("too many jewels");
        auto lv = eng.item_levels(it);
        if (std::find(lv.begin(), lv.end(), p.level) == lv.end()) out.push_back("wrong item level");
        for (auto& j : p.jewels) if (j.tier > ask.tier || (j.fused >= 0 && j.fused_tier > ask.tier)) out.push_back("jewel tier");
        if (ask.ban.count(p.item)) out.push_back("banned item");
        if (!ask.class_gear && it.type != NORMAL) out.push_back("class gear");
        if (p.modifier >= 0 && std::find(it.valid.begin(), it.valid.end(), p.modifier) == it.valid.end()) out.push_back("modifier");
        if (p.faction >= 0 && std::find(it.valid.begin(), it.valid.end(), 100 + p.faction) == it.valid.end()) out.push_back("faction");
    }
    for (auto& ids : ask.force)
        if (std::none_of(ids.begin(), ids.end(), [&](int i) { return used.count(i) > 0; })) out.push_back("forced item missing");
    if (bad - (ask.warded ? good : 0) > ask.insanity) out.push_back("insanity");
    if (t.tenths[DRA] / 10.0 > ask.drawback) out.push_back("drawback");
    if (!ask.shields && build[5]) out.push_back("shield");
    return out;
}

// =================================================================== small tools
/// std::sort for lists of a handful, which it is slow at.
template <class T, class Before>
void sort_few(T* from, T* to, Before before) {
    for (T* a = from + (from != to); a < to; a++) {
        T x = *a; T* b = a;
        for (; b > from && before(x, b[-1]); b--) *b = b[-1];
        *b = x;
    }
}
template <class T> struct Aligned {
    using value_type = T;
    Aligned() = default;
    template <class U> Aligned(const Aligned<U>&) {}
    T* allocate(size_t n) { return static_cast<T*>(::operator new(n * sizeof(T), std::align_val_t(64))); }
    void deallocate(T* p, size_t) { ::operator delete(p, std::align_val_t(64)); }
    bool operator==(const Aligned&) const { return true; }
};
using Table = std::vector<double, Aligned<double>>; using Floats = std::vector<float, Aligned<float>>;

// Eight numbers at a time. One instruction each with AVX-512; without it the compiler splits them up.
using V8 = double __attribute__((vector_size(64)));
inline V8 load(const double* p) { return *reinterpret_cast<const V8*>(p); }             // p must be aligned to 64 bytes
inline void store(double* p, V8 x) { *reinterpret_cast<V8*>(p) = x; }
inline V8 load(const float* p) { using F8 = float __attribute__((vector_size(32))); return __builtin_convertvector(*reinterpret_cast<const F8*>(p), V8); }
using S16 = short __attribute__((vector_size(32)));
inline bool none(S16 mask) { const auto k = std::bit_cast<std::array<long long, 4>>(mask); return !(k[0] | k[1] | k[2] | k[3]); }
using F16 = float __attribute__((vector_size(64))); using I16 = int __attribute__((vector_size(64)));                  // sixteen at a time
inline F16& sixteen(float* p) { return *reinterpret_cast<F16*>(p); }                    // p must be aligned to 64 bytes
inline const F16& sixteen(const float* p) { return *reinterpret_cast<const F16*>(p); }
inline V8 all(double x) { return x - V8{}; }
#ifdef __AVX512F__
inline V8 madd(V8 a, V8 b, V8 c) { return _mm512_fmadd_pd(a, b, c); }                   // a * b + c
inline unsigned below(V8 a, V8 b) { return _mm512_cmp_pd_mask(a, b, _CMP_LT_OQ); }      // one bit per a < b
inline V8 larger(V8 a, V8 b) { return _mm512_max_pd(a, b); }
inline V8 floored(V8 a) { return _mm512_floor_pd(a); }
inline double sum(V8 a) { return _mm512_reduce_add_pd(a); }
inline V8 without(V8 a, int k) { return _mm512_permutexvar_pd(_mm512_and_si512(_mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0), _mm512_set1_epi64(~k)), a); }   // number i & ~k for each i
#else
inline V8 madd(V8 a, V8 b, V8 c) { return a * b + c; }
inline unsigned below(V8 a, V8 b) { unsigned k = 0; for (int i = 0; i < 8; i++) k |= unsigned(a[i] < b[i]) << i; return k; }
inline V8 larger(V8 a, V8 b) { return a > b ? a : b; }
inline V8 floored(V8 a) { for (int i = 0; i < 8; i++) a[i] = std::floor(a[i]); return a; }
inline double sum(V8 a) { double t = 0; for (int i = 0; i < 8; i++) t += a[i]; return t; }
inline V8 without(V8 a, int k) { V8 b; for (int i = 0; i < 8; i++) b[i] = a[i & ~k]; return b; }
#endif

inline bool any(u64 __attribute__((vector_size(64))) x) {
#ifdef __AVX512F__
    return _mm512_test_epi64_mask(reinterpret_cast<__m512i>(x), reinterpret_cast<__m512i>(x));
#else
    u64 y = 0; for (int i = 0; i < 8; i++) y |= x[i];
    return y;
#endif
}

/// Which of 16 numbers are below the ones in b, one bit each
inline unsigned below(F16 a, F16 b) {
#ifdef __AVX512F__
    return _mm512_cmp_ps_mask(a, b, _CMP_LT_OQ);
#else
    unsigned k = 0; for (int i = 0; i < 16; i++) k |= unsigned(a[i] < b[i]) << i;
    return k;
#endif
}
/// The largest of 16 numbers
inline int largest(I16 a) {
#ifdef __AVX512F__
    return _mm512_reduce_max_epi32(reinterpret_cast<__m512i>(a));
#else
    int x = a[0]; for (int i = 1; i < 16; i++) x = std::max(x, a[i]);
    return x;
#endif
}
/// a + b, never rounded down, and a - b, never rounded up. Without AVX-512 by adding two units in the last place.
inline F16 sum_above(F16 a, F16 b) {
#ifdef __AVX512F__
    return _mm512_add_round_ps(a, b, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
#else
    const F16 x = a + b; return x + (x < 0 ? -x : x) * 0x1p-22f;
#endif
}
inline F16 gap_below(F16 a, F16 b) {
#ifdef __AVX512F__
    return _mm512_sub_round_ps(a, b, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
#else
    const F16 x = a - b; return x - (x < 0 ? -x : x) * 0x1p-22f;
#endif
}

/// The float next to a number, never lower than it, and the same for 16 numbers, never higher
inline float float_above(double x) { const float f = float(x); return double(f) < x ? std::nextafter(f, HUGE_VALF) : f; }
inline void floats_below(const double* a, float* out) {
#ifdef __AVX512F__
    for (int i = 0; i < 16; i += 8) _mm256_store_ps(out + i, _mm512_cvt_roundpd_ps(_mm512_load_pd(a + i), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC));
#else
    for (int i = 0; i < 16; i++) { out[i] = float(a[i]); if (double(out[i]) > a[i]) out[i] = std::nextafter(out[i], -HUGE_VALF); }
#endif
}

/// Swaps the rows and columns of a 16 x 16 table. to: the first row, `apart` floats to the next.
inline void turned(const float* from, float* to, size_t apart) {
    F16 a[16], b[16];
    for (int i = 0; i < 16; i++) a[i] = sixteen(from + 16 * i);
    for (int round = 0; round < 4; round++) {               // shuffling the cards perfectly four times does it
        for (int i = 0; i < 8; i++) {
            b[2 * i] = __builtin_shufflevector(a[i], a[i + 8], 0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23);
            b[2 * i + 1] = __builtin_shufflevector(a[i], a[i + 8], 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31);
        }
        for (int i = 0; i < 16; i++) a[i] = b[i];
    }
    for (int i = 0; i < 16; i++) sixteen(to + apart * size_t(i)) = a[i];
}

/// a . b, where n is a multiple of 8
[[gnu::always_inline]] inline double dot(const double* a, const double* b, int n) {
    V8 s = load(a) * load(b);
    for (int i = 8; i < n; i += 8) s = madd(load(a + i), load(b + i), s);
    return sum(s);
}

/// Are all 64 counts of a at most those of b?
inline bool within(const uint8_t* a, const uint8_t* b) {
#ifdef __AVX512BW__
    return !_mm512_cmpgt_epu8_mask(_mm512_load_si512(a), _mm512_load_si512(b));
#else
    int over = 0; for (int i = 0; i < 64; i++) over |= a[i] > b[i];
    return !over;
#endif
}

constexpr int MAXM = 28, MAXD = 40, MAXR = 48;              // rules, columns of a vector, rows of the linear program
constexpr double BIG = 1e5;                                 // most a rule's price can be

/// The linear program behind the ceiling: a revised simplex with the inverse written out. Rows are the
/// rules, then the sockets, then one per choice. Its answer is only used as a source of prices, and
/// the ceiling is worked out from those afterwards, so an inaccuracy here can't break a proof.
struct Simplex {
    int m = 0, R = 0;
    alignas(64) double inv[MAXR][MAXR];
    alignas(64) double x[MAXR], y[MAXR];
    int tag[MAXR];
    bool must[MAXR];

    void start(int m_, int blocks, const double* rhs, double pool, const bool* must_) {
        m = m_; R = m + 1 + blocks;
        for (int i = 0; i < R; i++) { std::fill(inv[i], inv[i] + (R + 7) / 8 * 8, 0.0); inv[i][i] = 1; tag[i] = -1; y[i] = 0; must[i] = false; }
        const double ease = 1 - 1e-6;                       // which of several equally good prices come out: those that are also best for rules a touch easier
        for (int c = 0; c < m; c++) {
            if (rhs[c] <= 0) { inv[c][c] = -1; x[c] = -rhs[c] * ease; }
            else { x[c] = rhs[c] * ease; y[c] = -BIG; }
        }
        x[m] = pool;
        for (int b = 0; b < blocks; b++) { x[m + 1 + b] = 1; if ((must[m + 1 + b] = must_[b])) y[m + 1 + b] = -BIG; }
    }
    /// Brings a column in if that improves the answer.
    bool enter(const double* a, double cost, int t, double tol) {
        double gain = cost;
        for (int i = 0; i < R; i++) gain -= y[i] * a[i];
        if (!(gain > tol)) return false;
        alignas(64) double d[MAXR];
        int r = -1; double best = INF;
        for (int i = 0; i < R; i++) {
            double s = 0;
            for (int j = 0; j < R; j++) s += inv[i][j] * a[j];
            d[i] = s;
        }
        for (int i = 0; i < R; i++)
            if (d[i] > 1e-9) {
                double q = x[i] / d[i];
                if (q < best - 1e-12 || (q <= best + 1e-12 && d[i] > d[r])) { best = std::min(best, q); r = i; }
            }
        if (r < 0) return false;
        double theta = std::max(0.0, x[r] / d[r]), p = 1 / d[r], up = gain * p;
        for (int j = 0; j < R; j++) y[j] += up * inv[r][j];
        for (int j = 0; j < R; j++) inv[r][j] *= p;
        for (int i = 0; i < R; i++) {
            if (i == r) continue;
            double f = d[i];
            if (f == 0) continue;
            for (int j = 0; j < R; j++) inv[i][j] -= f * inv[r][j];
            x[i] = std::max(0.0, x[i] - theta * f);
        }
        x[r] = theta; tag[r] = t;
        return true;
    }
    /// Prices must not have the wrong sign, nor be above BIG. True if one had to be put right.
    bool fix_signs(double tol) {
        alignas(64) double a[MAXR] = {};
        for (int i = 0; i < R; i++) {
            if (i < m) {
                if (y[i] > tol) { a[i] = -1; if (enter(a, 0, -1, tol)) return true; a[i] = 0; }
                else if (y[i] < -BIG - tol) { a[i] = 1; if (enter(a, -BIG, -1, tol)) return true; a[i] = 0; }
            } else if (must[i]) {
                if (y[i] < -BIG - tol) { a[i] = 1; if (enter(a, -BIG, -1, tol)) return true; a[i] = 0; }
            } else if (y[i] < -tol) { a[i] = 1; if (enter(a, 0, -1, tol)) return true; a[i] = 0; }
        }
        return false;
    }
};

struct Bound {
    double L = INF;                                         // the ceiling, scaled
    alignas(64) double ext[MAXD] = {};                      // 1, a price per rule, the value of a socket
    std::vector<std::pair<int, double>> jewels;             // how many of each jewel the linear program would use
};

struct Stats {                                              // for --stats
    std::atomic<long> scans{0}, lps{0}, nodes{0}, leaves{0}, steps{0}, unsure{0}, fills{0}, tries{0}, refused{0}, accepted{0}, moves{0};
};
inline Stats stats;

// =================================================================== the search itself
class Search {
public:
    struct Row { i64 a[NS] = {}; i64 b = 0; bool raw = false; };                        // sum of a x stat >= b, in tenths

    const Engine& eng; const Ask& ask;
    const bool real;                                        // no rounding at all: for the "before rounding" ceilings
    const int threads;
    Units goal;
    std::vector<Row> rows, given;                           // given: those that don't come from the ask
    Clock::time_point deadline;
    std::atomic<int> helpers{0};                            // threads that are out hunting: that many workers of run() take a break

    bool found = false, impossible = false;
    Slots best; double value = 0;                           // in goal units
    double bound = INF;                                     // nothing beats this
    std::function<void(const Slots&, double)> on_better;    // called with every build that beats the last, under the lock

    Search(const Engine& e, const Ask& a, bool real_, int threads_, Clock::time_point end, const Units& g, const std::vector<Row>& more = {})
        : eng(e), ask(a), real(real_), threads(threads_), goal(g), rows(more), given(more), deadline(end) { prepare(); }

    /// The ceiling with nothing decided yet, in goal units. False if the rules can't be met.
    bool ceiling() {
        if (impossible) return false;
        root_bound();
        if (root.L * gs + extra < lowest) { impossible = true; return false; }
        bound = std::min(bound, real ? root.L * gs + extra : std::floor((root.L + slip) * gs));
        return true;
    }

    struct Hunt;
    /// Where the search changes its method, because the usual one would take too long or too much memory. The tests set these low.
    static inline size_t wide_limit = 12000;                // pieces: with fewer, everything is compared with everything, and otherwise only with the same item
    static inline size_t first_look = 150;                  // pieces per slot that a linear program looks at first
    static inline int most_listed = 4096;                   // sets of jewels to keep for one set of pieces
    static inline long most_ways = 1000000;                 // to fill one slot. More than this doesn't fit in memory, so then there is no proof
    double rival = -INF;                                    // for the tests: a goal that seems to turn up elsewhere each time a set of pieces gets its jewels
    static inline long most_steps[2] = {50000, 1000000};    // for one set of pieces: before it gets better prices, and before it uses linear programs instead
    /// Finds the best build. start: one that is already known, to be beaten.
    void solve(const Slots* start = nullptr, double start_value = 0);
    /// Takes a build that something else found.
    void offer(const Slots& b, double got) {
        std::lock_guard l(lock);
        if (found && got <= value) return;
        found = true; best = b; value = got;
        if (next(got) > need.load()) set_need(next(got));
        if (value >= bound) stop = true;                    // it can't get any better
        if (on_better) on_better(b, got);
    }
    bool late() const { return stop.load(std::memory_order_relaxed) || Clock::now() > deadline; }
    bool out_of_time() { if (late()) stop = true; return stop.load(std::memory_order_relaxed); }
    bool proven() const { return impossible || (found && value >= bound); }

private:
    struct alignas(64) Variant {                            // an item with a level and a modifier
        double x[16] = {};                                  // ten times each stat, not rounded yet
        int item = 0, level = 0, at = 0, sockets = 0, block = 0, sub = 0;                // at: index of the level
        int mod = -1, faction = -1, gives = -1;
        uint8_t need = 0, bars = 6;                         // Atlantean: stats that must come from the enchant or the jewels,
        bool plain = true;                                  //   and the one that must not. plain: not Atlantean
        int zero = -1;                                      // Atlantean: a negative stat the jewels have to bring to exactly 0, so that it counts as missing
        u64 odd = 0;                                        // by enchant: can the jewels do that, here or by accident? Then every set of jewels needs a look
    };
    struct alignas(64) Charm { double x[16] = {}; int id = -1; uint8_t mask = 0; bool removes = false; };   // an enchant at some level
    struct Cand {                                           // a piece that made the shortlist
        int variant, enchant, block, name, sub, magic, style, sockets, type;
        bool tmpl, picky; uint8_t need, bars;               // picky: only works with the right jewels on it
        bool odd;                                           // Atlantean, and some jewels cancel a negative stat, which changes what it gives. See Variant::zero
        uint16_t edge;                                      // stats that sit right on a tenth, so noise can cost 0.1
        double x[NS];                                       // stats in tenths, without the jewels
        double part[4][NS];                                 // what the site adds up: before the jewels, enchant, modifier, faction
    };
    struct Jewel { Socketed def; double v[NS]; int x[NS]; uint8_t mask; };
    enum Block { B_CHEST, B_LEGS, B_SHIELD, B_REST, B_FORCED };                          // B_FORCED.. : one accessory slot each
    static constexpr int BLOCKS = 7;

    int m = 0;                                              // how many rules
    int D = 0, stride = 0;                                  // a piece as a vector: goal, rules, sockets, then a column per stat where
    int lesses = 0, less_stat[NS] = {};                     //   noise can help. stride: its length, rounded up to 8
    double gs = 1, rs[MAXM], rhs[MAXM], extra = 0, lowest = 0;
    double slip = 1e-9;                                     // room for float noise in a ceiling. Goals are whole numbers, so it can be generous
    double heaviest[MAXD] = {};                             // the most a build can have in each row, all signs taken as plus
    /// What float noise can add up to in a ceiling at these prices, as far as `slip` doesn't leave room for it: high prices need more.
    /// There are fewer than 128 roundings in a row, and each is off by at most 2^-53 of all the numbers together.
    double noise_at(const double* ext) const {
        if (real) return 0;
        double v = 0;
        for (int c = 0; c < D; c++) v += std::fabs(ext[c]) * heaviest[c];
        return std::max(0.0, v * 0x1p-46 - slip / 2);
    }
    alignas(64) double A[MAXM][16] = {}, G[16] = {};        // scaled
    // The site counts at most 6 warding and 5 insanity. The rows can't say that, so they hold what these are worth at best.
    bool capped[2] = {}; double cap[2] = {};                // warding, insanity: can there be more than that? In tenths
    double worth_of[MAXM + 1][2] = {};                      // what a tenth is worth in each row as long as it counts. The rows can have less, see scale_rows
    unsigned less = 0, relevant = 0;                        // stats where showing less can help; stats that matter
    int slots_in[BLOCKS] = {}; bool must[BLOCKS] = {};
    std::vector<int> block_of;                              // per item, -1 if not allowed
    std::vector<Variant> variants;
    std::vector<std::vector<Charm>> charms;                 // per level; the last one is for shields: no enchant
    std::map<std::array<int, 4>, int> by_def;               // gem, tier, fused with, its tier: which jewel
    int regular = 0;                                        // so many jewels are for all pieces. The rest are weaker ones that only odd pieces can need
    std::vector<Jewel> jewels; Table JU, JX;                // JU: each jewel as goal, rules, 0. JX: its stats
    std::vector<int> masks_used; int most_picky = 0;
    /// Some jewels, eight side by side, one row after the other: for the value of each at some prices.
    struct Tall {
        std::vector<int> id; Table row;
        void set(const Search& S, const std::vector<int>& list) {
            id = list; const size_t rows_ = size_t(S.m) + 1; row.assign((id.size() + 7) / 8 * 8 * rows_, -1e30);
            for (size_t k = 0; k < id.size(); k++) for (size_t c = 0; c < rows_; c++) row[(k / 8 * rows_ + c) * 8 + k % 8] = S.JU[size_t(id[k]) * S.stride + c];
            for (size_t k = id.size(); k % 8; k++) for (size_t c = 1; c < rows_; c++) row[(k / 8 * rows_ + c) * 8 + k % 8] = 0;
        }
        template <class Look> [[gnu::always_inline]] void each(int m, const double* ext, Look look) const {
            const double* at = row.data();
            for (size_t k = 0; k < id.size(); k += 8) {
                V8 s = load(at) * all(ext[0]); at += 8;
                for (int c = 1; c <= m; c++, at += 8) s = madd(load(at), all(ext[c]), s);
                look(k, s);
            }
        }
        void values(int m, const double* ext, double* jv) const { each(m, ext, [&](size_t k, V8 s) { for (size_t q = 0; q < 8 && k + q < id.size(); q++) jv[id[k + q]] = s[q]; }); }
        int best(int m, const double* ext, double& most) const {
            size_t at = size_t(-1); V8 high = all(most);
            each(m, ext, [&](size_t k, V8 s) { if (unsigned up = below(high, s)) { for (; up; up &= up - 1) { int q = std::countr_zero(up); if (s[q] > most) { most = s[q]; at = k + size_t(q); } } high = all(most); } });
            return at == size_t(-1) ? -1 : id[at];
        }
    } tall_core, tall_all;
    std::vector<int> jcore;                                 // the pool without jewels that never beat another, noise aside
    std::vector<int> jwide;                                 // the same for the pool and what picky pieces can use
    /// What jewels can add up to in a row, in steps of `1 / per`. next[k]: the least of those that is at least k. After the table: anything.
    struct Sums { double per = 0; std::vector<int> next; } sums_of[MAXD];                // per 0: no use
    std::vector<int> jall, jpool;                           // jewels in play: for picky pieces, and for the rest
    std::vector<int> jodd;                                  // for odd pieces: all that aren't too costly, because a weaker one can be the one that fits
    std::vector<Cand> cands; Table U;                       // U: each candidate as goal, rules, sockets
    struct alignas(16) Brief {                              // the little that the inner loops ask of it, close together
        int16_t name, group; uint8_t sub, sockets, need, bars, block; int8_t magic, style; bool arcanium, typed, tmpl, picky;
    };
    /// The mirrored pairs, see outdone(). Kinds: which item and level, which modifier and faction, which enchant
    struct Mirrors {
        struct alignas(64) One {                            // what most pairs need, in one cache line
            S16 about = {};                                 // the first 16 rows, scaled to 15000 at most and rounded down
            i64 rank = -4'000'000'000'000'000'000; int item = 0, extra = 0, enchant = 0;
            unsigned asks = 0;                              // of its jewels: a bit for the sockets, one for `bars` if picky, and `need`. It works with those of a piece that asks for all of that
        };
        struct Sum { unsigned edge = 0; std::array<int16_t, NS> made = {}; };              // made: which numbers the site adds up, per stat
        int extras = 0, enchants = 0; std::vector<One, Aligned<One>> of; std::vector<Sum> sum; std::vector<int> id;     // id: by the three kinds. What can't be used gets the last of `of`, which is never better
        Table cost;                                         // [stat * stride]: what a tenth less of a stat costs at most, by row
        Table gain;                                         // and what it brings
        int at(int item, int extra, int enchant) const { return id[(size_t(item) * extras + extra) * enchants + enchant]; }
    } mirrors;
    std::vector<Brief> brief;                               // group: two of a group can't be worn together. typed: Arcanium or fighting style
    Bound root; double root_block[BLOCKS] = {}, root_pair = 0; std::vector<double> root_v, root_mask;

    std::atomic<double> need{-INF}, bar{-INF};              // a build has to reach this to be of interest; the same as a ceiling, scaled
    void set_need(double goal_) { need = goal_; bar = bar_of(goal_); }
    std::atomic<bool> stop{false};
    long patience = std::numeric_limits<long>::max();       // steps to spend on filling the slots of one set of pieces. Only the hunt gives up early
    std::mutex lock;

    double next(double v) const { return real ? v + std::max(1e-6, std::fabs(v) * 1e-7) : v + 1; }
    bool hopeless(double L, double bar) const { return L < bar; }

    // --------------------------------------------------------------- setting up
    void prepare() {
        const Units ep = ep_units(eng);
        auto rule = [&](const Units& u, int sign, i64 b, bool raw = false) {
            Row r; r.raw = raw; r.b = b;
            for (int s = 0; s < NS; s++) r.a[s] = sign * u.k[s];
            rows.push_back(r);
        };
        auto only = [](int s) { Units u; u.k[s] = 1; return u; };
        for (auto [s, v] : ask.low.v)
            if (s == EP) rule(ep, 1, ep_limit(ep.per, v, true));
            else rule(only(s), 1, i64(std::ceil(v * 10 - 1e-6)));
        for (auto [s, v] : ask.high.v)
            if (s == EP) rule(ep, -1, -ep_limit(ep.per, v, false));
            else rule(only(s), -1, -i64(std::floor(v * 10 + 1e-6)));
        if (std::isfinite(ask.drawback) && ask.drawback > 0) rule(only(DRA), -1, -i64(std::floor(ask.drawback * 10 + 1e-6)));
        if (ask.atlantean()) {
            Row r; r.raw = true; r.a[INS] = -1; r.a[WAR] = ask.warded; r.b = -10 * i64(ask.insanity);
            rows.push_back(r);
        }
        m = int(rows.size());
        if (m > MAXM) die("Too many rules at once.");

        for (int s = 0; s < WAR; s++) {
            bool neg = goal.k[s] < 0, any = goal.k[s] != 0;
            for (auto& r : rows) { neg |= r.a[s] < 0; any |= r.a[s] != 0; }
            if (neg) less |= 1u << s;
            if (any) relevant |= 1u << s;
        }
        if (!real) for (int s = 0; s < WAR; s++) if (less >> s & 1) less_stat[lesses++] = s;
        D = m + 2 + lesses; stride = (D + 7) / 8 * 8;
        place_items();
        if (impossible) return;
        make_variants();
        make_jewels();
        find_odd();
        scale_rows();
    }

    bool allowed(const Item& it, int id) const {
        if (ask.ban.count(id) || (it.kind == SHIELD && !ask.shields)) return false;
        if (it.type != NORMAL) {
            if (!ask.class_gear) return false;
            const auto& mine = it.type == ARCANIUM ? ask.magics : ask.styles;
            if ((it.type == ARCANIUM || it.type == STRENGTH) && mine) {
                int own = it.type == ARCANIUM ? it.magic : it.style;
                if (it.tmpl ? !mine->empty() : std::find(mine->begin(), mine->end(), own) == mine->end()) return false;
            }
            const auto& other = it.type == ARCANIUM ? ask.styles : ask.magics;
            if ((it.type == ARCANIUM || it.type == STRENGTH) && !mine && !it.tmpl && other && other->size() > 1) return false;       // no room for another ability
        }
        auto levels = eng.item_levels(it);
        if (levels.empty()) return false;
        Bag top = eng.item_stats(it, levels[0]);
        return !(top.get(DRA) > ask.drawback || (top.get(INS) > 0 && !ask.atlantean()));
    }

    /// Decides which slot each item can go in. A forced item gets a slot to itself.
    void place_items() {
        slots_in[B_CHEST] = slots_in[B_LEGS] = 1; slots_in[B_SHIELD] = ask.shields; slots_in[B_REST] = 3;
        std::map<int, std::set<int>> wanted;                // by name; asking for the same name twice means both must hold
        for (auto& ids : ask.force) {
            if (ids.empty()) { impossible = true; return; }
            int name = eng.items[*ids.begin()].name_id;
            auto [at, fresh] = wanted.emplace(name, ids);
            if (!fresh) std::erase_if(at->second, [&](int i) { return !ids.count(i); });
        }
        std::map<int, int> own; int forced = 0, subs[3] = {};
        bool taken[4] = {};
        for (auto& [name, ids] : wanted) {
            if (ids.empty()) { impossible = true; return; }
            const Item& it = eng.items[*ids.begin()];
            int b = it.kind == CHEST ? B_CHEST : it.kind == LEGS ? B_LEGS : it.kind == SHIELD ? B_SHIELD : B_FORCED + forced;
            if (it.kind == ACC) {
                if (++forced > 3 || (it.sub && ++subs[it.sub] > 1)) { impossible = true; return; }
                slots_in[b] = 1; slots_in[B_REST]--;
            } else if (taken[it.kind] || !slots_in[b]) { impossible = true; return; }
            else taken[it.kind] = true;
            must[b] = true; own[name] = b;
        }
        block_of.assign(eng.items.size(), -1);
        for (size_t i = 0; i < eng.items.size(); i++) {
            const Item& it = eng.items[i];
            if (!allowed(it, int(i))) continue;
            int b = it.kind == CHEST ? B_CHEST : it.kind == LEGS ? B_LEGS : it.kind == SHIELD ? B_SHIELD : B_REST;
            auto at = own.find(it.name_id);
            if (at != own.end()) b = wanted[it.name_id].count(int(i)) ? at->second : -1;
            else if (must[b] || (b == B_REST && it.sub && subs[it.sub])) b = -1;
            block_of[i] = b;
        }
        for (int b = 0; b < BLOCKS; b++)
            if (must[b] && std::find(block_of.begin(), block_of.end(), b) == block_of.end()) impossible = true;
    }

    static void tenfold(const Bag& b, double* x) { for (int s = 0; s < NS; s++) x[s] = 10.0 * b.v[s]; }
    uint8_t mask_of(const double* x) const {
        uint8_t k = 0;
        for (size_t i = 0; i < eng.missing.size(); i++) if (x[eng.missing[i]] != 0) k |= uint8_t(1 << i);
        return k;
    }

    void make_variants() {
        std::map<int, int> level_at;
        for (size_t i = 0; i < eng.items.size(); i++) {
            if (block_of[i] < 0) continue;
            const Item& it = eng.items[i];
            auto levels = eng.item_levels(it);
            Bag top = eng.item_stats(it, levels[0]);
            bool negative = false;
            for (int k = 0; k < top.n; k++) negative |= top.v[top.order[k]] < 0;
            if (!less && !negative) levels.resize(1);       // with a maximum, weaker can be better
            for (int lv : levels) {
                Bag base = eng.item_stats(it, lv);
                Variant v;
                v.item = int(i); v.level = lv; v.sockets = it.sockets; v.block = block_of[i]; v.sub = it.sub;
                v.at = level_at.emplace(lv, int(level_at.size())).first->second;
                auto add = [&](const Bag& extra_, int mod, int faction) {
                    Variant w = v; Bag t = base; t.add(extra_);
                    tenfold(t, w.x); w.mod = mod; w.faction = faction; w.sockets += mod == eng.gilded;
                    variants.push_back(w);
                    return &variants.back();
                };
                add({}, -1, -1);
                bool can_atlantean = false;
                for (int id : it.valid) {
                    if (id >= 100) add(eng.faction_stats(id - 100, lv), -1, id - 100);
                    else if (id == eng.atlantean) can_atlantean = ask.atlantean();
                    else add(eng.modifier_stats(id, base, lv), id, -1);
                }
                if (!can_atlantean) continue;
                uint8_t have = mask_of(base.v), all = uint8_t((1 << eng.missing.size()) - 1);
                for (int f = -1; f < int(eng.factions.size()); f++) {
                    if (f >= 0 && std::find(it.valid.begin(), it.valid.end(), 100 + f) == it.valid.end()) continue;
                    Bag extra_ = f >= 0 ? eng.faction_stats(f, lv) : Bag{};
                    for (int k = 0; k <= int(eng.missing.size()); k++) {                 // one per stat it could give, then the fallback
                        bool last = k == int(eng.missing.size());
                        if (!last && (have >> k & 1)) continue;
                        int s = last ? POW : eng.missing[k];
                        Bag g = extra_; g.add(s, eng.essence(s, lv)); g.add(INS, 1);
                        Variant* w = add(g, eng.atlantean, f);
                        w->plain = false; w->gives = s; w->bars = last ? 6 : uint8_t(k);
                        w->need = uint8_t(~have & (last ? all : (1 << k) - 1) & all);
                        most_picky = std::max(most_picky, w->sockets);
                        if (last) break;
                    }
                    // A negative stat isn't missing, unless the jewels bring it to exactly 0
                    for (int k = 0; k < int(eng.missing.size()); k++) if (const int s = eng.missing[k]; base.get(s) < 0) {
                        Bag g = extra_; g.add(s, eng.essence(s, lv)); g.add(INS, 1);
                        Variant* w = add(g, eng.atlantean, f);
                        w->plain = false; w->gives = s; w->zero = k; w->need = uint8_t(~have & ((1 << k) - 1));
                    }
                }
            }
        }
        charms.resize(level_at.size() + 1);
        charms.back().push_back({});
        for (auto [lv, at] : level_at) {
            charms[at].push_back({});
            for (size_t e = 0; e < eng.enchants.size(); e++) {
                Charm c; Bag b = eng.enchant_stats(int(e), lv);
                tenfold(b, c.x); c.id = int(e); c.mask = mask_of(b.v); c.removes = eng.enchants[e].removes_atlantean;
                charms[at].push_back(c);
            }
        }
        for (auto& v : variants) if (v.block == B_SHIELD) v.at = int(charms.size()) - 1;
    }

    void make_jewels() {
        // Tiers scale every stat up, so only the best one matters, unless less can be better. (At very low
        // levels a bad jewel can round to nothing, which Atlantean would notice.)
        int worst = less || (ask.atlantean() && eng.level < 50) ? 0 : ask.tier;
        auto mask = [&](const Socketed& s) { return mask_of(eng.jewel(s).v); };
        if (worst && ask.atlantean()) for (int a = 0; a < int(eng.gems.size()); a++) {
            if (mask({a, 0, -1, 5}) != mask({a, worst, -1, 5})) worst = 0;
            for (int b = a; b < int(eng.gems.size()); b++) if (const int k = mask({a, ask.tier, b, ask.tier}); k != mask({a, 0, b, 0}) || k != mask({a, 0, b, ask.tier}) || k != mask({a, ask.tier, b, 0})) worst = 0;
        }
        std::map<std::array<int, NS>, int> seen;
        auto add = [&](const Socketed& s) {
            Jewel j; Bag b = eng.jewel(s); std::array<int, NS> key{}; bool any = false;
            for (int k = 0; k < NS; k++) { j.v[k] = b.v[k]; key[k] = j.x[k] = int(std::lround(b.v[k] * 10)); any |= key[k] != 0; }
            if (!any || b.v[DRA] > ask.drawback) return;
            auto [at, fresh] = seen.emplace(key, int(jewels.size()));
            if (!regular) by_def[{s.gem, s.tier, s.fused, s.fused < 0 ? 0 : s.fused_tier}] = at->second;
            if (!fresh) return;
            j.def = s; j.mask = mask_of(b.v);
            jewels.push_back(j);
        };
        for (int a = 0; a < int(eng.gems.size()); a++) {
            for (int t = ask.tier; t >= worst; t--) add({a, t, -1, 5});
            for (int b = a; b < int(eng.gems.size()); b++)
                for (int t = ask.tier; t >= worst; t--) for (int u = ask.tier; u >= worst; u--) add({a, t, b, u});
        }
        regular = int(jewels.size());
        bool odd = false; if (worst) each_negative([&](Variant&, size_t, int, double, double) { odd = true; return false; });
        if (odd)
            for (int a = 0; a < int(eng.gems.size()); a++) {
                for (int t = worst - 1; t >= 0; t--) add({a, t, -1, 5});
                for (int b = a; b < int(eng.gems.size()); b++) for (int t = ask.tier; t >= 0; t--) for (int u = ask.tier; u >= 0; u--) if (t < worst || u < worst) add({a, t, b, u});
            }
    }

    /// Goes through the negative stats of Atlantean pieces that jewels might bring to exactly 0, by enchant: item and enchant together
    /// must lack whole tenths. look(variant, enchant, stat, what the item has, what the enchant adds): go on?
    template <class Look> void each_negative(Look look) {
        std::vector<std::vector<Bag>> extra_(charms.size());                             // what the enchants add, by level
        int item = -1, level = -1; Bag base; bool negative = false;                      // most variants have the item of the one before
        for (auto& v : variants) if (!v.plain) {
            if (v.item != item || v.level != level) {
                item = v.item; level = v.level; base = eng.item_stats(eng.items[v.item], v.level); negative = false;
                for (int s : eng.missing) negative |= base.get(s) < 0;
            }
            if (!negative) continue;
            auto& adds = extra_[size_t(v.at)];
            if (adds.empty()) for (auto& c : charms[v.at]) adds.push_back(c.id >= 0 ? eng.enchant_stats(c.id, v.level) : Bag{});
            for (int k = v.zero < 0 ? 0 : v.zero; k < (v.zero < 0 ? v.bars < 6 ? int(v.bars) : int(eng.missing.size()) : v.zero + 1); k++) {
                const int s = eng.missing[size_t(k)]; const double has = base.get(s);
                if (has < 0) for (size_t e = 0; e < adds.size(); e++) if (!charms[v.at][e].removes) {
                    const double lack = -10 * (has + adds[e].get(s));
                    if (lack > -1e-6 && std::fabs(lack - std::round(lack)) < 1e-6 && !look(v, e, s, has, adds[e].get(s))) return;
                }
            }
        }
    }
    /// Which Atlantean pieces have a negative stat that some jewels bring to exactly 0? With these the site takes the stat for a missing one.
    void find_odd() {
        std::vector<double> one[NS];                        // what a jewel can add to each stat, sorted
        for (int s : eng.missing) {
            std::set<double> all_{0.0}; for (auto& j : jewels) all_.insert(j.v[s]);
            one[s].assign(all_.begin(), all_.end());
        }
        std::map<std::array<double, 4>, bool> known;
        auto can = [&](int s, double base, double enchant, int sockets) {                // adds up like the site: base, jewels, enchant
            auto [at, fresh] = known.try_emplace({double(s), base, enchant, double(sockets)}, false);
            if (!fresh) return at->second;
            auto go = [&](auto&& self, double x, int left) -> bool {
                if (x + enchant == 0) return true;
                if (!left || x + enchant > 0) return false;
                if (left > 1) { for (double v : one[s]) if (v > 0 && self(self, x + v, left - 1)) return true; return false; }
                for (auto k = std::lower_bound(one[s].begin(), one[s].end(), -enchant - x - 1e-6); k != one[s].end() && *k < -enchant - x + 1e-6; ++k) if (x + *k + enchant == 0) return true;
                return false;
            };
            return at->second = go(go, base, sockets);
        };
        each_negative([&](Variant& v, size_t e, int s, double has, double add) { v.odd |= u64(can(s, has, add, v.sockets)) << std::min<size_t>(e, 63); return true; });
        std::erase_if(variants, [](const Variant& v) { return v.zero >= 0 && !v.odd; });
        if (std::none_of(variants.begin(), variants.end(), [](const Variant& v) { return v.odd != 0; })) jewels.resize(size_t(regular));
    }
    static bool is_odd(const Variant& v, int charm) { return v.odd >> std::min(charm, 63) & 1; }
    /// The stat Atlantean gives with these jewels in this order, like in Engine::slot_total.
    int gives_with(const Cand& c, const int* js, int n) const {
        for (int s : eng.missing) { double x = c.part[0][s]; for (int k = 0; k < n; k++) x += jewels[size_t(js[k])].v[s]; if (x + c.part[1][s] == 0) return s; }
        return POW;
    }

    void scale_rows() {
        // The site caps warding and insanity. min(x, cap) is at most x, and at least x * cap / most.
        double most[2] = {}, per_kind[2][BLOCKS] = {};
        cap[0] = 10.0 * eng.cap_warding; cap[1] = 10.0 * eng.cap_insanity;
        double ward = 0;
        for (auto& c : charms) for (auto& e : c) ward = std::max(ward, e.x[WAR]);
        for (auto& v : variants) {
            per_kind[0][v.block] = std::max(per_kind[0][v.block], v.x[WAR] + (v.block == B_SHIELD ? 0 : ward));
            per_kind[1][v.block] = std::max(per_kind[1][v.block], v.x[INS]);
        }
        for (int k = 0; k < 2; k++) { for (int b = 0; b < BLOCKS; b++) most[k] += slots_in[b] * per_kind[k][b]; capped[k] = most[k] > cap[k]; }
        auto weight = [&](i64 a, int s, bool raw) {
            if (a >= 0 || raw || s < WAR || s == DRA) return double(a);
            double top = most[s - WAR], c = cap[s - WAR];
            return double(a) * (top > c ? c / top : 1.0);
        };
        double slack = ask.shields ? 6 : 5;                 // before rounding: the site can show this many tenths less
        auto leeway = [&](const i64* a) { double v = 0; for (int s = 0; s < WAR; s++) if (a[s] < 0) v -= double(a[s]) * slack; return real ? v : 0.0; };
        double big = 0, g[NS];
        for (int s = 0; s < NS; s++) g[s] = weight(goal.k[s], s, false);
        auto size = [&](const double* a) {                  // how much a typical jewel moves this row
            double v = 0;
            for (auto& j : jewels) { double t = 0; for (int s = 0; s < NS; s++) t += a[s] * j.x[s]; v = std::max(v, std::fabs(t)); }
            if (v == 0) for (auto& w : variants) { double t = 0; for (int s = 0; s < NS; s++) t += a[s] * w.x[s]; v = std::max(v, std::fabs(t)); }
            return v > 0 ? v : 1.0;
        };
        gs = size(g); extra = leeway(goal.k);
        if (!real) slip = std::max(1e-3 / gs, 1e-7);
        for (int s = 0; s < NS; s++) G[s] = g[s] / gs;
        for (int c = 0; c < m; c++) {
            double a[NS];
            for (int s = 0; s < NS; s++) a[s] = weight(rows[c].a[s], s, rows[c].raw);
            rs[c] = size(a); rhs[c] = (double(rows[c].b) - leeway(rows[c].a)) / rs[c];
            for (int s = 0; s < NS; s++) A[c][s] = a[s] / rs[c];
        }
        for (int k = 0; k < 2; k++) for (int c = 0; c <= m; c++) worth_of[c][k] = c ? double(rows[c - 1].a[WAR + k]) / rs[c - 1] : double(goal.k[WAR + k]) / gs;
        JU.assign(jewels.size() * stride, 0); JX.assign(jewels.size() * 16, 0);
        for (size_t j = 0; j < jewels.size(); j++) std::copy(jewels[j].v, jewels[j].v + NS, &JX[j * 16]);
        std::set<int> masks;
        for (size_t j = 0; j < jewels.size(); j++) {
            double x[NS]; for (int s = 0; s < NS; s++) x[s] = jewels[j].x[s];
            vector_of(x, 0, 0, &JU[j * stride]);
            if (int(j) >= regular) continue;
            masks.insert(jewels[j].mask); jall.push_back(int(j)); jpool.push_back(int(j));
        }
        masks_used.assign(masks.begin(), masks.end());
        double all_of[NS] = {}, one_of[NS] = {};            // see noise_at
        V8 up[2] = {}, down[2] = {};
        for (auto& v : variants) for (int q = 0; q < 2; q++) { const V8 x = load(v.x + 8 * q); up[q] = larger(up[q], x); down[q] = larger(down[q], -x); }
        for (int s = 0; s < NS; s++) all_of[s] = 6 * std::max(up[s / 8][s % 8], down[s / 8][s % 8]);
        for (auto& c : charms) for (auto& e : c) for (int s = 0; s < NS; s++) one_of[s] = std::max(one_of[s], 6 * std::fabs(e.x[s]));
        for (int s = 0; s < NS; s++) { all_of[s] += one_of[s]; one_of[s] = 0; }
        for (auto& j : jewels) for (int s = 0; s < NS; s++) one_of[s] = std::max(one_of[s], 24 * std::fabs(double(j.x[s])));
        std::fill(heaviest, heaviest + MAXD, 24.0);
        for (int c = 0; c <= m; c++) {
            heaviest[c] = c ? std::fabs(rhs[c - 1]) : 0;
            for (int s = 0; s < NS; s++) heaviest[c] += std::fabs((c ? A[c - 1] : G)[s]) * (all_of[s] + one_of[s]);
        }
        // The least the goal could be, for telling "impossible" from "bad"
        double low[BLOCKS] = {}, low_charm = 0, low_jewel = 0, socks = 0;
        auto worth = [&](const double* x) { double t = 0; for (int s = 0; s < NS; s++) t += g[s] * x[s]; return t; };
        for (auto& c : charms) for (auto& e : c) low_charm = std::min(low_charm, worth(e.x));
        for (auto& v : variants) { low[v.block] = std::min(low[v.block], worth(v.x)); socks = std::max(socks, double(v.sockets)); }
        for (size_t j = 0; j < jewels.size(); j++) low_jewel = std::min(low_jewel, JU[j * stride] * gs);
        for (auto k : goal.k) big += std::fabs(double(k));
        lowest = -1 - 6 * big;                              // rounding: up to a tenth per slot
        for (int b = 0; b < BLOCKS; b++) lowest += slots_in[b] * (low[b] + low_charm + socks * low_jewel);
        lowest = std::floor(lowest);
    }

    /// Corrects a total for the caps, once it is known how much warding and insanity there is.
    void apply_caps(const double* x, double* u) const {
        for (int k = 0; k < 2; k++) if (capped[k]) for (int c = 0; c <= m; c++)
            if (!c || !rows[c - 1].raw) u[c] += worth_of[c][k] * std::min(x[WAR + k], cap[k]) - (c ? A[c - 1] : G)[WAR + k] * x[WAR + k];
    }
    void vector_of(const double* x, double sockets, unsigned edge, double* out) const {
        auto times = [&](const double* a) { double t = 0; for (int s = 0; s < NS; s++) t += a[s] * x[s]; return t; };
        out[0] = times(G);
        for (int c = 0; c < m; c++) out[1 + c] = times(A[c]);
        out[m + 1] = sockets;
        for (int q = 0; q < lesses; q++) out[m + 2 + q] = edge >> less_stat[q] & 1;
        for (int k = D; k < stride; k++) out[k] = 0;
    }

    // --------------------------------------------------------------- the best jewels for a picky piece
    struct Fills {
        const Search& S;
        alignas(64) double V[64]; int arg[64];              // the best jewel for each set of stats it brings
        u64 now = 0;                                        // goes up with every new set of prices; what has an older stamp is out of date
        explicit Fills(const Search& s) : S(s) {}
        void reset(const std::vector<int>& list, const double* v) {
            std::fill(V, V + 64, -INF); now++;
            for (int j : list) if (int k = S.jewels[j].mask; v[j] > V[k]) { V[k] = v[j]; arg[k] = j; }
        }
        // most[bars][k]: the best jewel that brings the stats in k, or more, and not the one in bars. Bringing more never hurts.
        alignas(64) double most[7][64]; u64 fresh[7] = {};
        const double* most_of(int bars) {
            double* t = most[bars];
            if (fresh[bars] == now) return t;
            fresh[bars] = now;
            V8 x[8];
            for (int i = 0; i < 8; i++) x[i] = load(V + 8 * i);
            const V8 none = all(-INF);
            if (bars < 3) for (auto& v : x) v = with_lanes(v, none, bars);
            else if (bars < 6) for (int i = 0; i < 8; i++) if (i >> (bars - 3) & 1) x[i] = none;
            for (int bit = 1; bit < 8; bit *= 2) for (int i = 0; i < 8; i++) if (!(i & bit)) x[i] = larger(x[i], x[i | bit]);
            for (int i = 0; i < 8; i++) {
                V8 v = x[i];
                v = larger(v, __builtin_shufflevector(v, v, 1, 1, 3, 3, 5, 5, 7, 7));
                v = larger(v, __builtin_shufflevector(v, v, 2, 3, 2, 3, 6, 7, 6, 7));
                v = larger(v, __builtin_shufflevector(v, v, 4, 5, 6, 7, 4, 5, 6, 7));
                store(t + 8 * i, v);
            }
            return t;
        }
        /// v, but with those of `other` in the places whose number has this bit
        static V8 with_lanes(V8 v, V8 other, int bit) {
            if (bit == 0) return __builtin_shufflevector(v, other, 0, 9, 2, 11, 4, 13, 6, 15);
            if (bit == 1) return __builtin_shufflevector(v, other, 0, 1, 10, 11, 4, 5, 14, 15);
            return __builtin_shufflevector(v, other, 0, 1, 2, 3, 12, 13, 14, 15);
        }
        // Pieces need at most three stats nearly always. Then there are only 8 subsets of those to keep apart, which
        // fit in one vector: t[sockets][subset] is the most that many jewels can add if they bring that subset.
        struct Subsets { alignas(64) double t[7][8], P[8]; int bits[8], size; };
        void subsets(int bars, int need, Subsets& f) {
            const double* best = most_of(bars);
            f.size = 1; f.bits[0] = 0;
            for (int left = need; left; left &= left - 1, f.size *= 2) for (int p = 0; p < f.size; p++) f.bits[p + f.size] = f.bits[p] | (left & -left);
            for (int p = 0; p < 8; p++) f.P[p] = p < f.size ? best[f.bits[p]] : -INF;
            std::fill(f.t[0], f.t[0] + 8, -INF); f.t[0][0] = 0;
            for (int s = 1; s <= S.most_picky; s++) {
                const V8 old = load(f.t[s - 1]); V8 top = old;
                for (int p = 0; p < f.size; p++) top = larger(top, all(f.P[p]) + without(old, p));
                store(f.t[s], top);
            }
        }
        struct alignas(64) Few { double full[7]; u64 stamp = 0; };                       // the last number of each row of t
        Few few[127];                                       // for bars < 6 only earlier stats can be needed: 1 + 2 + .. + 32, then 64
        static bool is_few(int need) { return std::popcount(unsigned(need)) <= 3; }
        const Few& few_of(int bars, int need) {
            Few& f = few[(1 << bars) - 1 + need];
            if (f.stamp == now) return f;
            f.stamp = now;
            Subsets x; subsets(bars, need, x);
            for (int s = 0; s <= S.most_picky; s++) f.full[s] = x.t[s][x.size - 1];
            return f;
        }
        // The same for any number of stats: T[bars][sockets][stats still needed]
        alignas(64) double T[7][7][64]; u64 stamp[7] = {};
        auto& table(int bars) {
            auto& t = T[bars];
            if (stamp[bars] == now) return t;
            stamp[bars] = now;
            const int size = std::max(8, 1 << S.eng.missing.size());
            std::fill(t[0], t[0] + 64, -INF); t[0][0] = 0;
            const double* best = most_of(bars); int useful[64], n_useful = 0;
            for (int k : S.masks_used) {                    // only those that no jewel beats while bringing more
                bool fine = V[k] != -INF && !(bars < 6 && (k >> bars & 1));
                for (int b = 0; b < 6 && fine; b++) fine = (k >> b & 1) || best[k | 1 << b] < V[k];
                if (fine) useful[n_useful++] = k;
            }
            for (int s = 1; s <= S.most_picky; s++) {
                std::copy(t[s - 1], t[s - 1] + size, t[s]);
                for (int q = 0; q < n_useful; q++) {
                    const int k = useful[q];
                    // t[s][n] = max(t[s][n], V[k] + t[s - 1][n without k]), eight at a time
                    const V8 gain = all(V[k]);
                    for (int n = 0; n < size; n += 8)
                        store(&t[s][n], larger(load(&t[s][n]), gain + without(load(&t[s - 1][n & ~k & ~7]), k)));
                }
            }
            return t;
        }
        double value(int bars, int sockets, int need) {
            return is_few(need) ? few_of(bars, need).full[sockets] : table(bars)[sockets][need];
        }
        void pick(int bars, int sockets, int need, std::vector<int>& out) {
            if (is_few(need)) {
                Subsets f; subsets(bars, need, f);
                int n = f.size - 1;
                for (int s = sockets; s > 0; s--) {
                    if (f.t[s][n] == f.t[s - 1][n]) continue;
                    for (int p = 0; p < f.size; p++) {
                        if (f.P[p] == -INF || f.P[p] + f.t[s - 1][n & ~p] != f.t[s][n]) continue;
                        for (int k : S.masks_used) if (V[k] == f.P[p] && !(f.bits[p] & ~k) && !(bars < 6 && (k >> bars & 1))) { out.push_back(arg[k]); break; }
                        n &= ~p; break;
                    }
                }
                return;
            }
            auto& t = table(bars);
            for (int s = sockets; s > 0; s--) {
                if (t[s][need] == t[s - 1][need]) continue;
                for (int k : S.masks_used) {
                    if ((bars < 6 && (k >> bars & 1)) || V[k] == -INF || V[k] + t[s - 1][need & ~k] != t[s][need]) continue;
                    out.push_back(arg[k]); need &= ~k; break;
                }
            }
        }
    };

    void weights(const double* ext, double* w) const {
        for (int s = 0; s < 16; s++) w[s] = G[s];
        for (int c = 0; c < m; c++) for (int s = 0; s < 16; s++) w[s] += ext[1 + c] * A[c][s];
    }
    void price_edges(double* ext, const double* w) const { for (int q = 0; q < lesses; q++) ext[m + 2 + q] = std::max(0.0, -w[less_stat[q]]); }
    double noise(unsigned edge, const double* w) const {    // most that showing a tenth less could gain
        double v = 0;
        for (unsigned k = edge & less; k; k &= k - 1) v += std::max(0.0, -w[std::countr_zero(k)]);
        return v;
    }

    // --------------------------------------------------------------- finding the prices
    /// price(ext, w, fills, vals) works out the best choice per block; column(b, out) writes it as a vector.
    /// part: while this is true, price only looks at the most promising pieces, which is quick but proves nothing.
    /// spare(ext, y, tol, b): a column for block b that is already known and improves the answer, or nothing.
    template <class Price, class Column, class Spare>
    bool find_prices(double base, const double* need_rows, double pool, int blocks, const bool* must_, const std::vector<int>& list,
                     bool fills, Price price, Column column, Spare spare, Bound& out, Simplex& lp, double* jv, Fills& F, double bar, bool whole = false, bool* part = nullptr) {
        constexpr double tol = 1e-8;
        lp.start(m, blocks, need_rows, pool, must_);
        out.L = INF;
        alignas(64) double ext[MAXD] = {}, w[16], a[MAXR] = {};
        double vals[20]; const bool quick = part && *part;
        stats.lps.fetch_add(1, std::memory_order_relaxed);
        for (int round = 0; round < 500; round++) {
            double socket = 0;
            for (int k = 0; k < 300; k++) {                 // the cheap columns first
                if (lp.fix_signs(tol)) continue;
                ext[0] = 1;
                for (int c = 0; c < m; c++) ext[1 + c] = std::max(0.0, -lp.y[c]);
                for (int k = m + 1; k < D; k++) ext[k] = 0;
                int top = -1; double most = 0;
                if (&list == &jcore && tall_core.id.size()) top = tall_core.best(m, ext, most);
                else for (int j : list) { double v = jv[j] = dot(&JU[size_t(j) * stride], ext, stride); if (v > most) { most = v; top = j; } }
                socket = std::max(most, lp.y[m]);
                if (top < 0 || !(most - lp.y[m] > tol)) {   // then what helped in similar cases
                    ext[m + 1] = socket;
                    int block; const double* u = spare(ext, lp.y + m + 1, tol, block);
                    if (!u) break;
                    std::fill(a, a + lp.R, 0.0);
                    for (int c = 0; c < m; c++) a[c] = u[1 + c];
                    a[m] = -u[m + 1]; a[m + 1 + block] = 1;
                    if (!lp.enter(a, u[0], -1, tol)) break;
                    continue;
                }
                std::fill(a, a + lp.R, 0.0);
                const double* u = &JU[size_t(top) * stride];
                for (int c = 0; c < m; c++) a[c] = u[1 + c];
                a[m] = 1;
                if (!lp.enter(a, u[0], top, tol)) break;
            }
            ext[m + 1] = socket;
            weights(ext, w); price_edges(ext, w);
            if (fills) {
                if (&list != &jall) tall_all.values(m, ext, jv);
                F.reset(jall, jv);
            }
            price(ext, w, F, vals);
            const bool sure = !quick || !*part;
            double L = base + pool * socket + noise_at(ext);
            for (int c = 0; c < m; c++) L -= ext[1 + c] * need_rows[c];
            for (int b = 0; b < blocks; b++) L += must_[b] ? vals[b] : std::max(0.0, vals[b]);
            if (sure && L < out.L) { out.L = L; std::copy(ext, ext + MAXD, out.ext); }
            if (sure && !whole && hopeless(L, bar)) return false;
            bool moved = false;
            for (int b = 0; b < blocks; b++) {
                if (vals[b] == -INF || !(vals[b] - lp.y[m + 1 + b] > tol)) continue;
                alignas(64) double u[MAXD];
                column(b, u);                               // goal, rules, sockets
                std::fill(a, a + lp.R, 0.0);
                for (int c = 0; c < m; c++) a[c] = u[1 + c];
                a[m] = -u[m + 1]; a[m + 1 + b] = 1;
                moved |= lp.enter(a, u[0], -1, tol);
            }
            if (!moved && sure) break;
            if (quick) *part = moved;                       // settled: now look at everything
        }
        if (whole && hopeless(out.L, bar)) return false;
        out.jewels.clear();
        for (int i = 0; i < lp.R; i++) if (lp.tag[i] >= 0 && lp.x[i] > 1e-7) out.jewels.emplace_back(lp.tag[i], lp.x[i]);
        return true;
    }

    /// The best accessories to add: at most one amulet, one helmet and no name twice.
    struct Top {
        struct One { double v = -INF; int name = -1, id = -1; };
        One other[3], sub[3];
        void offer(double v, int name, int kind, int id) {
            if (kind) { if (v > sub[kind].v) sub[kind] = {v, name, id}; return; }
            if (!(v > other[2].v)) return;
            int at = other[0].name == name ? 0 : other[1].name == name ? 1 : 2;
            if (at < 2 && !(v > other[at].v)) return;
            for (; at > 0 && other[at - 1].v < v; at--) other[at] = other[at - 1];
            other[at] = {v, name, id};
        }
        double bar(int kind) const { return kind ? sub[kind].v : other[2].v; }
        bool has(int name) const { return other[0].name == name || other[1].name == name || other[2].name == name || sub[1].name == name || sub[2].name == name; }
        /// The best `count` of them, leaving out a name and a kind. Returns their total.
        double best(int count, One* out, int& n, int skip_name = -1, int skip_kind = 0) const {
            One all[5]; int k = 0;
            for (auto& o : other) if (o.name != skip_name && o.v > 0) all[k++] = o;
            for (int s = 1; s < 3; s++) if (s != skip_kind && sub[s].name != skip_name && sub[s].v > 0) all[k++] = sub[s];
            sort_few(all, all + k, [](auto& a, auto& b) { return a.v > b.v; });
            n = std::min(k, count);
            double t = 0;
            for (int i = 0; i < n; i++) { t += all[i].v; if (out) out[i] = all[i]; }
            return t;
        }
    };

    /// Goes through every item + level + modifier + enchant worth at least bar(variant) at these prices.
    template <class Bar, class Visit>
    void scan(const double* w, double socket, Fills& F, Bar bar, Visit visit) const {
        stats.scans.fetch_add(1, std::memory_order_relaxed);
        std::vector<std::vector<std::pair<double, int>>> order(charms.size());
        for (size_t l = 0; l < charms.size(); l++) {
            for (size_t k = 0; k < charms[l].size(); k++) order[l].emplace_back(dot(charms[l][k].x, w, 16), int(k));
            std::sort(order[l].begin(), order[l].end(), std::greater<>());
        }
        double pad = 1e-9;                                  // rounding down can only help where less is better
        if (!real) for (int s = 0; s < WAR; s++) pad += 2 * std::max(0.0, -w[s]);
        for (size_t i = 0; i < variants.size(); i++) {
            const Variant& v = variants[i];
            double most = dot(v.x, w, 16) + v.sockets * socket + pad;
            for (auto [gain, k] : order[v.at]) {
                double limit = bar(v);
                if (most + gain < limit) break;
                const Charm& c = charms[v.at][k];
                int needs = 0; bool odd = false;
                if (!v.plain) {
                    if (c.removes || (v.bars < 6 && (c.mask >> v.bars & 1))) continue;
                    needs = v.need & ~c.mask; odd = is_odd(v, k);
                    if (v.zero >= 0) { if (!odd) continue; if (v.x[eng.missing[size_t(v.zero)]] - 10 * eng.essence(v.gives, v.level) + c.x[eng.missing[size_t(v.zero)]] < -1e-6) needs |= 1 << v.zero; }
                }
                alignas(64) double x[16]; unsigned edge = 0;
                if (real) for (int s = 0; s < 16; s++) x[s] = v.x[s] + c.x[s];
                else {
                    double t[16];
                    for (int s = 0; s < 16; s++) { t[s] = v.x[s] + c.x[s]; x[s] = std::floor(t[s] + 1e-6); }
                    for (int s = 0; s < WAR; s++) edge |= unsigned(std::fabs(t[s] - std::round(t[s])) < 1e-6) << s;
                }
                bool picky = !v.plain && (needs || v.bars < 6 || odd);
                double val = dot(x, w, 16) + (picky ? F.value(v.bars, v.sockets, needs) : v.sockets * socket) + noise(edge, w);
                if (val >= limit) visit(int(i), k, needs, picky, val, x, edge);
            }
        }
    }

    void root_bound() {
        struct Pick { int variant, charm; bool picky; int need; double x[16]; unsigned edge; };
        std::vector<Pick> picks; Pick one[BLOCKS]; Top top;
        auto simplex = std::make_unique<Simplex>(); auto F = std::make_unique<Fills>(*this);
        std::vector<int> blocks; bool musts[BLOCKS];
        for (int b = 0; b < BLOCKS; b++) if (slots_in[b] && std::find(block_of.begin(), block_of.end(), b) != block_of.end()) { musts[blocks.size()] = must[b]; blocks.push_back(b); }
        std::vector<double> jv(jewels.size());
        alignas(64) double now[16];
        auto price = [&](const double* ext, const double* w, Fills& fills, double* vals) {
            double best_[BLOCKS]; std::fill(best_, best_ + BLOCKS, -INF);
            picks.clear(); top = Top{};
            std::copy(w, w + 16, now);
            scan(w, ext[m + 1], fills, [&](const Variant& v) { return v.block == B_REST ? top.bar(v.sub) : best_[v.block]; },
                 [&](int i, int k, int needs, bool picky, double val, const double* x, unsigned edge) {
                     const Variant& v = variants[i];
                     Pick p{i, k, picky, needs, {}, edge}; std::copy(x, x + 16, p.x);
                     if (v.block == B_REST) { top.offer(val, eng.items[v.item].name_id, v.sub, int(picks.size())); picks.push_back(p); }
                     else if (val > best_[v.block]) { best_[v.block] = val; one[v.block] = p; }
                 });
            for (size_t b = 0; b < blocks.size(); b++) { int n; vals[b] = blocks[b] == B_REST ? top.best(slots_in[B_REST], nullptr, n) : best_[blocks[b]]; }
        };
        auto column = [&](int b, double* out) {
            std::fill(out, out + MAXD, 0.0);
            auto add = [&](const Pick& p) {
                alignas(64) double u[MAXD]; double x[NS];
                for (int s = 0; s < NS; s++) x[s] = p.x[s] - ((p.edge & less) >> s & 1 && now[s] < 0);
                const Variant& v = variants[p.variant];
                vector_of(x, p.picky ? 0 : v.sockets, 0, u);
                for (int k = 0; k < D; k++) out[k] += u[k];
                if (!p.picky) return;
                std::vector<int> js; F->pick(v.bars, v.sockets, p.need, js);
                for (int j : js) for (int k = 0; k < D; k++) out[k] += JU[size_t(j) * stride + k];
            };
            if (blocks[b] != B_REST) return add(one[blocks[b]]);
            Top::One got[3]; int n; top.best(slots_in[B_REST], got, n);
            for (int i = 0; i < n; i++) add(picks[got[i].id]);
        };
        double socks = 0;
        find_prices(0, rhs, socks, int(blocks.size()), musts, jall, ask.atlantean(), price, column, [](const double*, const double*, double, int&) -> const double* { return nullptr; }, root, *simplex, jv.data(), *F, -INF);
        // Work out once more, at the best prices, what the best choices are worth
        alignas(64) double w[16]; double vals[BLOCKS];
        weights(root.ext, w);
        for (int j : jall) jv[j] = dot(&JU[size_t(j) * stride], root.ext, stride);
        F->reset(jall, jv.data());
        price(root.ext, w, *F, vals);
        for (size_t b = 0; b < blocks.size(); b++) root_block[blocks[b]] = vals[b];
        int n; root_pair = slots_in[B_REST] ? top.best(slots_in[B_REST] - 1, nullptr, n) : 0;
        for (int j = regular; j < int(jewels.size()); j++) jv[size_t(j)] = dot(&JU[size_t(j) * stride], root.ext, stride);
        root_v = jv; root_mask.assign(F->V, F->V + 64);
    }

    // --------------------------------------------------------------- the shortlist
    void shortlist(double target) {
        double room = (root.L * gs + extra - target) / gs + slip + 1e-6;
        jall.clear(); jpool.clear(); jodd.clear();
        std::vector<int> every;
        for (int j = 0; j < regular; j++) every.push_back(j);
        if (std::any_of(variants.begin(), variants.end(), [](const Variant& v) { return v.odd != 0; }))
            for (int j = 0; j < int(jewels.size()); j++) if (root_mask[jewels[size_t(j)].mask] - root_v[size_t(j)] <= room) jodd.push_back(j);
        for (int j : every) {
            if (root.ext[m + 1] - root_v[j] <= room) jpool.push_back(j);
            if (ask.atlantean() && root_mask[jewels[j].mask] - root_v[j] <= room) jall.push_back(j);
        }
        thin_jewels(jpool, false); thin_jewels(jall, true);
        if (!ask.atlantean()) jall = jpool;
        std::vector<int> both = jpool;
        if (!real && ask.atlantean()) { both.insert(both.end(), jall.begin(), jall.end()); std::sort(both.begin(), both.end()); both.erase(std::unique(both.begin(), both.end()), both.end()); }
        auto harmful = [&](const std::vector<int>& list, unsigned skip) {                // could leaving a socket empty be better?
            bool worse = list.empty();
            for (int j : list) for (int c = 0; c <= m; c++) worse |= !(skip >> c & 1) && JU[size_t(j) * stride + c] < 0;
            return worse;
        };
        maxima = 0;
        for (int c = 1; c <= m; c++) { bool up = false, down = false; for (int j : both) { double v = JU[size_t(j) * stride + c]; up |= v > 0; down |= v < 0; } if (down && !up) maxima |= 1u << c; }
        if (maxima) {
            std::vector<int> few = outclass_halves(both, maxima); thin_plainly(few, maxima);
            make_halves(loose, few, harmful(few, maxima)); lose_halves(loose);
        }
        jcore = outclass_halves(jpool, 0); thin_plainly(jcore, 0);
        jwide = jcore; tall_core.set(*this, jcore); tall_all.set(*this, jall);
        if (both.size() != jpool.size()) { jwide = outclass_halves(both, 0); thin_plainly(jwide, 0); }
        make_halves(core, jwide, harmful(jwide, 0)); lose_halves(core);
        stand_in.assign(jewels.size(), {-1, -1}); empty_half = -1; listable = !real && core.n <= 64;
        for (int a = 0; a < core.n; a++) if (core.jewel[size_t(a) * core.n + a] == -2) empty_half = a;
        for (auto* l : {&jpool, &jall}) for (int j : *l) {
            double least = INF;
            for (int a = 0; a < core.n; a++) for (int b = a; b < core.n; b++) {
                const int with = core.jewel[size_t(a) * core.n + b]; if (with < 0) continue;
                const double *x = &JU[size_t(with) * stride], *y = &JU[size_t(j) * stride]; bool fine = true;
                for (int c = 0; c <= m && fine; c++) fine = x[c] >= y[c] - 1e-9;
                if (const double v = dot(x, root.ext, stride); fine && v < least) { least = v; stand_in[j] = {a, b}; }
            }
            listable &= least < INF;
        }
        for (int c = 0; c <= m; c++) {
            const i64* a = c ? rows[c - 1].a : goal.k;
            Sums& out = sums_of[c]; out = {};
            bool fine = !real, down = false; i64 share = 0; std::set<i64> steps;
            for (int s = 0; s < WAR; s++) fine &= !a[s] || !(less >> s & 1);             // what looks like too much can pay for helpful noise
            if (!fine) continue;
            for (auto* list : {&jpool, &jcore, &jall, &jwide}) for (int j : *list) {
                i64 v = 0; for (int s = 0; s < NS; s++) v += a[s] * jewels[j].x[s];
                share = std::gcd(share, v); down |= v < 0; if (v > 0) steps.insert(v);
            }
            if (!share) continue;
            out.per = (c ? rs[c - 1] : gs) / double(share);
            if (down) continue;
            const size_t most = 4000; std::vector<bool> can(most, false); can[0] = true;
            for (i64 v : steps) {
                const size_t k = size_t(v / share);
                if (k < most && !can[k]) for (size_t q = k; q < most; q++) if (can[q - k]) can[q] = true;
            }
            size_t end = most; while (end && can[end - 1]) end--;                        // from here on every step can be made
            out.next.assign(end, 0);
            for (int k = int(end) - 1, up = int(end); k >= 0; k--) out.next[k] = up = can[k] ? k : up;
            if (end == most) while (!out.next.empty() && out.next.back() == int(end)) out.next.pop_back();
        }

        unsigned touched = 0, touched_all = 0;              // stats the jewels in play have
        for (int s = 0; s < WAR; s++) {
            for (int j : jpool) touched |= unsigned(jewels[j].x[s] != 0) << s;
            for (int j : jall) touched_all |= unsigned(jewels[j].x[s] != 0) << s;
        }
        cands.clear();
        // Whether noise costs a stat a tenth depends on the jewels, because the site adds them up in the middle. Few pieces have
        // jewels in play with which it does, so try them all: only the numbers matter, and there are not many different ones.
        struct Loses {
            const Search& S; const std::vector<int>& js;
            struct Hash { size_t operator()(const std::array<double, 5>& a) const { u64 h = 0; for (double x : a) h = (h ^ std::bit_cast<u64>(x)) * 0x9E3779B97F4A7C15ull, h ^= h >> 32; return size_t(h); } };
            std::unordered_map<std::array<double, 5>, bool, Hash> known; std::unordered_map<std::array<double, 5>, std::vector<double>, Hash> sums;
            bool any(const Cand& c, int s) {
                const double kind = c.sockets * NS + s;
                auto [at, fresh] = known.try_emplace({c.part[0][s], c.part[1][s], c.part[2][s], c.part[3][s], kind}, false);
                if (!fresh) return at->second;
                auto& with = sums[{c.part[0][s], kind}];     // what it can be with the jewels, down to the last bit
                if (with.empty()) {
                    std::set<double> one{0.0}, now{c.part[0][s]};
                    for (int j : js) one.insert(S.jewels[size_t(j)].v[s]);
                    for (int k = 0; k < c.sockets; k++) { std::set<double> more; for (double a : now) for (double b : one) more.insert(a + b); now = std::move(more); }
                    with.assign(now.begin(), now.end());
                }
                for (double x : with) { x = (x + c.part[1][s] + c.part[2][s] + c.part[3][s]) * 10; at->second |= std::floor(x) != std::round(x); }
                return at->second;
            }
        } loses{*this, both, {}, {}};
        auto F = std::make_unique<Fills>(*this); alignas(64) double w[16];
        weights(root.ext, w); F->reset(every, root_v.data());
        double bars[BLOCKS];
        for (int b = 0; b < BLOCKS; b++) bars[b] = (b == B_REST ? root_block[b] - root_pair : must[b] ? root_block[b] : std::max(0.0, root_block[b])) - room;
        scan(w, root.ext[m + 1], *F, [&](const Variant& v) { return bars[v.block]; },
             [&](int i, int k, int needs, bool picky, double val, const double* x, unsigned edge) {
                 if (val == -INF) return;
                 const Variant& v = variants[i]; const Charm& c = charms[v.at][k]; const Item& it = eng.items[v.item];
                 Cand p{};
                 p.variant = i; p.enchant = c.id; p.block = v.block; p.name = it.name_id; p.sub = it.sub; p.magic = it.magic; p.style = it.style;
                 p.sockets = v.sockets; p.type = it.type; p.tmpl = it.tmpl; p.picky = picky; p.need = uint8_t(needs); p.bars = v.plain ? 6 : v.bars;
                 p.edge = uint16_t(edge); std::copy(x, x + NS, p.x);
                 p.odd = !v.plain && is_odd(v, k);
                 if (!real || p.odd) {
                     Bag base = eng.item_stats(it, v.level), pre = base, en, mo, fa;
                     if (v.mod >= 0 && v.mod == eng.imbued) pre.add(eng.modifier_stats(v.mod, base, v.level));
                     else if (v.mod == eng.atlantean) { mo.add(v.gives, eng.essence(v.gives, v.level)); mo.add(INS, 1); }
                     else if (v.mod >= 0) mo = eng.modifier_stats(v.mod, base, v.level);
                     if (c.id >= 0) en = eng.enchant_stats(c.id, v.level);
                     if (v.faction >= 0) fa = eng.faction_stats(v.faction, v.level);
                     const Bag* parts[4] = {&pre, &en, &mo, &fa};
                     for (int q = 0; q < 4; q++) for (int s = 0; s < NS; s++) p.part[q][s] = parts[q]->v[s];
                     // No jewel can change these, so what the site will show is certain
                     if (p.odd) { cands.push_back(p); return; }                          // these can have other jewels
                     for (unsigned k = p.edge & ~(p.sockets ? picky ? touched_all : touched : 0u); k; k &= k - 1) {
                         const int s = std::countr_zero(k);
                         p.x[s] = std::floor((p.part[0][s] + p.part[1][s] + p.part[2][s] + p.part[3][s]) * 10);
                         p.edge = uint16_t(p.edge & ~(1u << s));
                     }
                     for (unsigned k = p.edge & relevant; k; k &= k - 1)
                         if (const int s = std::countr_zero(k); !loses.any(p, s)) p.edge = uint16_t(p.edge & ~(1u << s));
                 }
                 cands.push_back(p);
             });
        thin_pieces();
        U.assign(cands.size() * stride, 0); brief.clear();
        for (auto& c : cands) brief.push_back({int16_t(c.name), int16_t(c.sub ? -c.sub : c.name), uint8_t(c.sub), uint8_t(c.sockets), c.need, c.bars, uint8_t(c.block), int8_t(c.magic), int8_t(c.style),
                                               c.type == ARCANIUM, c.type == ARCANIUM || c.type == STRENGTH, c.tmpl, c.picky});
        for (size_t i = 0; i < cands.size(); i++) vector_of(cands[i].x, cands[i].picky ? 0 : cands[i].sockets, cands[i].edge, &U[i * stride]);
        sum_up();
        find_mirrors();
    }

    // Two pieces of a build can exchange their enchants, or their modifiers and factions, or both. The totals stay nearly the same: only
    // the rounding differs. So of up to four such pairs, one is often at least as good as another in the goal and in every rule, and
    // the other needs no search. Two things keep that from ruling out the best build:
    //   - Every exchange has to raise the sum of the ranks, so no two pairs can rule each other out, not even in a circle.
    //   - Both new pieces have to be on the shortlist, and to work with the same jewels.
    void find_mirrors() {
        Mirrors& M = mirrors; M = {};
        std::map<std::array<int, 2>, int> items; std::map<std::array<int, 3>, int> extras; std::map<int, int> enchants;
        std::map<std::array<double, 5>, int16_t> made;
        M.of.resize(cands.size() + 1); M.sum.resize(cands.size());
        double scale[16] = {}; const int rows_ = std::min(m + 1, 16);
        for (size_t i = 0; i < cands.size(); i++) for (int k = 0; k < rows_; k++) scale[k] = std::max(scale[k], std::fabs(U[i * stride + k]));
        for (double& x : scale) x = x > 0 ? 15000 / x : 0;
        for (size_t i = 0; i < cands.size(); i++) {
            const Cand& c = cands[i]; const Variant& v = variants[size_t(c.variant)]; auto& o = M.of[i]; auto& made_ = M.sum[i];
            if (!c.odd) o.asks = 1u << brief[i].sockets | (brief[i].picky ? 0x100u << brief[i].bars | unsigned(brief[i].need) << 16 : 0);
            for (int k = 0; k < rows_; k++) o.about[k] = int16_t(std::floor(U[i * stride + k] * scale[k]));
            o.item = items.emplace(std::array{v.item, v.level}, int(items.size())).first->second;
            o.extra = extras.emplace(std::array{v.mod, v.faction, v.gives}, int(extras.size())).first->second;
            o.enchant = enchants.emplace(c.enchant, int(enchants.size())).first->second;
            made_.edge = real ? 0 : c.edge & relevant;
            for (int s = 0; s < NS; s++) if (!real && relevant >> s & 1) {
                if (made.size() >= 32000) { M = {}; return; }
                made_.made[s] = made.emplace(std::array{c.part[0][s], c.part[1][s], c.part[2][s], c.part[3][s], double(s)}, int16_t(made.size())).first->second;
            }
            double sum = 0; for (int k = 0; k <= m; k++) sum += U[i * stride + k];
            if (std::fabs(sum) > 1e8) { M = {}; return; }
            o.rank = i64(std::llround(sum * 0x1p16)) * 0x10000 + i64(u64(i + 1) * 0x9E3779B97F4A7C15ull >> 48);
        }
        const size_t size = items.size() * extras.size() * enchants.size();
        if (size > 30000000) { M = {}; return; }
        M.extras = int(extras.size()); M.enchants = int(enchants.size()); M.id.assign(size, int(cands.size()));
        for (size_t i = 0; i < cands.size(); i++) if (!cands[i].odd) { const auto& o = M.of[i]; M.id[(size_t(o.item) * M.extras + o.extra) * M.enchants + o.enchant] = int(i); }
        M.cost.assign(size_t(NS) * stride, 0); M.gain = M.cost;
        for (int s = 0; s < WAR; s++) for (int k = 0; k <= m; k++) { const double a = k ? A[k - 1][s] : G[s]; M.cost[size_t(s) * stride + k] = std::max(0.0, a); M.gain[size_t(s) * stride + k] = std::max(0.0, -a); }
    }
    /// Takes the pieces off the list that need no search next to a. In groups, so that memory has time to deliver what they need.
    void drop_outdone(int a, std::vector<int>& list) const {
        const Mirrors& M = mirrors; if (M.id.empty()) return;
        constexpr size_t N = 16; const auto& x = M.of[size_t(a)]; size_t kept = 0;
        for (size_t i = 0; i < std::min(N, list.size()); i++) __builtin_prefetch(&M.of[size_t(list[i])]);
        for (size_t from = 0; from < list.size(); from += N) {
            const size_t n = std::min(N, list.size() - from), ahead = std::min(from + 2 * N, list.size());
            int c[N][3], d[N][3];
            for (size_t i = from + N; i < ahead; i++) __builtin_prefetch(&M.of[size_t(list[i])]);
            for (size_t i = 0; i < n; i++) {
                const auto& y = M.of[size_t(list[from + i])];
                __builtin_prefetch(&M.id[(size_t(y.item) * M.extras + y.extra) * M.enchants + x.enchant]); __builtin_prefetch(&M.id[(size_t(y.item) * M.extras + x.extra) * M.enchants + y.enchant]);
            }
            for (size_t i = 0; i < n; i++) {
                const auto& y = M.of[size_t(list[from + i])];
                c[i][0] = M.at(x.item, x.extra, y.enchant); d[i][0] = M.at(y.item, y.extra, x.enchant);           // the enchants change places
                c[i][1] = M.at(x.item, y.extra, x.enchant); d[i][1] = M.at(y.item, x.extra, y.enchant);           // the modifiers and factions
                c[i][2] = M.at(x.item, y.extra, y.enchant); d[i][2] = M.at(y.item, x.extra, x.enchant);           // both
                for (int how = 0; how < 3; how++) __builtin_prefetch(&M.of[size_t(d[i][how])]);
            }
            for (size_t i = 0; i < n; i++) {
                const int b = list[from + i]; unsigned maybe = 0; bool gone = false;
                for (int how = 0; how < 3; how++) maybe |= unsigned(promising(M.of[size_t(c[i][how])], M.of[size_t(d[i][how])], x, M.of[size_t(b)])) << how;
                for (; maybe && !gone; maybe &= maybe - 1) { const int how = std::countr_zero(maybe); gone = replaces(c[i][how], d[i][how], a, b) || replaces(c[i][how], d[i][how], b, a); }
                list[kept] = b; kept += !gone;
            }
        }
        list.resize(kept);
    }
    /// A first test, without branches because it goes either way: can w and z replace x and y?
    static bool promising(const Mirrors::One& w, const Mirrors::One& z, const Mirrors::One& x, const Mirrors::One& y) {
        // Rounded down, a sum of two is less than 2 too low. So this only stops pairs that are worse in some row
        const bool fits = !((w.asks & ~x.asks) | (z.asks & ~y.asks)) | !((w.asks & ~y.asks) | (z.asks & ~x.asks));
        return fits & (w.rank + z.rank > x.rank + y.rank) & none(w.about + z.about + short(2) <= x.about + y.about);
    }
    /// Can a build with the pieces a and b be left out, because another one with a mirrored pair is at least as good?
    bool outdone(int a, int b) const { std::vector<int> list{b}; drop_outdone(a, list); return list.empty(); }
    /// Are c and d together at least as good as a and b, with the jewels of a on c and those of b on d?
    bool replaces(int c, int d, int a, int b) const {
        if (mirrors.of[size_t(c)].asks & ~mirrors.of[size_t(a)].asks || mirrors.of[size_t(d)].asks & ~mirrors.of[size_t(b)].asks) return false;
        const double *uc = &U[size_t(c) * stride], *ud = &U[size_t(d) * stride], *ua = &U[size_t(a) * stride], *ub = &U[size_t(b) * stride];
        for (int k = 0; k <= m; k += 8)
            if (below(load(uc + k) + load(ud + k), load(ua + k) + load(ub + k) - all(1e-9)) & (m - k >= 7 ? 255u : (2u << (m - k)) - 1)) return false;
        for (int s = WAR; s < NS; s++) if (relevant >> s & 1 && cands[size_t(c)].x[s] + cands[size_t(d)].x[s] != cands[size_t(a)].x[s] + cands[size_t(b)].x[s]) return false;
        // Float noise can take a tenth off the new pieces, or off the old ones where less is better, unless the site adds up the same numbers
        Table lose; const auto& M = mirrors;
        for (auto [p, q] : {std::pair(c, a), std::pair(d, b)}) {
            const auto &x = M.sum[size_t(p)], &y = M.sum[size_t(q)];
            for (unsigned k = x.edge | y.edge; k; k &= k - 1) {
                const int s = std::countr_zero(k); if (x.made[s] == y.made[s]) continue;
                if (lose.empty()) lose.assign(size_t(m) + 1, 0);
                for (int r = 0; r <= m; r++) lose[size_t(r)] += (x.edge >> s & 1 ? M.cost[size_t(s) * stride + r] : 0) + (y.edge >> s & 1 ? M.gain[size_t(s) * stride + r] : 0);
            }
        }
        if (!lose.empty()) for (int r = 0; r <= m; r++) if (uc[r] + ud[r] - lose[size_t(r)] < ua[r] + ub[r] - 1e-9) return false;
        return true;
    }

    /// Is p at least as good as q in every rule and the goal, even if noise costs p a tenth where they differ?
    template <class Differs>
    bool covers(const double* up, const double* uq, Differs differs) const {
        for (int c = 0; c <= m; c++) if (up[c] < uq[c] - 1e-9) return false;
        if (real) return true;
        unsigned risk_p, risk_q; differs(risk_p, risk_q);
        if (!risk_p && !risk_q) return true;
        for (int c = 0; c <= m; c++) {
            const double* a = c ? A[c - 1] : G; double lose = 0;
            for (unsigned k = risk_p; k; k &= k - 1) lose += std::max(0.0, a[std::countr_zero(k)]);
            for (unsigned k = risk_q; k; k &= k - 1) lose += std::max(0.0, -a[std::countr_zero(k)]);
            if (up[c] - lose < uq[c] - 1e-9) return false;
        }
        return true;
    }

    void thin_jewels(std::vector<int>& list, bool by_mask) {
        std::sort(list.begin(), list.end(), [&](int a, int b) { return root_v[a] != root_v[b] ? root_v[a] > root_v[b] : a < b; });
        std::vector<int> keep;
        for (int q : list) {
            bool out = false;
            for (int p : keep) {
                if (by_mask && jewels[p].mask != jewels[q].mask) continue;
                if (jewels[p].x[DRA] > jewels[q].x[DRA]) continue;
                if (covers(&JU[size_t(p) * stride], &JU[size_t(q) * stride], [&](unsigned& a, unsigned& b) {
                        a = 0; for (int s = 0; s < WAR; s++) a |= unsigned(jewels[p].x[s] != jewels[q].x[s]) << s;
                        a &= relevant; b = a;
                    })) { out = true; break; }
            }
            if (!out) keep.push_back(q);
        }
        list = keep;
    }

    /// Drops pieces that could always be swapped for a better one without breaking a rule.
    void thin_pieces() {
        std::vector<int> order(cands.size()); std::iota(order.begin(), order.end(), 0);
        Table u(cands.size() * stride); std::vector<double> v(cands.size());
        for (size_t i = 0; i < cands.size(); i++) {
            vector_of(cands[i].x, cands[i].sockets, 0, &u[i * stride]);
            v[i] = dot(&u[i * stride], root.ext, stride);
        }
        std::sort(order.begin(), order.end(), [&](int a, int b) { return v[a] != v[b] ? v[a] > v[b] : a < b; });
        // The pieces that stay, eight to a group: first the goal of all eight, then the first rule of all eight, and so on
        struct Kept { std::vector<int> id; Table row; };
        const int rows_ = m + 2;                            // goal, rules, sockets
        std::vector<Cand> out; Kept block[BLOCKS]; std::unordered_map<int, Kept> named;
        const bool wide = cands.size() < wide_limit;             // comparing everything with everything; otherwise only the same item
        for (int q : order) {
            const Cand& b = cands[q]; const double* uq = &u[size_t(q) * stride];
            Kept& keep = wide ? block[b.block] : named[b.name];
            bool gone = false; int others[3], n = 0;
            auto beats = [&](int p) {
                const Cand& a = cands[p];
                if (a.odd || b.odd) return false;           // the jewels of one may not do for the other
                if (n && a.name != b.name && std::find(others, others + n, a.name) != others + n) return false;
                if ((a.sub && a.sub != b.sub) || (a.tmpl && !(b.tmpl && a.type == b.type))) return false;
                if ((a.magic >= 0 && a.magic != b.magic) || (a.style >= 0 && a.style != b.style)) return false;
                if (a.picky && (!b.picky || (a.need & ~b.need) || (a.bars != 6 && a.bars != b.bars))) return false;
                const double* up = &u[size_t(p) * stride]; alignas(64) double fair[MAXD];
                for (int k = 0; k < 2; k++) if (const double more = a.x[WAR + k] - b.x[WAR + k]; capped[k] && more != 0) {      // that can be worth nothing
                    if (up != fair) { std::copy(up, up + stride, fair); up = fair; }
                    for (int c = 0; c <= m; c++) if (!c || !rows[c - 1].raw) fair[c] += std::min(0.0, worth_of[c][k] * more) - (c ? A[c - 1] : G)[WAR + k] * more;
                }
                if (!covers(up, uq, [&](unsigned& x, unsigned& y) {
                        unsigned d = 0;
                        for (int s = 0; s < WAR; s++)
                            if (relevant >> s & 1)
                                for (int k = 0; k < 4; k++) d |= unsigned(a.part[k][s] != b.part[k][s]) << s;
                        x = d & a.edge; y = d & b.edge;
                    })) return false;
                // Two other accessories may already be in use, so it takes three better ones to be sure
                if (a.name == b.name || b.block != B_REST) return true;
                others[n++] = a.name;
                return n == 3;
            };
            for (size_t g = 0; g * 8 < keep.id.size() && !gone; g++) {
                const double* at = &keep.row[g * 8 * rows_]; unsigned worse = 0;
                for (int c = 0; c < rows_ && worse != 255; c++) worse |= below(load(at + 8 * c), all(uq[c] - 1e-9));
                for (unsigned k = ~worse & 255; k && !gone; k &= k - 1) gone = beats(keep.id[g * 8 + std::countr_zero(k)]);
            }
            if (gone) continue;
            const size_t at = keep.id.size();
            if (at % 8 == 0) keep.row.resize(keep.row.size() + 8 * rows_, -INF);
            for (int c = 0; c < rows_; c++) keep.row[(at / 8 * rows_ + c) * 8 + at % 8] = uq[c];
            keep.id.push_back(q);
            out.push_back(b);
        }
        cands = std::move(out);
    }

    // --------------------------------------------------------------- branching over pieces
    using Sum = unsigned __int128;                          // stands for a set of pieces: what they add up to, mixed into 128 bits
    std::vector<Sum> sums, picky_sums, jewel_sums;
    /// Sets of pieces with the same total have the same jewels to choose from, so one of them is enough.
    void sum_up() {
        std::mt19937_64 rng(20250607); Sum mix[MAXD];
        barren.clear();                                     // the picky sums below depend on what is on the shortlist
        auto draw = [&] { Sum x = rng(); return x << 64 | rng(); };
        for (auto& x : mix) x = draw() | 1;
        const Sum flat[2] = {draw() | 1, draw() | 1};
        auto mixed = [&](const double* u) {
            Sum t = 0;
            for (int k = 0; k < D; k++) {                   // whole numbers, unless warding or insanity is capped
                double v = u[k] * (real ? 1e9 : k > m ? 1 : 1024 * (k ? rs[k - 1] : gs));
                t += Sum(__int128(std::llround(v))) * mix[k];
            }
            return t;
        };
        sums.resize(cands.size()); picky_sums.assign(cands.size(), 0); jewel_sums.resize(jewels.size());
        std::map<std::array<int, 3>, Sum> picky;
        for (size_t i = 0; i < cands.size(); i++) {
            const Cand& c = cands[i];
            sums[i] = mixed(&U[i * stride]);
            for (int k = 0; k < 2; k++) if (capped[k]) sums[i] += Sum(std::llround(c.x[WAR + k])) * flat[k];
            if (!c.picky) continue;
            auto [at, fresh] = picky.try_emplace({c.need, c.bars, c.odd ? -1 - int(i) : c.sockets}, 0);
            if (fresh) at->second = draw();
            picky_sums[i] = at->second;
        }
        for (size_t j = 0; j < jewels.size(); j++) jewel_sums[j] = mixed(&JU[j * stride]);
    }
    struct Picked {
        alignas(64) double base[MAXD] = {};                 // what the fixed pieces add up to
        int fixed = 0, piece[6]; bool filled[6] = {};
        uint32_t magics = 0, styles = 0; bool blank_magic = false, blank_style = false;
        bool exact = false;                                 // have the caps been applied?
    };
    struct Node : Picked {
        std::vector<int> fill[6];                           // the jewels of each picky piece
        int left[BLOCKS] = {};
        std::vector<int> act[BLOCKS];
    };
    /// One way to fill the sockets of a piece: the jewels in order, and what the site shows for the slot.
    struct alignas(64) Way { double row[MAXD]; double worth; int n; std::array<int, 6> order; };
    static constexpr int P = 16, LEVELS = 64;               // sets of prices to compare at; steps to tell apart in each
    struct Lanes;
    struct Pool {                                           // columns of earlier linear programs
        static constexpr int SIZE = 64;
        struct One { alignas(64) double u[MAXD]; int block = 0, n = 0, id[3] = {}; };
        std::vector<One> all = std::vector<One>(SIZE), fresh; int next = 0;
        std::vector<unsigned> seen; unsigned now = 0;       // which pieces are in play, by the number of the case
    };
    struct Worker {
        Pool pool;
        std::unique_ptr<Simplex> lp = std::make_unique<Simplex>();
        std::unique_ptr<Fills> F;
        std::vector<double> jv;
        std::vector<u64, Aligned<u64>> bits; bool made[P * LEVELS] = {}; int ends[LEVELS]; int hits[P] = {};                 // see accessories()
        Table kept_rows, way_worth[6], Rtop;
        /// The jewels a set of pieces could have, as how many of each kind of half
        struct List {
            int n = 0; Table slack;                         // [k * stride]: what the site's numbers could reach at most, less what they have to
            std::vector<uint8_t, Aligned<uint8_t>> count;   // [k * 64]
        } list;
        Table way_loss[6]; std::vector<uint8_t, Aligned<uint8_t>> way_count[6]; std::vector<int> way_fits[6];
        int index = 0;                                      // which worker this is, from 0
        Table worth[BLOCKS]; alignas(64) double worth_ext[MAXD] = {}; bool worth_fills = false;       // what each piece of a node was worth when all were last looked at, and at which prices
        std::vector<double> first;                          // the same for the accessories that are still in play
        long ticks = 0, beats = 0, leaf_runs = 0, patience = 0, accepts = 0;                        // accepts: sets of pieces that had a chance
        std::unique_ptr<Lanes> lanes;
        Floats V, V16, best;                                // V16: V again, lane by lane, that is all pieces in lane 0, then all in lane 1. best: of the pieces after each one
        std::vector<std::pair<double, int>> order; std::vector<int> id, group;          // the accessories being tried, best first
        Table JV, Jtop; std::vector<std::pair<double, int>> kinds; std::vector<int> used, count, have; std::vector<Way> ways[6];   // the same for the jewels
    };

    struct Mix { size_t operator()(Sum x) const { return size_t(x >> 64); } };
    /// Sums that no jewels can bring to this goal. The workers share them, because some take millions of steps to find out.
    struct Barren {
        struct alignas(64) Part { std::mutex lock; std::unordered_map<Sum, double, Mix> sums; } parts[64];
        Part& part(const Sum& s) { return parts[Mix{}(s) >> 7 & 63]; }
        bool has(const Sum& s, double goal) { auto& p = part(s); std::lock_guard l(p.lock); auto at = p.sums.find(s); return at != p.sums.end() && at->second <= goal; }
        void add(const Sum& s, double goal) { auto& p = part(s); std::lock_guard l(p.lock); auto [at, fresh] = p.sums.try_emplace(s, goal); if (!fresh) at->second = std::min(at->second, goal); }
        void clear() { for (auto& p : parts) p.sums.clear(); }
    } barren;
    std::deque<Node> queue; std::condition_variable wake; int busy = 0; std::atomic<int> waiting{0};

    bool compatible(const Picked& nd, const Brief& c) const {
        if (!c.typed) return true;
        if (c.tmpl) return c.arcanium ? !nd.magics : !nd.styles;
        if (c.arcanium ? nd.blank_magic : nd.blank_style) return false;
        uint32_t mag = nd.magics | (c.magic >= 0 ? 1u << c.magic : 0), sty = nd.styles | (c.style >= 0 ? 1u << c.style : 0);
        int room = 2, used = 0;                             // 2 magics, or 2 styles, or 1 of each. Named ones count as taken
        if (ask.magics) room -= int(ask.magics->size()); else used += std::popcount(mag);
        if (ask.styles) room -= int(ask.styles->size()); else used += std::popcount(sty);
        return used <= room;
    }
    void fix(Picked& nd, int id) const {
        const Brief& c = brief[size_t(id)];
        nd.piece[nd.fixed] = id; nd.filled[nd.fixed] = !c.picky; nd.fixed++;
        for (int k = 0; k < D; k++) nd.base[k] += U[size_t(id) * stride + k];
        if (c.magic >= 0) nd.magics |= 1u << c.magic;
        if (c.style >= 0) nd.styles |= 1u << c.style;
        nd.blank_magic |= c.tmpl && c.arcanium; nd.blank_style |= c.tmpl && c.typed && !c.arcanium;
    }

    void soon(int id) const { __builtin_prefetch(&U[size_t(id) * stride]); if (stride > 8) __builtin_prefetch(&U[size_t(id) * stride + 8]); __builtin_prefetch(&brief[size_t(id)]); }
    struct Evaluator {                                      // values of the candidates at some prices
        const Search& S; const double* ext; Fills& F;
        double operator()(int id) const {
            const Brief& c = S.brief[size_t(id)];
            double v = dot(&S.U[size_t(id) * S.stride], ext, S.stride);
            if (c.picky) v += F.value(c.bars, c.sockets, c.need);
            return v;
        }
    };

    bool node_bound(const Node& nd, Worker& wk, Bound& bd, const std::vector<int>& list, double bar, bool whole = false) {
        int blocks[20], n = 0; bool musts[20]; int fills = 0; bool picky = false;
        for (int b = 0; b < BLOCKS; b++) if (nd.left[b] && !nd.act[b].empty()) { musts[n] = must[b]; blocks[n++] = b; }
        int pieces = n;
        for (int i = 0; i < nd.fixed; i++) if (!nd.filled[i]) { musts[n] = true; blocks[n++] = i; fills++; }
        bool noisy = false;
        for (int q = 0; q < lesses; q++) noisy |= nd.base[m + 2 + q] > 0;
        if (noisy) { musts[n] = false; blocks[n++] = -1; }
        for (int b = 0; b < pieces; b++) for (int i : nd.act[blocks[b]]) picky |= brief[i].picky;
        int one[20]; Top top; const double* now_w = nullptr; alignas(64) double keep_w[16];
        std::vector<int> more[BLOCKS]; bool part = false;    // the lists start with the best pieces at the last prices
        for (int b = 0; b < pieces; b++) part |= nd.act[blocks[b]].size() > 4 * first_look;
        auto each = [&](int b, auto&& look) {
            const auto& act = nd.act[b];
            for (size_t k = 0; k < std::min(first_look, act.size()); k++) look(act[k]);
            for (int i : more[b]) look(i);
        };
        const bool quick = part;
        auto price = [&](const double* ext, const double* w, Fills& F, double* vals) {
            Evaluator ev{*this, ext, F};
            std::copy(w, w + 16, keep_w); now_w = keep_w;
            if (!part) { std::copy(ext, ext + MAXD, wk.worth_ext); wk.worth_fills = picky || fills; }
            for (int b = 0; b < n; b++) {
                vals[b] = -INF;
                if (b < pieces && !part) {                  // all of them
                    const auto& act = nd.act[blocks[b]]; Table& worth = wk.worth[blocks[b]]; worth.resize(act.size());
                    const bool several = blocks[b] == B_REST; int k;
                    if (several) top = Top{};
                    for (size_t q = 0; q < act.size(); q++) {
                        if (q + 8 < act.size()) soon(act[q + 8]);
                        const int i = act[q]; const double v = worth[q] = ev(i);
                        if (several) top.offer(v, brief[i].name, brief[i].sub, i); else if (v > vals[b]) { vals[b] = v; one[b] = i; }
                    }
                    Top::One got[3];
                    if (several) vals[b] = top.best(nd.left[B_REST], got, k);
                    if (quick) { if (several) for (int i = 0; i < k; i++) more[B_REST].push_back(got[i].id); else more[blocks[b]].push_back(one[b]); }
                } else if (b < pieces && blocks[b] == B_REST) {
                    top = Top{};
                    each(B_REST, [&](int i) { top.offer(ev(i), brief[i].name, brief[i].sub, i); });
                    int k; vals[b] = top.best(nd.left[B_REST], nullptr, k);
                } else if (b < pieces) {
                    each(blocks[b], [&](int i) { if (double v = ev(i); v > vals[b]) { vals[b] = v; one[b] = i; } });
                } else if (blocks[b] >= 0) {
                    const Cand& c = cands[nd.piece[blocks[b]]];
                    vals[b] = F.value(c.bars, c.sockets, c.need);
                } else {
                    vals[b] = 0;
                    for (int q = 0; q < lesses; q++) vals[b] += nd.base[m + 2 + q] * ext[m + 2 + q];
                }
            }
        };
        std::vector<Pool::One>& fresh = wk.pool.fresh; fresh.clear();                    // new columns. They go into the pool at the end, because it is in use
        auto column = [&](int b, double* out) {
            std::fill(out, out + MAXD, 0.0);
            auto tenth = [&](int s, double times) {
                out[0] -= times * G[s];
                for (int c = 0; c < m; c++) out[1 + c] -= times * A[c][s];
            };
            auto fill = [&](const Cand& c) {
                std::vector<int> js; wk.F->pick(c.bars, c.sockets, c.need, js);
                for (int j : js) for (int k = 0; k < D; k++) out[k] += JU[size_t(j) * stride + k];
            };
            auto add = [&](int id) {
                const Cand& c = cands[id];
                for (int k = 0; k < D; k++) out[k] += U[size_t(id) * stride + k];
                if (c.picky) fill(c);
                for (int s = 0; s < WAR; s++) if ((c.edge & less) >> s & 1 && now_w[s] < 0) tenth(s, 1);
            };
            if (b < pieces) {
                Top::One got[3]; int k = 1; got[0].id = one[b];
                if (blocks[b] == B_REST) top.best(nd.left[B_REST], got, k);
                for (int i = 0; i < k; i++) add(got[i].id);
                fresh.push_back({}); auto& o = fresh.back();
                std::copy(out, out + MAXD, o.u); o.block = blocks[b]; o.n = k; for (int i = 0; i < k; i++) o.id[i] = got[i].id;
            }
            else if (blocks[b] >= 0) fill(cands[nd.piece[blocks[b]]]);
            else for (int q = 0; q < lesses; q++) if (int s = less_stat[q]; now_w[s] < 0) tenth(s, nd.base[m + 2 + q]);
        };
        // The columns that the last few cases ended up with. The next case differs in one piece, so most of them fit there too.
        // A bad one can make the prices worse, but not wrong: the ceiling is worked out from the prices alone.
        const Pool::One* known[Pool::SIZE]; int row[Pool::SIZE], n_known = 0;
        if (pieces) {
            const unsigned now = ++wk.pool.now; wk.pool.seen.resize(cands.size(), 0);
            int row_of[BLOCKS]; std::fill(row_of, row_of + BLOCKS, -1);
            for (int b = 0; b < pieces; b++) { row_of[blocks[b]] = b; for (int i : nd.act[blocks[b]]) wk.pool.seen[size_t(i)] = now; }
            for (auto& o : wk.pool.all) {
                if (!o.n || row_of[o.block] < 0 || o.n > nd.left[o.block]) continue;
                bool fits = true; for (int i = 0; i < o.n; i++) fits &= wk.pool.seen[size_t(o.id[i])] == now;
                if (fits) { row[n_known] = row_of[o.block]; known[n_known++] = &o; }
            }
        }
        const int wide_ = (m + 2 + 7) / 8 * 8;
        auto spare = [&](const double* ext, const double* y, double tol, int& block) -> const double* {
            int top = -1; double most = tol;
            for (int k = 0; k < n_known; k++) if (const double v = dot(known[k]->u, ext, wide_) - y[row[k]]; v > most) { most = v; top = k; }
            if (top < 0) return nullptr;
            block = row[top]; return known[top]->u;
        };
        double lack[MAXM];
        for (int c = 0; c < m; c++) lack[c] = rhs[c] - nd.base[1 + c];
        const bool open = find_prices(nd.base[0], lack, nd.base[m + 1], n, musts, list, picky || fills, price, column, spare, bd, *wk.lp, wk.jv.data(), *wk.F, bar, whole, &part);
        for (auto& o : fresh) { wk.pool.all[wk.pool.next] = o; wk.pool.next = (wk.pool.next + 1) % Pool::SIZE; }
        return open;
    }

    void process(Node& nd, Worker& wk) {
        if (stop.load(std::memory_order_relaxed)) return;
        if ((++wk.ticks & 7) == 0 && out_of_time()) return;
        stats.nodes.fetch_add(1, std::memory_order_relaxed);
        for (int b = 0; b < BLOCKS; b++) if (nd.left[b] && nd.act[b].empty()) { if (must[b]) return; nd.left[b] = 0; }
        Bound bd;
        if (!node_bound(nd, wk, bd, jcore, bar_now())) return;
        alignas(64) double w[16]; weights(bd.ext, w);
        auto room = [&] { return room_of(bd); };
        bool open = false;
        for (int b = 0; b < BLOCKS; b++) open |= nd.left[b] > 0;
        if (!open) { leaf(nd, wk); return; }
        const bool known = std::equal(bd.ext, bd.ext + D, wk.worth_ext);                 // the best prices were the last ones: then all of this has been worked out
        if (ask.atlantean() && !(known && wk.worth_fills)) {
            tall_all.values(m, bd.ext, wk.jv.data());
            wk.F->reset(jall, wk.jv.data());
        }

        Evaluator ev{*this, bd.ext, *wk.F};
        auto worth_of_all = [&](int b) -> const Table& {
            const auto& act = nd.act[b]; Table& v = wk.worth[b];
            if (!known) { v.resize(act.size()); for (size_t k = 0; k < act.size(); k++) { if (k + 8 < act.size()) soon(act[k + 8]); v[k] = ev(act[k]); } }
            return v;
        };
        using Kid = std::pair<double, int>;                 // what it costs, which piece (-1: leave the slot empty)
        std::vector<Kid> kids[BLOCKS]; int pick = -1; double now = room();
        for (int b = 0; b < BLOCKS; b++) {
            if (!nd.left[b]) continue;
            auto& list = kids[b];
            if (b == B_REST) {
                Top top; const Table& v = worth_of_all(b); wk.first.clear();
                for (size_t k = 0; k < v.size(); k++) { int i = nd.act[b][k]; top.offer(v[k], brief[i].name, brief[i].sub, i); }
                int n; const double all = top.best(nd.left[b], nullptr, n);
                double others[3]; for (int sub = 0; sub < 3; sub++) others[sub] = top.best(nd.left[b] - 1, nullptr, n, -1, sub);
                for (size_t k = 0; k < v.size(); k++) {
                    const Brief& c = brief[nd.act[b][k]];
                    const double cost = all - v[k] - (top.has(c.name) ? top.best(nd.left[b] - 1, nullptr, n, c.name, c.sub) : others[c.sub]);
                    if (cost <= now) { list.emplace_back(cost, nd.act[b][k]); wk.first.push_back(v[k]); }
                }
                if (all <= now) list.emplace_back(all, -1);
            } else {
                double top = must[b] ? -INF : 0; const Table& v = worth_of_all(b);
                for (size_t k = 0; k < v.size(); k++) top = std::max(top, v[k]);
                for (size_t k = 0; k < v.size(); k++) if (top - v[k] <= now) list.emplace_back(top - v[k], nd.act[b][k]);
                if (!must[b] && top <= now) list.emplace_back(top, -1);
            }
            if (list.empty()) return;
            if (pick < 0 || pick == B_REST || (b != B_REST && list.size() < kids[pick].size())) pick = b;
        }
        if (pick == B_REST) return accessories(nd, wk, bd, kids[B_REST]);
        for (int b = 0; b < BLOCKS; b++) std::sort(kids[b].begin(), kids[b].end());
        if (kids[pick].size() > 3) sift(nd, wk, bd, kids, pick);
        std::vector<Node> later;
        for (size_t k = 0; k < kids[pick].size(); k++) {
            auto [cost, id] = kids[pick][k];
            if (cost > room() || stop.load(std::memory_order_relaxed)) break;
            Node ch;
            ch.fixed = nd.fixed; std::copy(nd.piece, nd.piece + 6, ch.piece); std::copy(nd.filled, nd.filled + 6, ch.filled);
            std::copy(nd.base, nd.base + MAXD, ch.base);
            ch.magics = nd.magics; ch.styles = nd.styles; ch.blank_magic = nd.blank_magic; ch.blank_style = nd.blank_style;
            std::copy(nd.left, nd.left + BLOCKS, ch.left);
            if (id < 0) ch.left[pick] = 0; else { ch.left[pick]--; fix(ch, id); }
            const bool strict = id >= 0 && brief[id].typed;       // otherwise what fitted before still fits
            for (int b = 0; b < BLOCKS; b++) {
                if (!ch.left[b]) continue;
                const auto& list = kids[b]; const double spare = room() - cost;          // the costs add up, and the lists are sorted by them
                if (b != pick && !strict) { for (auto& kid : list) { if (kid.first > spare) break; if (kid.second >= 0) ch.act[b].push_back(kid.second); } if (id >= 0) drop_outdone(id, ch.act[b]); continue; }
                // Accessories can come in any order, so only add ones further down the list
                for (size_t q = b == pick ? k + 1 : 0; q < list.size() && list[q].first <= spare; q++) {
                    int i = list[q].second;
                    if (i < 0 || !compatible(ch, brief[i])) continue;
                    if (b == pick && (brief[i].name == brief[id].name || (brief[i].sub && brief[i].sub == brief[id].sub))) continue;
                    ch.act[b].push_back(i);
                }
                if (id >= 0) drop_outdone(id, ch.act[b]);
            }
            if (waiting.load(std::memory_order_relaxed) > 0 || wk.index >= threads - helpers.load(std::memory_order_relaxed)) {
                { std::lock_guard g(lock); queue.push_back(std::move(ch)); }
                wake.notify_all();                          // notify_one could wake a worker that is on a break
            } else process(ch, wk);
        }
    }

    /// Every set of jewels that brings the stat of Variant::zero to 0, give or take float noise. show(jewels, how many, worth): go on?
    template <class Show>
    void each_exact(const Cand& c, const std::vector<std::pair<double, int>>& list, Show show) const {
        const int s = variants[size_t(c.variant)].gives, lack = -int(std::lround((c.part[0][s] + c.part[1][s]) * 10));
        std::vector<std::vector<int>> with(size_t(std::max(lack, 0)) + 1);               // places in the list, by how much of the stat they have
        for (size_t k = 0; k < list.size(); k++) if (const int x = jewels[size_t(list[k].second)].x[s]; x <= lack) with[size_t(x)].push_back(int(k));
        int js[6]; bool more = true;
        auto go = [&](auto&& self, int n, int from, int left, double v) -> void {
            if (!left) more = more && show(js, n, v);
            if (n == c.sockets || !more) return;
            auto add = [&](int k) { js[n] = list[size_t(k)].second; self(self, n + 1, k, left - jewels[size_t(js[n])].x[s], v + list[size_t(k)].first); };
            if (n + 1 == c.sockets) { const auto& of = with[size_t(left)]; for (auto k = std::lower_bound(of.begin(), of.end(), from); k != of.end() && more; ++k) add(*k); }
            else for (int k = from; k < int(list.size()) && more; k++) if (jewels[size_t(list[size_t(k)].second)].x[s] <= left) add(k);
        };
        if (lack >= 0) go(go, 0, 0, lack, 0);
    }

    /// Picks the jewels of a picky piece: every set that gives it what it needs and isn't too costly.
    void fill_jewels(Node& nd, Worker& wk, const double* ext, double room) {
        int at = 0;
        while (nd.filled[at]) at++;
        const Cand& c = cands[nd.piece[at]];
        std::vector<std::pair<double, int>> list;
        const int gives = variants[size_t(c.variant)].gives; const bool exact = variants[size_t(c.variant)].zero >= 0; bool other = false;
        auto fetch = [&](const std::vector<int>& from) {
            list.clear();
            for (int j : from) if (c.bars == 6 || !(jewels[j].mask >> c.bars & 1)) list.emplace_back(dot(&JU[size_t(j) * stride], ext, stride), j);
            std::sort(list.begin(), list.end(), std::greater<>());
        };
        auto right = [&](std::vector<int> js) {               // does some order give the stat that this piece stands for?
            std::sort(js.begin(), js.end());
            do if (gives_with(c, js.data(), int(js.size())) == gives) return true; while (std::next_permutation(js.begin(), js.end()));
            other = true; return false;
        };
        fetch(exact ? jodd : jall);
        double top = wk.F->value(c.bars, c.sockets, c.need);
        std::vector<std::pair<double, std::vector<int>>> sets; std::vector<int> have;
        auto T = std::make_unique<std::array<std::array<double, 64>, 7>>();
        for (auto& t = wk.F->table(c.bars); int s : {0, 1, 2, 3, 4, 5, 6}) if (s <= c.sockets) std::copy(t[s], t[s] + 64, (*T)[s].begin());
        auto go = [&](auto&& self, size_t from, int need_, double v) -> void {
            if (!need_ && top - v <= room && (!c.odd || right(have))) sets.emplace_back(top - v, have);
            int left = c.sockets - int(have.size());
            if (!left) return;
            for (size_t k = from; k < list.size(); k++) {
                auto [gain, j] = list[k];
                int rest = need_ & ~jewels[j].mask;
                if (!need_ && (gain > 0 ? gain * left : gain) < top - room - v) break;   // the rest are no better
                if (top - (v + gain + (*T)[left - 1][rest]) > room) continue;
                have.push_back(j); self(self, k, rest, v + gain); have.pop_back();
            }
        };
        if (exact) each_exact(c, list, [&](const int* js, int n, double v) { std::vector<int> some(js, js + n); if (top - v <= room && right(some)) sets.emplace_back(top - v, some); return true; });
        else go(go, 0, c.need, 0);
        if (other && !exact) { sets.clear(); fetch(jodd); go(go, 0, c.need, 0); }
        std::sort(sets.begin(), sets.end());
        for (auto& [cost, js] : sets) {
            Node ch = nd;
            ch.filled[at] = true; ch.fill[at] = js;
            for (int j : js) for (int k = 0; k < D; k++) ch.base[k] += JU[size_t(j) * stride + k];
            if (!passes_all(ch, wk)) continue;
            leaf(ch, wk);
            if (stop.load(std::memory_order_relaxed)) return;
        }
    }

    // --------------------------------------------------------------- the last slots, without a linear program
    // Any prices give a true ceiling, so a build has to pass at all of the prices kept here. One lane of a
    // vector per set of prices: adding a piece and comparing takes a few instructions for all of them.
    struct Lanes {
        alignas(64) double ext[P][MAXD] = {};
        alignas(64) double row[MAXM + 1][P] = {};           // the same, by row
        double fixed[P] = {};                               // what the rules cost at these prices
        Floats V; std::vector<unsigned> at;                 // each candidate at each price, never rounded down, and when that was worked out
        unsigned clock = 0, news[P] = {};                   // when each lane got its prices
        std::unique_ptr<Fills> F[P];
        u64 changed = 0;                                    // lanes that got new prices
        long stamp[P] = {}, now = 0;                        // when a lane last ruled something out
        int oldest() const { return int(std::min_element(stamp + 1, stamp + P) - stamp); }
    };
    void set_lane(Worker& wk, int p, const double* ext) const {
        Lanes& L = *wk.lanes; L.changed |= u64(1) << p;
        std::copy(ext, ext + MAXD, L.ext[p]);
        L.fixed[p] = 0;
        for (int c = 0; c <= m; c++) L.row[c][p] = ext[c];
        for (int c = 0; c < m; c++) L.fixed[p] -= ext[1 + c] * rhs[c];
        L.fixed[p] += noise_at(ext);
        if (ask.atlantean()) {
            if (!L.F[p]) L.F[p] = std::make_unique<Fills>(*this);
            tall_all.values(m, ext, wk.jv.data());
            L.F[p]->reset(jall, wk.jv.data());
        }
        if (++L.clock == 0) { std::fill(L.at.begin(), L.at.end(), 0u); std::fill(L.news, L.news + P, 1u); L.clock = 1; }
        L.news[p] = L.clock;
    }
    /// What a candidate is worth in all lanes. Only the lanes with new prices take work. first: its worth in lane 0, if that is known
    const float* lane_row(Lanes& L, size_t i, const double* first = nullptr) const {
        float* v = &L.V[i * P];
        if (unsigned& at = L.at[i]; at != L.clock) {
            const Brief& c = brief[i]; int p = 0;
            if (first) v[p++] = float_above(*first);
            for (; p < P; p++) if (L.news[p] > at) v[p] = float_above(dot(&U[i * stride], L.ext[p], stride) + (c.picky ? L.F[p]->value(c.bars, c.sockets, c.need) : 0));
            at = L.clock;
        }
        return v;
    }
    static void add_row(double* a, const float* b) { for (int p = 0; p < P; p += 8) store(a + p, load(a + p) + load(b + p)); }
    /// Drops the choices for slot b that already fail at the prices in the lanes, whatever goes in the other slots.
    void sift(const Node& nd, Worker& wk, const Bound& bd, std::vector<std::pair<double, int>>* kids, int b) const {
        Lanes& L = *wk.lanes;
        const int lane = L.oldest(); L.stamp[lane] = ++L.now; set_lane(wk, lane, bd.ext);
        alignas(64) double rest[P]; alignas(64) float none[P] = {};
        for (int p = 0; p < P; p++) {
            rest[p] = dot(nd.base, L.ext[p], stride) + L.fixed[p];
            for (int i = 0; i < nd.fixed; i++) if (!nd.filled[i]) { const Cand& c = cands[nd.piece[i]]; rest[p] += L.F[p]->value(c.bars, c.sockets, c.need); }
        }
        for (int o = 0; o < BLOCKS; o++) {
            if (o == b || !nd.left[o]) continue;
            Top top[P]; alignas(64) double most[P]; std::fill(most, most + P, must[o] ? -INF : 0.0);
            for (auto [cost, i] : kids[o]) {
                if (i < 0) continue;
                const float* x = lane_row(L, size_t(i));
                if (o == B_REST) for (int p = 0; p < P; p++) top[p].offer(x[p], brief[i].name, brief[i].sub, i);
                else for (int p = 0; p < P; p += 8) store(most + p, larger(load(most + p), load(x + p)));
            }
            for (int p = 0; p < P; p++) { int n; rest[p] += o == B_REST ? top[p].best(nd.left[o], nullptr, n) : most[p]; }
        }
        std::erase_if(kids[b], [&](const std::pair<double, int>& kid) {
            return !passes(L, rest, kid.second < 0 ? none : lane_row(L, size_t(kid.second)), bar_now());
        });
    }
    static bool passes(Lanes& L, const double* a, const float* b, double bar) {
        for (int p = 0; p < P; p += 8)
            if (unsigned bad = below(load(a + p) + load(b + p), all(bar))) { L.stamp[p + std::countr_zero(bad)] = L.now; return false; }
        return true;
    }
    /// The same test once round_needs has had its say. Only for complete sets of pieces.
    bool passes_rounded(Lanes& L, const Node& nd, const double* a) const {
        const double bar = bar_now();
        V8 low[P / 8]; for (auto& x : low) x = all(bar);
        if (!has_odd(nd)) for (int c = 0; c <= m; c++) {      // odd pieces have other jewels, so other sums
            const double extra_ = waste_of(c, nd.base[c], bar);
            if (extra_ == 0) continue;
            const V8 waste = all(extra_);
            for (int p = 0; p < P; p += 8) low[p / 8] = madd(waste, load(&L.row[c][p]), low[p / 8]);
        }
        for (int p = 0; p < P; p += 8)
            if (unsigned bad = below(load(a + p), low[p / 8])) { L.stamp[p + std::countr_zero(bad)] = L.now; return false; }
        return true;
    }
    double room_of(const Bound& bd) const { return bd.L - bar_now() + 1e-7; }           // how much worse than the ceiling is still of interest
    double bar_of(double goal_) const { return (goal_ - extra) / gs - slip; }
    double bar_now() const { return bar.load(std::memory_order_relaxed); }              // anything with a lower ceiling than this can go

    void accessories(Node& nd, Worker& wk, const Bound& bd, const std::vector<std::pair<double, int>>& kids) {
        Lanes& L = *wk.lanes;
        set_lane(wk, 0, bd.ext);
        const int slots = nd.left[B_REST];
        wk.id.clear(); wk.order.clear();
        for (size_t k = 0; k < kids.size(); k++) if (const int i = kids[k].second; i >= 0) wk.order.emplace_back(-wk.first[k], i);
        std::sort(wk.order.begin(), wk.order.end());        // best first
        for (auto [v, i] : wk.order) wk.id.push_back(i);
        const int n = int(wk.id.size()), lots = (n + 511) / 512;                         // 512 pieces to a lot
        const size_t length = size_t(n / 16 + 1) * 16;      // of a lane in V16
        wk.V.resize(size_t(n + 1) * P); wk.V16.resize(length * P); wk.best.resize(size_t(slots) * (n + 1) * P); wk.group.resize(n);
        for (int k = 0; k < n; k++) wk.group[k] = brief[wk.id[k]].group;
        alignas(64) double acc[4][P];
        int chosen[3]; int depth = 0; const int before = nd.fixed;
        alignas(64) double start[MAXD]; std::copy(nd.base, nd.base + MAXD, start);
        auto rest = [&](int count, int from) { return &wk.best[(size_t(count) * (n + 1) + from) * P]; };
        auto first_part = [&](int p) {                      // what the fixed pieces are worth in lane p
            double a = dot(start, L.ext[p], stride) + L.fixed[p];
            for (int i = 0; i < before; i++) if (!nd.filled[i]) { const Brief& c = brief[nd.piece[i]]; a += L.F[p]->value(c.bars, c.sockets, c.need); }
            acc[0][p] = a;
            for (int d = 0; d < depth; d++) acc[d + 1][p] = acc[d][p] + lane_row(L, size_t(chosen[d]))[p];
        };
        // Which pieces are worth at least so much in a lane, one bit each, for LEVELS amounts per lane: the thresholds are rounded
        // down to one of those, so nothing is missed. A row is made when it is first asked for.
        wk.bits.resize(size_t(lots) * 8 * P * LEVELS);
        alignas(64) float from_[P], step_[P], per_[P], most_[P];
        auto scale = [&](int p) {                           // no threshold is lower than what the third piece needs next to the best two
            const double lo = bar_now() - acc[0][p] - (slots > 1 ? rest(slots - 1, 0)[p] : 0.0);
            from_[p] = float(std::min(lo, double(most_[p]))); step_[p] = (most_[p] - from_[p]) / LEVELS; per_[p] = step_[p] > 0 ? 1 / step_[p] : 0;
            std::fill(wk.made + p * LEVELS, wk.made + (p + 1) * LEVELS, false);
        };
        auto column = [&](int p) {                          // everything that depends on lane p
            first_part(p);
            float one = 0, two = 0; int who = 0;            // the best one or two of what is left
            for (int k = n - 1; k >= 0; k--) {
                const float v = wk.V[size_t(k) * P + p] = wk.V16[size_t(p) * length + k] = lane_row(L, size_t(wk.id[k]))[p];
                if (wk.group[k] == who) one = std::max(one, v);
                else if (v > one) { two = one; one = v; who = wk.group[k]; }
                else if (v > two) two = v;
                if (slots > 1) rest(1, k)[p] = one;
                if (slots > 2) rest(2, k)[p] = float_above(double(one) + two);
            }
            most_[p] = one; scale(p);
        };
        {                                                   // all lanes at once
            F16 one = {}, two = {}; I16 who = {}; alignas(64) float lot[16][16];
            for (int c = 1; c < slots; c++) std::fill(rest(c, n), rest(c, n) + P, 0.0f);
            for (int k = n; k < int(length); k++) std::fill(lot[k % 16], lot[k % 16] + 16, -HUGE_VALF);
            if (n % 16 == 0) turned(lot[0], &wk.V16[size_t(n)], length);
            for (int k = n - 1; k >= 0; k--) {
                if (k >= 8) { const size_t soon = size_t(wk.id[k - 8]); __builtin_prefetch(&L.V[soon * P]); __builtin_prefetch(&U[soon * stride]); }
                const double first = -wk.order[k].first; const F16 x = sixteen(lane_row(L, size_t(wk.id[k]), &first)); const I16 mine = wk.group[k] - I16{};
                sixteen(&wk.V[size_t(k) * P]) = sixteen(lot[k % 16]) = x;
                const I16 better = x > one;
                two = who == mine ? two : better ? one : x > two ? x : two;
                who = better ? mine : who; one = better ? x : one;
                if (slots > 1) sixteen(rest(1, k)) = one;
                if (slots > 2) sixteen(rest(2, k)) = sum_above(one, two);
                if (k % 16 == 0) turned(lot[0], &wk.V16[size_t(k)], length);
            }
            sixteen(most_) = one;
            for (int p = 0; p < P; p++) { first_part(p); if (n) scale(p); }
            for (int level = LEVELS - 1, k = 0; level >= 0; level--) {                   // lane 0 is sorted, so a level of it ends somewhere
                while (level && k < n && wk.V16[size_t(k)] >= from_[0] + float(level) * step_[0]) k++;
                wk.ends[level] = level ? k : n;
            }
        }
        int turn[P]; std::iota(turn, turn + P, 0); std::stable_sort(turn, turn + P, [&](int a, int b) { return wk.hits[a] > wk.hits[b]; });
        for (int& x : wk.hits) x /= 2;
        auto row_of = [&](int p, int level) -> const u64* {
            u64* row = &wk.bits[size_t(p * LEVELS + level) * size_t(lots) * 8];
            if (bool& made = wk.made[p * LEVELS + level]; !made) {
                made = true;
                const F16 least = (level ? from_[p] + float(level) * step_[p] : -HUGE_VALF) - F16{}; const float* v = &wk.V16[size_t(p) * length];
                for (int w = 0; w < lots * 8; w++) {
                    u64 x = 0;
                    for (int q = 0; q < 4; q++) if (const int k = w * 64 + q * 16; k < n) x |= u64(~below(sixteen(v + k), least) & 0xffffu) << 16 * q;
                    row[w] = x;
                }
            }
            return row;
        };
        // What is still missing in each lane, never rounded up
        auto lack = [&] {
            alignas(64) double x[P]; alignas(64) float least[P]; const V8 bar = all(bar_now() - 1e-9);
            for (int p = 0; p < P; p += 8) store(x + p, bar - load(acc[depth] + p));
            floats_below(x, least); return sixteen(least);
        };
        auto enough = [&](F16 x, F16 least) {
            if (const unsigned bad = below(x, least)) { L.stamp[std::countr_zero(bad)] = L.now; return false; }
            return true;
        };
        // The first piece from `from` on that is worth enough in every lane, or n. Nearly all the time goes here, so 512 at once
        auto find = [&](F16 want, int from) -> int {
            if ((++wk.beats & 0xfff) == 0 && out_of_time()) return n;
            if (below(sixteen(most_), want)) return n;
            const F16 lo = sixteen(from_), step = sixteen(step_), top = F16{} + float(LEVELS - 1);
            F16 x = (want - lo) * sixteen(per_);
            x = x > F16{} ? x : F16{}; x = x < top ? x : top;
            I16 level = __builtin_convertvector(x, I16);
            level = lo + __builtin_convertvector(level, F16) * step <= want ? level : level - 1;             // the division can be off by one
            level = level > 0 && lo + __builtin_convertvector(level, F16) * step <= want ? level : I16{};    // 0: anything goes
            const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
            using U8 = u64 __attribute__((vector_size(64)));
            auto part = [&](int q, int lot) { return *reinterpret_cast<const U8*>(row[q] + size_t(lot) * 8); };
            const int end = (wk.ends[level[0]] + 511) / 512;
            if (wk.beats % 64 == 0 && from / 512 < end) {   // now and then, look which lanes rule out the most
                U8 in = part(0, from / 512); int q = 1;
                while (q < P && any(in)) { if (q >= 8) row[q] = row_of(turn[q], level[turn[q]]); in &= part(q++, from / 512); }
                if (!any(in)) wk.hits[turn[q - 1]]++;
            }
            int rows = 8;
            for (int lot = from / 512; lot < end; lot++) {
                U8 in = part(0, lot); for (int q = 1; q < 8; q++) in &= part(q, lot);
                if (!any(in)) continue;
                for (; rows < P; rows++) row[rows] = row_of(turn[rows], level[turn[rows]]);
                for (int q = 8; q < P; q++) in &= part(q, lot);
                if (!any(in)) continue;
                for (int w = lot == from / 512 ? from % 512 / 64 : 0; w < 8; w++) {
                    u64 left = in[w]; const int at = lot * 512 + w * 64;
                    if (at < from) left &= ~u64(0) << (from - at);
                    for (; left; left &= left - 1)
                        if (const int k = at + std::countr_zero(left); k < n && enough(sixteen(&wk.V[size_t(k) * P]), want)) return k;
                }
            }
            return n;
        };
        auto go = [&](auto&& self, int left, int from) -> void {
            alignas(64) static constexpr float none[P] = {};
            if (passes(L, acc[depth], none, bar_now()) && passes_rounded(L, nd, acc[depth])) {
                L.changed = 0; wk.leaf_runs++;
                leaf(nd, wk);
                for (u64 k = L.changed; k; k &= k - 1) column(std::countr_zero(k));
                if (stop.load(std::memory_order_relaxed)) return;
            }
            if (!left) return;
            auto clash = [&](int k) {                       // can't be worn with the others
                for (int d = 0; d < depth; d++) if (brief[chosen[d]].group == wk.group[k]) return true;
                return !compatible(nd, brief[wk.id[k]]);
            };
            auto use = [&](int k, int next) {               // next: where to go on for the rest
                if (clash(k)) return;
                const int id = wk.id[k];
                alignas(64) double keep[MAXD]; std::copy(nd.base, nd.base + MAXD, keep);
                uint32_t mag = nd.magics, sty = nd.styles; bool bm = nd.blank_magic, bs = nd.blank_style;
                fix(nd, id); nd.left[B_REST]--;
                std::copy(acc[depth], acc[depth] + P, acc[depth + 1]); add_row(acc[depth + 1], &wk.V[size_t(k) * P]);
                chosen[depth++] = id;
                self(self, left - 1, next);
                depth--; nd.fixed--; nd.left[B_REST]++;
                nd.magics = mag; nd.styles = sty; nd.blank_magic = bm; nd.blank_style = bs;
                std::copy(keep, keep + MAXD, nd.base);
            };
            F16 want = lack();
            if (left == 1) {
                for (int k = from; (k = find(want, k)) < n; k++) { use(k, k + 1); if (stop.load(std::memory_order_relaxed)) return; want = lack(); }
                return;
            }
            for (int k = from; k < n; k++) {
                const F16 v = sixteen(&wk.V[size_t(k) * P]); int next = k + 1;
                if (const unsigned bad = below(sum_above(v, sixteen(rest(left - 1, k + 1))), want)) {
                    if (bad & 1) return;                    // sorted by lane 0
                    L.stamp[std::countr_zero(bad)] = L.now;
                    if ((++wk.beats & 0xffff) == 0 && out_of_time()) return;
                    continue;
                }
                if (left == 2)                              // most of the time nothing goes with these two: then there is no need to set them up
                    if (const F16 last = gap_below(want, v); below(F16{}, last) && (clash(k) || (next = find(last, k + 1)) == n)) continue;
                use(k, next);
                if (stop.load(std::memory_order_relaxed)) return;
                want = lack();
            }
        };
        go(go, slots, 0);
    }

    bool passes_all(const Node& nd, Worker& wk) const {     // for a complete set of pieces
        Lanes& L = *wk.lanes; alignas(64) double a[P]; alignas(64) constexpr float none[P] = {};
        for (int p = 0; p < P; p++) {
            a[p] = dot(nd.base, L.ext[p], stride) + L.fixed[p];
            for (int i = 0; i < nd.fixed; i++) if (!nd.filled[i]) { const Cand& c = cands[nd.piece[i]]; a[p] += L.F[p]->value(c.bars, c.sockets, c.need); }
        }
        return passes(L, a, none, bar_now()) && passes_rounded(L, nd, a);
    }
    /// Jewels can't make up for just any lack: the next total they can make is usually more, and the difference is lost. How much is that?
    bool has_odd(const Picked& nd) const { bool any = false; for (int i = 0; i < nd.fixed; i++) any |= cands[size_t(nd.piece[i])].odd; return any && !jodd.empty(); }
    double waste_of(int c, double have, double bar) const {
        const Sums& by = sums_of[c]; const double lack = (c ? rhs[c - 1] : bar + slip) - have;
        if (by.per == 0 || lack <= 0) return 0;
        const double least = std::ceil(lack * by.per - 1e-7);
        const double made = least < double(by.next.size()) ? by.next[size_t(least)] : least;
        return std::max(0.0, made / by.per - lack - 1e-9);                               // the last bit is for float noise
    }
    void round_needs(double* base, double bar) const { for (int c = 0; c <= m; c++) base[c] -= waste_of(c, base[c], bar); }

    int picky_sockets(const Node& nd) const { int n = 0; for (int i = 0; i < nd.fixed; i++) if (!nd.filled[i]) n += cands[nd.piece[i]].sockets; return n; }

    /// All the pieces are fixed. Leaves the prices it found in a lane.
    void leaf(Node& nd, Worker& wk) {
        if ((++wk.ticks & 63) == 0 && out_of_time()) return;
        Sum total = 0; bool filled = true;
        for (int i = 0; i < nd.fixed; i++) {
            total += sums[nd.piece[i]]; filled &= nd.filled[i];
            if (!nd.filled[i]) total += picky_sums[nd.piece[i]]; else for (int j : nd.fill[i]) total += jewel_sums[j];
        }
        if (barren.has(total, need.load(std::memory_order_relaxed))) return;
        stats.leaves.fetch_add(1, std::memory_order_relaxed);
        int keep[BLOCKS]; std::copy(nd.left, nd.left + BLOCKS, keep); std::fill(nd.left, nd.left + BLOCKS, 0);
        alignas(64) double before_caps[MAXD]; std::copy(nd.base, nd.base + MAXD, before_caps);
        const bool first = !nd.exact && (capped[0] || capped[1]);
        if (first) {
            double x[NS] = {};
            for (int i = 0; i < nd.fixed; i++) for (int s = WAR; s < NS; s++) x[s] += cands[nd.piece[i]].x[s];
            apply_caps(x, nd.base); nd.exact = true;
        }
        alignas(64) double exact[MAXD]; std::copy(nd.base, nd.base + MAXD, exact);
        const double goal_now = need, bar = bar_of(goal_now);                            // one bar throughout, or the rounding is off
        const bool odd = has_odd(nd);
        if (!odd) round_needs(nd.base, bar);
        Bound bd;
        const bool open = node_bound(nd, wk, bd, jcore, bar, true);
        const int lane = wk.lanes->oldest();
        wk.lanes->stamp[lane] = ++wk.lanes->now;
        set_lane(wk, lane, bd.ext);
        if (open) {
            const long before = wk.accepts;
            if (!filled && real) {
                for (int j : jall) wk.jv[j] = dot(&JU[size_t(j) * stride], bd.ext, stride);
                wk.F->reset(jall, wk.jv.data());
                fill_jewels(nd, wk, bd.ext, room_of(bd));
            } else {
                nd.base[m + 1] += picky_sockets(nd);        // count as if any jewel could go anywhere, which only helps
                if (!maxima || count_halves(nd, nd.base, wk, lane, true, bar, true)) {   // not even without the maximums?
                    const bool hope = real || count_halves(nd, nd.base, wk, lane, true, bar);
                    bool listed = false;
                    if (hope && listable && !odd) {
                        bool seen = false; wk.list.n = 0; wk.list.slack.clear(); wk.list.count.clear();
                        listed = count_once(nd, nd.base, wk, lane, true, bar, false, most_steps[1], seen, exact);
                    }
                    std::copy(exact, exact + MAXD, nd.base);
                    if (real) count_halves(nd, nd.base, wk, lane, false, 0);
                    else if (hope) {
                        wk.accepts++; wk.patience = patience;
                        if (rival > goal_now) set_need(rival);
                        fill_slots(nd, wk, bd, lane, listed, bar);
                        if (rival > goal_now && need == rival) set_need(goal_now);
                    }
                }
            }
            if (wk.accepts == before && !stop.load(std::memory_order_relaxed)) barren.add(total, goal_now);
        }
        std::copy(keep, keep + BLOCKS, nd.left); std::copy(before_caps, before_caps + MAXD, nd.base);
        if (first) nd.exact = false;
    }

    // --------------------------------------------------------------- how many of each jewel
    // A fused jewel is two halves, each half worth the same whatever it is fused with, except that the site rounds
    // the jewel down. So count halves first, as if nothing was rounded, and only then pair them up.
    struct Halves {
        int n = 0; Table H;                                 // each kind of half: at least its share of any jewel it is in
        Table loss;                                         // [a * n + b]: what rounding takes off the two halves
        std::vector<int> jewel;                             // [a * n + b]: the jewel, or -1 if there is none, or -2: empty socket
    } core, loose;                                          // loose: as if there were no maximums, so only the best tiers matter
    unsigned maxima = 0;                                    // rows that jewels can only make worse
    std::vector<std::array<int, 2>> stand_in;               // for each jewel in play: two halves of `core` that make one at least as good
    int empty_half = -1; bool listable = false;             // an empty socket is two of these, if that can be of use. Does every jewel have a stand-in?
    std::atomic<bool> gave_up{false};
    /// Drops jewels that another one matches in every rule, noise aside.
    void thin_plainly(std::vector<int>& list, unsigned skip) const {
        std::vector<int> keep;
        for (int q : list) {
            const double* uq = &JU[size_t(q) * stride]; bool out = false;
            for (int p : keep) {
                const double* up = &JU[size_t(p) * stride]; bool all = true;
                for (int c = 0; c <= m && all; c++) all = skip >> c & 1 || up[c] >= uq[c] - 1e-12;
                if (all) { out = true; break; }
            }
            if (!out) keep.push_back(q);
        }
        list = keep;
    }
    /// Drops halves that another half could replace in every jewel, noise aside. What is left: all jewels made of the others.
    std::vector<int> outclass_halves(const std::vector<int>& list, unsigned skip) const {
        using Kind = std::array<int, 2>;
        std::vector<Kind> kinds; std::vector<int> out;
        auto note = [&](Kind k) { if (std::find(kinds.begin(), kinds.end(), k) == kinds.end()) kinds.push_back(k); };
        for (int j : list) {
            const Socketed& d = jewels[j].def;
            if (d.fused < 0) out.push_back(j); else { note({d.gem, d.tier}); note({d.fused, d.fused_tier}); }
        }
        const int n = int(kinds.size());
        std::vector<int> pair(size_t(n) * n, -1);
        for (int a = 0; a < n; a++) for (int b = 0; b < n; b++)
            for (auto& key : {std::array{kinds[a][0], kinds[a][1], kinds[b][0], kinds[b][1]}, std::array{kinds[b][0], kinds[b][1], kinds[a][0], kinds[a][1]}})
                if (auto at = by_def.find(key); at != by_def.end()) pair[size_t(a) * n + b] = at->second;
        auto worth = [&](int j, int c) { return j < 0 ? 0.0 : JU[size_t(j) * stride + c]; };
        auto beats = [&](int p, int q) { for (int c = 0; c <= m; c++) if (!(skip >> c & 1) && worth(p, c) < worth(q, c) - 1e-12) return false; return true; };
        std::vector<bool> gone(n, false);
        for (int b = 0; b < n; b++) for (int a = 0; a < n && !gone[b]; a++) {
            if (a == b || gone[a]) continue;
            bool all = pair[size_t(a) * n + a] >= 0 && beats(pair[size_t(a) * n + a], pair[size_t(a) * n + b]) && beats(pair[size_t(a) * n + a], pair[size_t(b) * n + b]);
            for (int x = 0; x < n && all; x++) if (x != a && x != b && !gone[x] && pair[size_t(b) * n + x] >= 0) all = pair[size_t(a) * n + x] >= 0 && beats(pair[size_t(a) * n + x], pair[size_t(b) * n + x]);
            if (all) gone[b] = true;
        }
        for (int a = 0; a < n; a++) for (int b = a; b < n; b++) if (!gone[a] && !gone[b] && pair[size_t(a) * n + b] >= 0) out.push_back(pair[size_t(a) * n + b]);
        std::sort(out.begin(), out.end()); out.erase(std::unique(out.begin(), out.end()), out.end());
        return out;
    }
    void make_halves(Halves& h, const std::vector<int>& list, bool empty) const {
        std::map<std::array<int, 3>, int> id;
        auto kind = [&](int gem, int tier, bool alone) { return id.emplace(std::array{gem, tier, int(alone)}, int(id.size())).first->second; };
        std::vector<std::array<int, 3>> pairs;
        for (int j : list) {
            const Socketed& d = jewels[j].def;
            if (d.fused < 0) { int a = kind(d.gem, d.tier, true); pairs.push_back({a, a, j}); }
            else pairs.push_back({kind(d.gem, d.tier, false), kind(d.fused, d.fused_tier, false), j});
        }
        if (empty) { int a = kind(-1, 0, true); pairs.push_back({a, a, -2}); }
        h.n = int(id.size());
        h.jewel.assign(size_t(h.n) * h.n, -1);
        for (auto [a, b, j] : pairs) h.jewel[size_t(a) * h.n + b] = h.jewel[size_t(b) * h.n + a] = j;
        h.H.assign(size_t(h.n) * stride, 0);
        for (int c = 0; c <= m; c++) {
            auto at = [&](int a) -> double& { return h.H[size_t(a) * stride + c]; };
            auto worth = [&](int j) { return j < 0 ? 0.0 : JU[size_t(j) * stride + c]; };
            for (int a = 0; a < h.n; a++) at(a) = -INF;
            for (auto [a, b, j] : pairs) if (a == b) at(a) = worth(j) / 2;
            for (auto [a, b, j] : pairs) if (a != b) {      // kinds without a jewel of their own
                if (at(a) == -INF && at(b) == -INF) at(a) = at(b) = worth(j) / 2;
                else if (at(a) == -INF) at(a) = worth(j) - at(b);
                else if (at(b) == -INF) at(b) = worth(j) - at(a);
            }
            for (auto [a, b, j] : pairs) if (double over = worth(j) - at(a) - at(b); over > 0) { if (a == b) at(a) += over / 2; else at(a) += over / 2, at(b) += over / 2; }
        }
    }

    void lose_halves(Halves& h) const {
        h.loss.assign(size_t(h.n) * h.n * stride, 0);
        for (int a = 0; a < h.n; a++) for (int b = 0; b < h.n; b++) for (int c = 0; c <= m; c++) {
            int j = h.jewel[size_t(a) * h.n + b];
            h.loss[(size_t(a) * h.n + b) * stride + c] = h.H[size_t(a) * stride + c] + h.H[size_t(b) * stride + c] - (j < 0 ? 0 : JU[size_t(j) * stride + c]);
        }
    }

    /// Goes through every way to fill the sockets. any: just says if there could be one, noise aside, that reaches floor_.
    /// free_: leaves the maximums out of it. base: what the pieces add up to.
    bool count_halves(Node& nd, const double* base, Worker& wk, int lane, bool any, double floor_, bool free_ = false) {
        bool seen = false;
        auto count = [&](double from) {
            if (count_once(nd, base, wk, lane, any, from, free_, most_steps[0], seen) || seen) return true;
            spread_lanes(nd, base, wk, lane);
            if (count_once(nd, base, wk, lane, any, from, free_, most_steps[1], seen) || seen) return true;
            stats.unsure.fetch_add(1, std::memory_order_relaxed);
            return false;
        };
        if (any) return !count(floor_) || seen;             // not sure counts as a yes
        // Look for the best close to the ceiling first: with something good in hand the rest goes quickly
        for (double top = ceiling_at(base, wk.lanes->ext[lane]), gap = 0.02;; gap *= 4) {
            const double from = top - gap; const bool last = from <= bar_now();
            if (!count(from)) break;
            if (last || bar_now() > from) return true;
        }
        std::fill(wk.count.begin(), wk.count.end(), 0);
        branch_jewels(nd, wk, jcore, wk.count);
        return true;
    }
    double ceiling_at(const double* base, const double* ext) const { double v = dot(base, ext, stride) + noise_at(ext); for (int c = 0; c < m; c++) v -= ext[1 + c] * rhs[c]; return v; }
    /// The lanes don't rule enough out for these pieces: fills half of them with prices for almost the same problem.
    void spread_lanes(Node& nd, const double* base, Worker& wk, int lane) {
        alignas(64) double keep[MAXD]; std::copy(nd.base, nd.base + MAXD, keep);
        bool filled[6]; std::copy(nd.filled, nd.filled + 6, filled); std::fill(nd.filled, nd.filled + 6, true);       // base has their sockets already
        std::mt19937 rng(7); Lanes& L = *wk.lanes;
        const double good = ceiling_at(base, L.ext[lane]) + 0.5;  // half a jewel worse is still of use
        for (int k = 0; k < P; k++) {
            for (int c = 0; c < MAXD; c++) nd.base[c] = base[c] + (c && c <= m ? 1.0 * (double(rng()) / 4294967296.0 - 0.5) : 0);
            Bound bd; node_bound(nd, wk, bd, jcore, -INF, true);
            if (!(ceiling_at(base, bd.ext) < good)) continue;
            int to = L.oldest(); if (to == lane) { L.stamp[to] = ++L.now; to = L.oldest(); }
            L.stamp[to] = ++L.now; set_lane(wk, to, bd.ext);
        }
        std::copy(keep, keep + MAXD, nd.base); std::copy(filled, filled + 6, nd.filled);
    }
    /// False if it gave up. seen: there is one.
    bool count_once(Node& nd, const double* base, Worker& wk, int lane, bool any, double floor_, bool free_, long limit, bool& seen, const double* list_for = nullptr) {
        const Halves& h = free_ ? loose : core; const int n = h.n;
        const Lanes& L = *wk.lanes; const unsigned skip = free_ ? maxima : 0;
        alignas(64) double ext[P][MAXD], fixed[P];
        for (int p = 0; p < P; p++) {
            std::copy(L.ext[p], L.ext[p] + MAXD, ext[p]); fixed[p] = noise_at(ext[p]);
            for (int c = 1; c <= m; c++) { if (skip >> c & 1) ext[p][c] = 0; fixed[p] -= ext[p][c] * rhs[c - 1]; }
        }
        const int sockets = int(base[m + 1] + 0.5);
        auto bar = [&] { return any ? floor_ : std::max(floor_, bar_now()); };
        std::vector<int>& count = wk.count; count.assign(size_t(regular), 0);
        alignas(64) double acc[P]; long steps = 0;
        for (int p = 0; p < P; p++) acc[p] = dot(base, ext[p], stride) + fixed[p] - sockets * ext[p][m + 1];
        // The order of the kinds: all that add to one rule, then all that add to the next, and so on. Once the last kind
        // of a rule has been dealt with it is clear whether the rule is met, and what is left over there is lost.
        int users[MAXD] = {}, by_row[MAXD], last[MAXD]; double rank[256];
        for (int a = 0; a < n; a++) for (int c = 0; c <= m; c++) users[c] += h.H[size_t(a) * stride + c] != 0;
        for (int c = 0; c <= m; c++) by_row[c] = c;
        std::sort(by_row, by_row + m + 1, [&](int a, int b) { return users[a] != users[b] ? users[a] < users[b] : a < b; });
        for (int a = 0; a < n; a++) { int r = 0; while (r <= m && h.H[size_t(a) * stride + by_row[r]] == 0) r++; rank[a] = r; }
        wk.kinds.clear();
        for (int a = 0; a < n; a++) wk.kinds.emplace_back(1e6 * rank[a] - dot(&h.H[size_t(a) * stride], ext[lane], stride), a);
        std::sort(wk.kinds.begin(), wk.kinds.end());
        std::fill(last, last + MAXD, -1);
        for (int k = 0; k < n; k++) for (int c = 0; c <= m; c++) if (h.H[size_t(wk.kinds[k].second) * stride + c] != 0) last[c] = k;
        wk.JV.resize(size_t(n + 1) * P); wk.Jtop.resize(size_t(n + 1) * P);
        std::fill(wk.Jtop.begin() + n * P, wk.Jtop.begin() + (n + 1) * P, -1e9);
        for (int k = n - 1; k >= 0; k--) for (int p = 0; p < P; p++) {
            wk.JV[size_t(k) * P + p] = dot(&h.H[size_t(wk.kinds[k].second) * stride], ext[p], stride);
            wk.Jtop[size_t(k) * P + p] = std::max(wk.Jtop[size_t(k + 1) * P + p], wk.JV[size_t(k) * P + p]);
        }
        Table& Rtop = wk.Rtop; Rtop.assign(size_t(n + 1) * stride, 0);                   // the most of each row that a half from k on has
        for (int c = 0; c <= m; c++) for (int k = n - 1; k >= 0; k--) {
            const double x = h.H[size_t(wk.kinds[k].second) * stride + c];
            Rtop[size_t(k) * stride + c] = k == n - 1 ? x : std::max(x, Rtop[size_t(k + 1) * stride + c]);
        }
        std::vector<int>& have = wk.have; have.assign(n + 1, 0);
        // Noise can help a maximum, or a goal that goes down with some stat
        alignas(64) double help[MAXD] = {};
        for (int q = 0; q < lesses; q++) for (int c = 0; c <= m; c++) help[c] += base[m + 2 + q] * std::max(0.0, -(c ? A[c - 1] : G)[less_stat[q]]);
        for (int c = 0; c <= m; c++) help[c] += base[c] - (c ? rhs[c - 1] : 0) + 1e-9;
        // left: how far each row is from failing, with the halves still to be paired up counted in full
        auto pair_up = [&](auto&& self, int at, int with, const double* left) -> bool {
            while (at < n && !have[at]) with = ++at;
            if (at == n) {
                if (any) { seen = true; return false; }
                for (int j : wk.used) if (j >= 0) count[j]++;
                accept(nd, wk, count);
                for (int j : wk.used) if (j >= 0) count[j]--;
                return true;
            }
            const int ka = wk.kinds[at].second;
            for (int b = with; b < n; b++) {
                if (!have[b] || (b == at && have[b] < 2)) continue;
                const size_t e = size_t(ka) * n + wk.kinds[b].second;
                if (h.jewel[e] == -1) continue;
                if (++steps > limit || ((steps & 0x1fff) == 0 && out_of_time())) return false;
                alignas(64) double now[MAXD]; bool ok = true;
                for (int c = 0; c < stride; c += 8) {
                    const V8 x = load(left + c) - load(&h.loss[e * stride + c]);
                    store(now + c, x);
                    ok &= !below(x, V8{});
                }
                if (!ok) continue;
                have[at]--; have[b]--; wk.used.push_back(h.jewel[e]);
                bool fine = self(self, at, b, now);
                have[at]++; have[b]++; wk.used.pop_back();
                if (!fine) return false;
            }
            return true;
        };
        auto pairs_of = [&] {
            alignas(64) double left[MAXD]; std::copy(help, help + MAXD, left);
            left[0] -= bar();
            for (int k = 0; k < n; k++) if (have[k]) for (int c = 0; c <= m; c++) left[c] += have[k] * h.H[size_t(wk.kinds[k].second) * stride + c];
            for (int c = 0; c <= m; c++) { if (skip >> c & 1) left[c] = 1e9; if (left[c] < 0) return true; }
            wk.used.clear();
            if (!list_for) return pair_up(pair_up, 0, 0, left);
            const bool fine = pair_up(pair_up, 0, 0, left);
            if (!seen) return fine;
            seen = false;                                   // on to the next
            auto& l = wk.list;
            if (l.n == most_listed) return false;
            l.slack.resize(size_t(l.n + 1) * stride, 0); l.count.resize(size_t(l.n + 1) * 64, 0);
            double* to = &l.slack[size_t(l.n) * stride]; uint8_t* many = &l.count[size_t(l.n) * 64]; l.n++;
            std::fill(to, to + stride, 0.0); std::fill(many, many + 64, uint8_t(0));
            for (int c = 0; c <= m; c++) to[c] = list_for[c] - (c ? rhs[c - 1] : 0) + 1e-9;                  // without `help`: the slots are exact
            for (int k = 0; k < n; k++) if (have[k]) {
                many[wk.kinds[k].second] = uint8_t(have[k]);
                for (int c = 0; c <= m; c++) to[c] += have[k] * h.H[size_t(wk.kinds[k].second) * stride + c];
            }
            return true;
        };
        // What a finished rule has to spare is no use to the others, so it comes off the ceilings. False if it isn't met
        auto close = [&](int k, const double* now, double* a) {
            for (int c = 1; c <= m; c++) {
                if (last[c] != k || skip >> c & 1) continue;
                if (now[c] < 0) return false;
                if (lesses || now[c] < 1e-8) continue;
                for (int p = 0; p < P; p++) a[p] -= ext[p][c] * (now[c] - 2e-9);
            }
            return true;
        };
        auto can_reach = [&](const double* now, int left, const double* top) {
            unsigned bad = 0; for (int c = 0; c < stride; c += 8) bad |= below(madd(all(left), load(top + c), load(now + c)), V8{});
            return !bad;
        };
        auto go = [&](auto&& self, int from, int left, const double* a_, const double* now) -> bool {
            if (!left) return pairs_of();
            alignas(64) double a[P], b[P], then[MAXD]; std::copy(a_, a_ + P, a);
            for (int k = from; k < n; k++) {                // the next kind to use
                if (k > from && !close(k - 1, now, a)) return true;
                const double *v = &wk.JV[size_t(k) * P], *top = &wk.Jtop[size_t(k) * P], *after = &wk.Jtop[size_t(k + 1) * P], *half = &h.H[size_t(wk.kinds[k].second) * stride];
                if (++steps > limit || ((steps & 0x1fff) == 0 && out_of_time())) return false;
                for (int p = 0; p < P; p += 8) if (below(madd(all(left), load(top + p), load(a + p)), all(bar()))) return true;
                if (!can_reach(now, left, &Rtop[size_t(k) * stride])) return true;
                bool was = false;
                for (int c = left; c > 0; c--) {
                    if (c < left && k + 1 == n) break;
                    for (int p = 0; p < P; p += 8) store(b + p, madd(all(c), load(v + p), load(a + p)));
                    for (int r = 0; r < stride; r += 8) store(then + r, madd(all(c), load(half + r), load(now + r)));
                    bool ok = can_reach(then, left - c, &Rtop[size_t(k + 1) * stride]);
                    ok = ok && close(k, then, b);
                    const V8 low = all(bar());
                    for (int p = 0; p < P && ok; p += 8) ok = !below(madd(all(left - c), load(after + p), load(b + p)), low);
                    if (!ok) { if (was) break; continue; }                               // the counts that pass are all next to each other
                    was = true; have[k] = c;
                    bool fine = self(self, k + 1, left - c, b, then);
                    have[k] = 0;
                    if (!fine) return false;
                }
            }
            return true;
        };
        alignas(64) double now[MAXD] = {}; std::copy(help, help + m + 1, now);
        now[0] = 1e9;                                       // the lanes look after the goal
        for (int c = 1; c <= m; c++) if (skip >> c & 1) now[c] = 1e9;
        if (!close(-1, now, acc)) { stats.steps.fetch_add(1, std::memory_order_relaxed); return true; }
        bool done = go(go, 0, 2 * sockets, acc, now);
        stats.steps.fetch_add(steps, std::memory_order_relaxed); wk.patience -= steps;
        return done;
    }
    /// True if the ceiling was too low before anything was tried.
    bool branch_jewels(Node& nd, Worker& wk, const std::vector<int>& list, std::vector<int>& count) {
        if (stop.load(std::memory_order_relaxed)) return false;
        if ((++wk.ticks & 63) == 0 && out_of_time()) return false;
        stats.steps.fetch_add(1, std::memory_order_relaxed);
        Bound bd;
        if (!node_bound(nd, wk, bd, list, bar_now())) return true;
        std::vector<int> act;
        double room = room_of(bd);
        for (int j : list) if (bd.ext[m + 1] - dot(&JU[size_t(j) * stride], bd.ext, stride) <= room) act.push_back(j);

        int split = -1; double at = 0, off = 1e-6;
        bool whole = true;
        for (auto [j, x] : bd.jewels) {
            double f = std::fabs(x - std::round(x));
            if (f > off) { off = f; split = j; at = x; whole = false; }
        }
        if (whole) {
            for (auto [j, x] : bd.jewels) count[j] += int(std::lround(x));
            accept(nd, wk, count);
            for (auto [j, x] : bd.jewels) count[j] -= int(std::lround(x));
            if (hopeless(bd.L, bar_now())) return false;
            for (auto [j, x] : bd.jewels) if (std::find(act.begin(), act.end(), j) != act.end()) { split = j; at = std::round(x); break; }
            if (split < 0 && !act.empty()) { split = act[0]; at = 0; }
            if (split < 0) return false;
        }
        std::vector<int> rest;
        for (int j : act) if (j != split) rest.push_back(j);
        int most = int(nd.base[m + 1] + 0.5);
        const double* u = &JU[size_t(split) * stride];
        double keep[MAXD]; std::copy(nd.base, nd.base + MAXD, keep);
        auto with = [&](int k) {                            // exactly k of this jewel
            for (int c = 0; c < D; c++) nd.base[c] = keep[c] + k * u[c];
            nd.base[m + 1] = most - k; count[split] += k;
            bool cut = branch_jewels(nd, wk, rest, count);
            count[split] -= k; std::copy(keep, keep + MAXD, nd.base);
            return cut;
        };
        // The ceiling falls off to both sides of what the linear program wants, so stop at the first cut
        int lo = int(std::floor(at + 1e-9)), hi = lo + 1;
        bool up = true, down = true;
        while (up || down) {
            if (down && (lo < 0 || with(lo--))) down = false;
            if (up && (hi > most || with(hi++))) up = false;
        }
        return false;
    }

    // --------------------------------------------------------------- slot by slot, with the site's own numbers
    /// Every way to fill one piece that isn't too costly at these prices and that no other way beats in every rule.
    /// Every way to fill a piece that wastes at most `room`, best first. False if it had to give up.
    bool ways_of(const Cand& c, Worker& wk, const double* ext, double room, std::vector<Way>& out) {
        out.clear(); bool enough = false;
        const long most = std::min(most_ways, std::max(0L, wk.patience / 10));
        std::vector<std::pair<double, int>>& list = wk.kinds; list.clear();
        const int gives = variants[size_t(c.variant)].gives; const bool exact = variants[size_t(c.variant)].zero >= 0; bool other = false;
        auto fetch = [&](const std::vector<int>& from) {
            list.clear();
            for (int j : from) if (!c.picky || c.bars == 6 || !(jewels[j].mask >> c.bars & 1)) list.emplace_back(dot(&JU[size_t(j) * stride], ext, stride), j);
            std::sort(list.begin(), list.end(), std::greater<>());
        };
        fetch(exact ? jodd : c.picky ? jall : jpool);
        const double each = ext[m + 1];
        alignas(64) double part[4][16] = {}, one[16];
        for (int q = 0; q < 4; q++) std::copy(c.part[q], c.part[q] + NS, part[q]);
        int js[6];
        auto show = [&](int n) {                            // every order of these jewels
            if (long(out.size()) >= most) { if (most == most_ways) gave_up = true; enough = true; }
            if ((++wk.ticks & 255) == 0 && out_of_time()) enough = true;
            if (enough) return;
            std::array<int, 6> order{}; std::copy(js, js + n, order.begin()); sort_few(order.data(), order.data() + n, std::less<>());
            size_t first = out.size();
            do {
                if (c.odd && gives_with(c, order.data(), n) != gives) { other = true; continue; }
                V8 lo = load(part[0]), hi = load(part[0] + 8);                           // in the site's order: base, jewels, enchant, modifier, faction
                for (int k = 0; k < n; k++) { const double* v = &JX[size_t(order[k]) * 16]; lo += load(v); hi += load(v + 8); }
                for (int q = 1; q < 4; q++) { lo += load(part[q]); hi += load(part[q] + 8); }
                store(one, floored(lo * all(10))); store(one + 8, floored(hi * all(10)));
                for (int s = WAR; s < NS; s++) { one[s] = c.x[s]; for (int k = 0; k < n; k++) one[s] += jewels[order[k]].x[s]; }        // no noise in these
                Way w; w.n = n; w.order = order;
                vector_of(one, 0, 0, w.row);
                w.worth = dot(w.row, ext, stride);
                bool old = false;
                for (size_t k = first; k < out.size() && !old; k++) { old = true; for (int r = 0; r <= m; r++) old &= out[k].row[r] >= w.row[r]; }
                if (!old) out.push_back(w);
            } while (std::next_permutation(order.begin(), order.begin() + n));
        };
        if (c.picky) {                                      // the jewels have to bring what it needs. wk.F has these prices
            const double top = wk.F->value(c.bars, c.sockets, c.need);
            auto go = [&](auto&& self, int n, size_t from, int need_, double v) -> void {
                if (!need_ && top - v <= room) show(n);
                const int left = c.sockets - n;
                if (!left) return;
                for (size_t k = from; k < list.size() && !enough; k++) {
                    auto [gain, j] = list[k]; const int rest = need_ & ~jewels[j].mask;
                    if (!need_ && (gain > 0 ? gain * left : gain) < top - room - v) return;                  // the rest are no better
                    if (top - (v + gain + wk.F->value(c.bars, left - 1, rest)) > room) continue;
                    js[n] = j; self(self, n + 1, k, rest, v + gain);
                }
            };
            if (exact) each_exact(c, list, [&](const int* some, int n, double v) { if (top - v <= room) { std::copy(some, some + n, js); show(n); } return !enough; });
            else go(go, 0, 0, c.need, 0);
            // Where these jewels make it give something else, weaker ones may be the best that don't
            if (other && !exact) { out.clear(); fetch(jodd); go(go, 0, 0, c.need, 0); }
        } else {
            auto go = [&](auto&& self, int n, size_t from, double cost) -> void {
                if (cost + (c.sockets - n) * each <= room) show(n);
                if (n == c.sockets) return;
                for (size_t k = from; k < list.size() && !enough; k++) {
                    double more = cost + each - list[k].first;
                    if (more + (c.sockets - n - 1) * std::clamp(each - list[k].first, 0.0, each) > room) return;
                    js[n] = list[k].second; self(self, n + 1, k, more);
                }
            };
            go(go, 0, 0, 0);
        }
        if (enough) return false;
        std::sort(out.begin(), out.end(), [](const Way& a, const Way& b) { return a.worth > b.worth; });
        size_t kept = 0; Table& rows_ = wk.kept_rows; rows_.clear();                     // those that stay, eight to a group, row by row
        for (size_t k = 0; k < out.size(); k++) {
            if ((k & 255) == 0 && out_of_time()) return false;
            bool beaten = false; const double* x = out[k].row;
            for (size_t g = 0; g * 8 < kept && !beaten; g++) {
                const double* at = &rows_[g * 8 * (m + 1)]; unsigned worse = 0;
                for (int r = 0; r <= m && worse != 255; r++) worse |= below(load(at + 8 * r), all(x[r]));
                beaten = worse != 255;
            }
            if (beaten) continue;
            if (kept % 8 == 0) rows_.resize(rows_.size() + 8 * (m + 1), -INF);
            for (int r = 0; r <= m; r++) rows_[(kept / 8 * (m + 1) + r) * 8 + kept % 8] = x[r];
            if (kept != k) out[kept] = out[k];
            kept++;
        }
        out.resize(kept);
        return true;
    }

    /// All the pieces are fixed: goes through every way to fill them, with rounding and noise exactly as on the site.
    /// The jewels of a set of pieces, slot by slot with the site's own numbers. Ways that waste little come first:
    /// if one of them works, the bar goes up and most of the others are never looked at.
    /// bar: what the ceiling bd was rounded for. How much a way may waste has to be measured from there, even if the bar has gone up
    /// since: the higher bar has another rounding, and with that a build can have more to spare than bd says.
    void fill_slots(Node& nd, Worker& wk, const Bound& bd, int lane, bool listed, double bar) {
        if (picky_sockets(nd)) {
            tall_all.values(m, bd.ext, wk.jv.data());
            wk.F->reset(jall, wk.jv.data());
        }
        for (double room = 0.4;; room *= 2.5) {
            const double all_of_it = bd.L - bar + 1e-7;
            if (listed) fill_from_list(nd, wk, bd, std::min(room, all_of_it)); else fill_slots(nd, wk, bd, lane, std::min(room, all_of_it));
            if (room >= all_of_it || stop.load(std::memory_order_relaxed) || wk.patience < 0) return;
        }
    }
    /// The same for a set of pieces whose jewels are all in wk.list: only their order over the slots is left.
    /// Each way to fill a slot uses up some of the halves, and loses something to rounding down.
    void fill_from_list(Node& nd, Worker& wk, const Bound& bd, const double room) {
        const int n = nd.fixed; const Halves& h = core;
        alignas(64) double least[6][MAXD], least_all[MAXD] = {};
        for (int i = 0; i < n; i++) {
            const Cand& c = cands[nd.piece[i]]; const double* u = &U[size_t(nd.piece[i]) * stride];
            auto& ways = wk.ways[i];
            const bool fine = ways_of(c, wk, bd.ext, room, ways);
            wk.patience -= 10 * long(ways.size());
            if (!fine || ways.empty() || wk.patience < 0) return;
            auto& loss = wk.way_loss[i]; auto& count = wk.way_count[i];
            loss.assign(ways.size() * stride, 0); count.assign(ways.size() * 64, 0);
            std::fill(least[i], least[i] + MAXD, INF); std::fill(least[i] + m + 1, least[i] + MAXD, 0.0);
            for (size_t k = 0; k < ways.size(); k++) {
                double* l = &loss[k * stride]; uint8_t* many = &count[k * 64];
                for (int r = 0; r <= m; r++) l[r] = u[r] - ways[k].row[r];
                for (int q = 0; q < ways[k].n; q++) for (int half : stand_in[ways[k].order[q]]) { many[half]++; for (int r = 0; r <= m; r++) l[r] += h.H[size_t(half) * stride + r]; }
                if (empty_half >= 0) many[empty_half] = uint8_t(many[empty_half] + 2 * (c.sockets - ways[k].n));
                for (int r = 0; r <= m; r++) least[i][r] = std::min(least[i][r], l[r]);
            }
            for (int r = 0; r <= m; r++) least_all[r] += least[i][r];
        }
        auto& list = wk.list; std::vector<int> best(size_t(list.n)); std::iota(best.begin(), best.end(), 0);
        std::sort(best.begin(), best.end(), [&](int a, int b) { const double x = list.slack[size_t(a) * stride], y = list.slack[size_t(b) * stride]; return x != y ? x > y : a < b; });
        const Way* chosen[6];
        for (int s : best) {
            alignas(64) double have[MAXD] = {}, low[MAXD]; std::fill(low, low + MAXD, -1e-9);
            for (int r = 0; r <= m; r++) have[r] = list.slack[size_t(s) * stride + r] - least_all[r];           // left to lose beyond the least
            if (have[0] < bar_now()) { if (list.slack[size_t(s) * stride] < bar_now()) return; continue; }
            const uint8_t* all_of = &list.count[size_t(s) * 64];
            int order[6]; bool open = true;
            for (int i = 0; i < n && open; i++) {
                auto& fits = wk.way_fits[i]; fits.clear(); order[i] = i;
                alignas(64) double most[MAXD]; for (int r = 0; r < stride; r++) most[r] = have[r] + least[i][r] - low[r];
                most[0] -= bar_now();
                for (size_t k = 0; k < wk.ways[i].size(); k++) {
                    if (!within(&wk.way_count[i][k * 64], all_of)) continue;
                    bool fine = true; for (int r = 0; r < stride && fine; r += 8) fine = !below(load(most + r), load(&wk.way_loss[i][k * stride + r]));
                    if (fine) fits.push_back(int(k));
                }
                open = !fits.empty(); wk.patience -= long(wk.ways[i].size() / 8);
            }
            if (stop.load(std::memory_order_relaxed) || out_of_time() || wk.patience < 0) return;
            if (!open) continue;
            sort_few(order, order + n, [&](int a, int b) { const size_t x = wk.way_fits[a].size(), y = wk.way_fits[b].size(); return x != y ? x < y : a < b; });
            auto go = [&](auto&& self, int at, const uint8_t* left, const double* lose) -> void {
                if (at == n) { finish(nd, chosen); return; }
                const int i = order[at];
                alignas(64) uint8_t rest[64]; alignas(64) double then[MAXD] = {};
                for (int k : wk.way_fits[i]) {
                    if (stop.load(std::memory_order_relaxed) || ((++wk.ticks & 1023) == 0 && out_of_time()) || --wk.patience < 0) return;
                    const uint8_t* use = &wk.way_count[i][size_t(k) * 64];
                    if (!within(use, left)) continue;
                    bool fine = true; low[0] = bar_now();
                    for (int r = 0; r < stride; r += 8) {
                        const V8 x = load(lose + r) + load(least[i] + r) - load(&wk.way_loss[i][size_t(k) * stride + r]);
                        store(then + r, x); fine &= !below(x, load(low + r));
                    }
                    if (!fine) continue;
                    stats.fills.fetch_add(1, std::memory_order_relaxed);
                    for (int q = 0; q < 64; q++) rest[q] = uint8_t(left[q] - use[q]);
                    chosen[i] = &wk.ways[i][size_t(k)];
                    self(self, at + 1, rest, then);
                }
            };
            go(go, 0, all_of, have);
        }
    }
    void fill_slots(Node& nd, Worker& wk, const Bound& bd, int lane, const double room) {
        const int n = nd.fixed; int order[6]; size_t most[6];
        for (int i = 0; i < n; i++) {
            const bool fine = ways_of(cands[nd.piece[i]], wk, bd.ext, room, wk.ways[i]);
            wk.patience -= 10 * long(wk.ways[i].size());
            if (!fine || wk.ways[i].empty() || wk.patience < 0) return;
            order[i] = i; most[i] = wk.ways[i].size();
        }
        sort_few(order, order + n, [&](int a, int b) { return most[a] != most[b] ? most[a] < most[b] : a < b; });
        alignas(64) double rest[7][MAXD] = {};              // the best each row can still get
        for (int i = n - 1; i >= 0; i--) {
            const auto& w = wk.ways[order[i]];
            for (int c = 0; c <= m; c++) { double top = -INF; for (auto& x : w) top = std::max(top, x.row[c]); rest[i][c] = rest[i + 1][c] + top; }
        }
        alignas(64) double low[MAXD]; std::fill(low, low + MAXD, -INF);     // what each row has to reach
        for (int c = 0; c < m; c++) low[1 + c] = rhs[c] - 1e-9;
        const Way* chosen[6];
        const Lanes& L = *wk.lanes;
        // What each way is worth in every lane, and the most that the slots from i on can add
        alignas(64) double most_left[7][P] = {}, start[P];
        std::copy(L.fixed, L.fixed + P, start);
        for (int i = n - 1; i >= 0; i--) {
            const auto& w = wk.ways[order[i]]; Table& v = wk.way_worth[i]; v.resize(w.size() * P);
            alignas(64) double top[P]; std::fill(top, top + P, -INF);
            for (size_t k = 0; k < w.size(); k++) for (int p = 0; p < P; p++) { v[k * P + p] = dot(w[k].row, L.ext[p], stride); top[p] = std::max(top[p], v[k * P + p]); }
            for (int p = 0; p < P; p++) most_left[i][p] = most_left[i + 1][p] + top[p];
        }
        alignas(64) double after[7][MAXD] = {}; int own[7] = {};                         // what the pieces still to come add up to before their jewels; sockets of the picky ones
        for (int i = n - 1; i >= 0; i--) {
            const size_t id = size_t(nd.piece[order[i]]);
            for (int k = 0; k < D; k++) after[i][k] = after[i + 1][k] + U[id * stride + k];
            if (cands[id].picky) { after[i][m + 1] += cands[id].sockets; own[i] = cands[id].sockets; }
            own[i] += own[i + 1];
        }
        // The price of a socket covers the best jewel for ordinary pieces. The picky ones can have better, so theirs may be worth more
        alignas(64) double more[P] = {};
        if (own[0]) for (int p = 0; p < P; p++) { double best = 0; tall_all.best(m, L.ext[p], best); more[p] = std::max(0.0, best - L.ext[p][m + 1]); }
        const bool odd = has_odd(nd);
        auto hopeful = [&](int i, const double* now) {     // can the slots from i on still make up for what these ones lost to rounding?
            alignas(64) double sum[MAXD]; double bar = bar_now();
            for (int k = 0; k < stride; k++) sum[k] = now[k] + after[i][k];
            if (!odd) round_needs(sum, bar);
            for (int p = 0; p < P; p++) if (dot(sum, L.ext[p], stride) + L.fixed[p] + own[i] * more[p] < bar) return false;
            auto could = [&](bool free_) { bool seen = false; return !count_once(nd, sum, wk, lane, true, bar, free_, most_steps[0], seen) || seen; };
            return (!maxima || could(true)) && could(false);
        };
        auto go = [&](auto&& self, int i, const double* have, const double* got) -> void {
            if (i == n) { finish(nd, chosen); return; }
            const auto& list = wk.ways[order[i]];
            for (size_t k = 0; k < list.size(); k++) {
                const Way& w = list[k];
                if (stop.load(std::memory_order_relaxed) || ((++wk.ticks & 7) == 0 && out_of_time()) || (wk.patience -= 20) < 0) return;
                double bar = bar_now();
                alignas(64) double sum[P]; bool open = true;
                for (int p = 0; p < P; p += 8) {
                    const V8 x = load(got + p) + load(&wk.way_worth[i][k * P + p]);
                    store(sum + p, x); open &= !below(x + load(most_left[i + 1] + p), all(bar));
                }
                if (!open) { if (sum[lane] + most_left[i + 1][lane] < bar) return; continue; }                   // best first in this lane
                stats.fills.fetch_add(1, std::memory_order_relaxed);
                alignas(64) double now[MAXD]; bool ok = true; low[0] = bar;
                for (int c = 0; c < stride; c += 8) {
                    const V8 x = load(have + c) + load(w.row + c);
                    store(now + c, x);
                    ok &= !below(x + load(rest[i + 1] + c), load(low + c));
                }
                if (!ok || (i + 1 < n && !hopeful(i + 1, now))) continue;
                chosen[order[i]] = &w;
                self(self, i + 1, now, sum);
            }
        };
        alignas(64) double none[MAXD] = {};
        go(go, 0, none, start);
    }

    /// Scores the build with the site's math and keeps it if it is the best so far.
    void finish(const Node& nd, const Way* const* chosen) {
        stats.tries.fetch_add(1, std::memory_order_relaxed);
        Slots b; int acc = 0;
        for (int i = 0; i < nd.fixed; i++) {
            const Cand& c = cands[nd.piece[i]]; const Variant& v = variants[c.variant];
            int kind = eng.items[v.item].kind;
            Worn& p = b[kind == ACC ? acc++ : kind == CHEST ? 3 : kind == LEGS ? 4 : 5];
            p.item = v.item; p.level = v.level; p.enchant = c.enchant; p.modifier = v.mod; p.faction = v.faction;
            for (int k = 0; k < chosen[i]->n; k++) p.jewels.push_back(jewels[chosen[i]->order[k]].def);
        }
        const Totals sum = eng.total(b, kit_for(eng, ask, b).points);
        const double got = double(in_units(goal, sum));
        bool fine = got >= need.load() - 1e-6 && check(eng, ask, b).empty();
        for (const Row& r : given) { Units u = goal; std::copy(r.a, r.a + NS, u.k); fine &= in_units(u, sum) >= r.b; }
        if (!fine) { stats.refused++; return; }
        std::lock_guard l(lock);
        if (got < need.load() - 1e-6) return;
        found = true; best = b; value = got; set_need(next(got));
        if (on_better) on_better(b, got);
        stats.accepted.fetch_add(1, std::memory_order_relaxed);
    }

    /// Before rounding: these pieces with this many of each jewel.
    void accept(Node& nd, Worker& wk, const std::vector<int>& count) {
        wk.accepts++;
        double x[NS] = {};
        for (int i = 0; i < nd.fixed; i++) {
            for (int s = 0; s < NS; s++) x[s] += cands[nd.piece[i]].x[s];
            for (int j : nd.fill[i]) for (int s = 0; s < NS; s++) x[s] += jewels[j].x[s];
        }
        for (size_t j = 0; j < count.size(); j++) if (count[j]) for (int s = 0; s < NS; s++) x[s] += count[j] * jewels[j].x[s];
        alignas(64) double u[MAXD]; vector_of(x, 0, 0, u); apply_caps(x, u);
        for (int c = 0; c < m; c++) if (u[1 + c] < rhs[c] - 1e-9) return;
        const double got = u[0] * gs + extra;
        std::lock_guard l(lock);
        if (!found || got > value) { found = true; value = got; }
        set_need(std::max(need.load(), next(value)));
    }

    // --------------------------------------------------------------- the hunt
    // When the rules are so tight that builds which meet them are one in billions, going through everything from
    // the ceiling down takes long to reach the first one. So next to the proof this looks for good builds with
    // simulated annealing: swap a piece, keep the change if it is better or not much worse, and get pickier over
    // time. Only the pieces are guessed. The lanes and round_needs say how much a set has to spare at best, and
    // a set that has any goes to leaf(), which settles the jewels exactly. It proves nothing, it only finds builds.
    void anneal(Worker& wk, u64 seed, Clock::time_point until) {
        u64 state = seed * 0x9E3779B97F4A7C15ull ^ 0x2545F4914F6CDD1Dull;
        auto random = [&] { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; };
        auto unit = [&] { return double(random() >> 11) * 0x1p-53; };
        Lanes& L = *wk.lanes;
        std::vector<int> list[BLOCKS]; int block[6], n = 0;
        for (size_t i = 0; i < cands.size(); i++) list[cands[i].block].push_back(int(i));
        for (int b = 0; b < BLOCKS; b++) {
            std::sort(list[b].begin(), list[b].end(), [&](int a, int c) { const float x = *lane_row(L, size_t(a)), y = *lane_row(L, size_t(c)); return x != y ? x > y : a < c; });
            if (!list[b].empty()) for (int k = 0; k < slots_in[b]; k++) block[n++] = b;
        }
        auto pick = [&](int k) {                            // the first few are as likely as the many after them
            const auto& l = list[block[k]];
            if (!must[block[k]] && random() % 64 == 0) return -1;
            return l[std::min(l.size() - 1, size_t(std::exp(unit() * std::log(double(l.size()) + 1)) - 1))];
        };
        auto build = [&](const int* id, Picked& nd) {         // false if these can't be worn together
            for (int k = 0; k < n; k++) {
                if (id[k] < 0) continue;
                const Brief& c = brief[id[k]];
                if (c.block >= B_REST) for (int q = 0; q < k; q++) if (id[q] >= 0 && brief[id[q]].block >= B_REST && brief[id[q]].group == c.group) return false;
                if (!compatible(nd, c)) return false;
                fix(nd, id[k]);
            }
            return true;
        };
        auto spare = [&](const int* id, const Picked& nd) {   // how much the set has over at best, in jewels
            alignas(64) double a[P]; for (int p = 0; p < P; p++) a[p] = L.fixed[p];
            for (int k = 0; k < n; k++) if (id[k] >= 0) add_row(a, lane_row(L, size_t(id[k])));
            const double bar = bar_now();
            for (int c = 0; c <= m; c++) if (const double lost = waste_of(c, nd.base[c], bar); lost > 0)
                for (int p = 0; p < P; p += 8) store(a + p, load(a + p) - all(lost) * load(&L.row[c][p]));
            return *std::min_element(a, a + P) - bar;
        };
        std::unordered_map<Sum, char, Mix> seen;
        constexpr int MOVES = 300000, EVERY = 256; constexpr double HOT = 0.3, COLD = 0.03;
        while (n && !stop.load(std::memory_order_relaxed)) {
            int id[6]; Picked first;
            for (int tries = 0;; tries++) { for (int k = 0; k < n; k++) id[k] = pick(k); first = Picked(); if (build(id, first)) break; if (tries > 10000) return; }
            double now = spare(id, first), heat = HOT;
            for (int move = 0; move < MOVES; move++) {
                if (move % EVERY == 0) { stats.moves.fetch_add(EVERY, std::memory_order_relaxed); heat *= std::pow(COLD / HOT, double(EVERY) / MOVES); if (Clock::now() > until || out_of_time()) return; }
                const int k = int(random() % unsigned(n)), old = id[k];
                id[k] = pick(k);
                if (id[k] == old) continue;
                Picked next;
                if (!build(id, next)) { id[k] = old; continue; }
                const double then = spare(id, next);
                if (then < now && unit() >= std::exp((then - now) / heat)) { id[k] = old; continue; }
                now = then;
                if (now <= 0) continue;
                Sum key = 0; for (int q = 0; q < n; q++) if (id[q] >= 0) key += sums[id[q]] + picky_sums[id[q]];
                if (!seen.try_emplace(key).second) continue;
                Node nd; static_cast<Picked&>(nd) = next;
                leaf(nd, wk);
                now = std::min(spare(id, next), 0.0) - 0.05;                            // been there: move on
            }
        }
    }
    // --------------------------------------------------------------- running it
    Worker fresh() const {
        Worker wk; wk.F = std::make_unique<Fills>(*this); wk.jv.assign(jewels.size(), 0);
        wk.lanes = std::make_unique<Lanes>(); wk.lanes->V.assign(cands.size() * P, 0); wk.lanes->at.assign(cands.size(), 0);
        for (int p = 0; p < P; p++) set_lane(wk, p, root.ext);
        return wk;
    }
    void run(double target) {
        {   // the hunt can have found something better in the meantime, which must not get lost if the time runs out
            std::lock_guard l(lock); set_need(found ? std::max(target, next(value)) : target);
        }
        shortlist(target);
        Node top;
        for (int b = 0; b < BLOCKS; b++) top.left[b] = slots_in[b];
        for (size_t i = 0; i < cands.size(); i++) top.act[cands[i].block].push_back(int(i));
        if (threads <= 1) { Worker wk = fresh(); process(top, wk); return; }
        queue.clear(); queue.push_back(std::move(top)); busy = 0; waiting = 0;
        auto work = [&](int index) {
            Worker wk = fresh(); wk.index = index;
            std::unique_lock g(lock);
            while (busy || !queue.empty()) {
                const bool on = index < threads - helpers;
                if (!on || queue.empty()) { waiting += on; wake.wait(g); waiting -= on; continue; }
                Node nd = std::move(queue.back()); queue.pop_back(); busy++;
                g.unlock();
                process(nd, wk);
                g.lock();
                if (--busy == 0 || !queue.empty()) wake.notify_all();
            }
            wake.notify_all();
        };
        std::vector<std::thread> pool;
        for (int t = 1; t < threads; t++) pool.emplace_back(work, t);
        work(0);
        for (auto& t : pool) t.join();
    }
};

/// Runs hunts next to a search, once that has been going for a while.
struct Search::Hunt {
    static inline double wait = 0.25;                   // seconds. Most searches are done by then
    Search& main; std::unique_ptr<Search> side; const Clock::time_point began = Clock::now(); Clock::time_point last = began;
    std::atomic<Clock::time_point> better = began;      // when it last found something
    std::thread boss; std::mutex lock; std::condition_variable over; bool done = false;
    double room = 3, slice = 1, listed = -INF; u64 seed = 1;

    explicit Hunt(Search& s) : main(s) {
        if (main.real || main.threads < 2) return;
        boss = std::thread([this] {
            { std::unique_lock l(lock); if (over.wait_for(l, std::chrono::duration<double>(wait), [this] { return done; })) return; }
            if (!start()) return;
            hire(main.threads / 2);
            for (const auto start = Clock::now(); !side->out_of_time();) {
                go(main.helpers);
                std::lock_guard l(main.lock);               // nothing better for a while? Then all of them can help with the proof
                const auto now = Clock::now();
                if (main.found && now - better.load() > std::chrono::seconds(3) + (better.load() - start) / 2) { main.helpers = 0; main.wake.notify_all(); return; }
            }
        });
    }
    ~Hunt() {
        { std::lock_guard l(lock); done = true; if (side) side->stop = true; }
        over.notify_all();
        if (boss.joinable()) boss.join();
        main.helpers = 0;
    }
    void hire(int n) { std::lock_guard l(main.lock); main.helpers = n; main.wake.notify_all(); }
    bool start() {
        auto s = std::make_unique<Search>(main.eng, main.ask, false, 1, main.deadline, main.goal, main.given);
        s->patience = 2000000;
        s->on_better = [this](const Slots& b, double got) { better = Clock::now(); main.offer(b, got); };
        if (!s->ceiling()) return false;
        std::lock_guard l(lock); side = std::move(s);
        return !done;
    }
    /// With a single thread the two take turns.
    void turn() {
        const std::chrono::duration<double> since = Clock::now() - last;
        if (main.real || main.threads > 1 || since.count() < wait) return;
        if (!side && !start()) return;
        slice = since.count() / 2; go(1); last = Clock::now();
    }
    /// One round of `slice` seconds, with the pieces that cost up to `room` jewels. The annealing gets by with far
    /// more pieces than it needs, but not with too few: builds that meet tight rules can be jewels away from the ceiling.
    void go(int crew) {
        const double top = side->root.L * side->gs + side->extra;
        double floor_;
        { std::lock_guard l(main.lock); floor_ = main.found ? main.next(main.value) : main.lowest; }
        const double target = std::max(floor_, std::floor(top - room * side->gs));
        side->set_need(target);
        if (target != listed) side->shortlist(listed = target);
        const auto until = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(slice));
        auto work = [&](u64 s) { Worker wk = side->fresh(); side->anneal(wk, s, until); };
        std::vector<std::thread> pool;
        for (int t = 1; t < crew; t++) pool.emplace_back(work, seed++);
        work(seed++);
        for (auto& t : pool) t.join();
        slice *= 1.3;
        std::lock_guard l(main.lock);
        if (!main.found && target > floor_ && side->cands.size() < 150000) room += 1;
    }
};

inline void Search::solve(const Slots* start, double start_value) {
    if (start) { found = true; best = *start; value = start_value; }
    if (bound == INF && !ceiling()) return;
    Hunt hunt(*this);
    double top = bound, step = real ? std::max(1e-5, std::fabs(top) * 1e-4) : std::max(1.0, std::floor(std::fabs(top) * 2e-4)), gap = real ? step : 0;
    while (!late()) {
        double floor_, target;
        { std::lock_guard l(lock); floor_ = found ? next(value) : lowest; target = std::max(top - gap, floor_); if (found && target > bound) { bound = value; return; } }
        bool all = target <= floor_;
        hunt.turn();
        run(target);
        if (late() || gave_up) return;
        std::lock_guard l(lock);
        if (found && value >= target - 1e-9) { bound = value; return; }
        if (all) { if (found) bound = value; else impossible = true; return; }
        bound = std::min(bound, real ? target : target - 1);
        gap = std::max(step, gap * (real ? 4 : 2));
    }
}

// =================================================================== answers
struct Answer {
    bool found = false, proven = false, tie_proven = false;                             // proven without a build: proven impossible
    Slots build;
    double goal = 0, bound = 0;
};

inline Answer best_build(const Engine& eng, const Ask& ask, double seconds, int threads, const std::function<void(const std::string&)>& say) {
    auto end = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    Units g = goal_units(eng, ask);
    auto text = [](const char* f, double v) { char b[200]; std::snprintf(b, sizeof b, f, v); return std::string(b); };
    Answer a;
    for (auto [stat, least] : ask.low.v)                    // a minimum above the maximum. With EP the search could take very long to notice
        if (auto* most = ask.high.find(stat); most && (stat == EP ? least >= *most : least > *most)) { a.proven = true; return a; }
    Search s(eng, ask, false, threads, end, g);
    if (!s.ceiling()) { a.proven = true; return a; }
    say(text("  nothing can beat %.2f", s.bound / g.per));
    const auto began = Clock::now();
    s.on_better = [&](const Slots&, double got) {           // only worth a line when the search takes long
        if (Clock::now() - began < std::chrono::seconds(1) || !(s.bound > got)) return;
        char b[200]; std::snprintf(b, sizeof b, "  found %.2f, checking whether anything up to %.2f beats it", got / g.per, s.bound / g.per); say(b);
    };
    s.solve();
    a.found = s.found; a.proven = s.proven(); a.build = s.best; a.goal = s.value / g.per; a.bound = s.bound / g.per;
    if (!s.found || (ask.goal.size() == 1 && ask.goal[0].first == EP)) { a.tie_proven = true; return a; }
    // Of the builds that tie, take the most EP
    Search::Row same; same.b = i64(std::llround(s.value));
    std::copy(g.k, g.k + NS, same.a);
    Units ep = ep_units(eng);
    Search t(eng, ask, false, threads, end, ep, {same});
    t.solve(&s.best, double(in_units(ep, eng.total(s.best, kit_for(eng, ask, s.best).points))));
    a.build = t.best; a.tie_proven = t.proven();
    return a;
}

/// The most the goal could be before the site's rounding, or nothing if the rules can't be met.
/// late: the time ran out. No build passes the ceiling then either, but the real one can be lower, or the rules impossible.
inline std::optional<double> ceiling(const Engine& eng, const Ask& ask, int threads, double seconds, bool* late = nullptr) {
    auto end = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    Units g = goal_units(eng, ask);
    Search s(eng, ask, true, threads, end, g);
    s.solve();
    if (late) *late = !s.impossible && !s.proven();
    if (s.impossible) return std::nullopt;
    return (s.found && s.proven() ? s.value : s.bound) / g.per;
}
