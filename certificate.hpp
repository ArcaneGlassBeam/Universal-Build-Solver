// Writes a certificate: a text from which the checker in proof/ can tell that nothing beats the answer.
//
// The search in search.hpp proves its answer, but that proof is only as good as its code. The checker is
// small, and Lean 4 has verified a proof that it is right, so it doesn't matter how a certificate was found.
//
// Nearly everything in it is one argument. Every rule gets a price, and then the sum of the best pieces and
// the best jewels is a ceiling for any build. If it is too low, the case is closed. If not, whatever falls
// short of the best by more than what is left can go, and one more piece gets decided. A case starts with
// what its parent knows, so that most pieces go without new prices. The last slot is filled in all ways at
// once, and what is then still open is a matter of jewels only. The threads share the cases.
//
// All numbers here are whole. A piece has one per rule, worked out from its stats before the site rounds
// the slot down, so it is a little more than the piece really brings. Where that is too coarse, the checker
// goes through the jewels of the piece. It works out the same numbers itself and names pieces, jewels and
// prices by their place in its lists. So the lists have to come out the same, which is why the steps here
// follow proof/BuildProof/{Asks,Rows,Jewels,Pieces,Wants,Fills,Cases,Check}.lean closely.
#pragma once
#include "search.hpp"
#include <atomic>
#include <bit>
#include <charconv>
#include <condition_variable>
#include <deque>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <utility>

struct Certificate {
    std::string text, problem;                              // without a text: why there is none
    long cases = 0, prices = 0;                             // for the report
};

class Certifier : Certificate {
public:
    Certifier(const Engine& e, const Ask& a, double limit, int threads_) : threads(threads_), eng(e), ask(a), until(Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(limit))) {}

    /// The certificate that no allowed build beats this one.
    Certificate best(const Slots& build) { return write(goal_of(build), &build); }
    /// The certificate that no allowed build has a higher goal than this.
    Certificate at_most(Frac goal) { return write(goal, nullptr); }
    /// The certificate that no build is allowed.
    Certificate impossible() { return write(std::nullopt, nullptr); }

private:
    static constexpr const char* NEAR_MISS = "a build that is no worse than the answer was found";
    static constexpr i64 UNIT = 1 << 24;                    // the parts of a slot are counted in 1/2^24 tenths
    struct Rule { i64 times[NS] = {}; i64 need = 0; const std::set<int>* items = nullptr; };       // items: each of these counts as 1

    const int threads; const Engine& eng; const Ask& ask; const Clock::time_point until;
    std::mutex telling;
    std::vector<Rule> rules;
    std::vector<std::vector<Rule>> sets;                    // an allowed build that beats the answer meets all rules of one of them

    bool give_up(const std::string& why) { std::lock_guard g(telling); if (problem.empty()) problem = why; return false; }
    bool late() { return Clock::now() > until && !give_up("the time ran out"); }

    // ---- the text
    void put(const std::string& s) { text += ' '; text += s; }
    void put(i64 x) { char b[24]; auto end = std::to_chars(b, b + sizeof b, x).ptr; text += ' '; text.append(b, end); }
    void put(Frac x) { put(x.n); text += '/'; text += std::to_string(x.d); }
    void put_maybe(int x) { if (x < 0) put("-"); else put(x); }
    template <class List> void put_all(const List& l) { put(i64(l.size())); for (i64 x : l) put(x); }
    void line(const char* name) { text += '\n'; text += name; }

    /// The number as it was typed, not the double closest to it.
    static bool typed(double v, Frac& out) {
        char b[64]; auto end = std::to_chars(b, b + sizeof b, v).ptr;
        return Frac::parse(std::string_view(b, size_t(end - b)), out) && out.d <= 1000000 && std::abs(out.n) <= i64(1) << 40;
    }
    static i64 floor_div(__int128 a, __int128 b) { __int128 q = a / b; return i64(a % b < 0 ? q - 1 : q); }

    // ---- the goal and the rules. The checker derives the same ones from the header
    /// `per`, times the stats in tenths, is at least `least`, or more than that.
    bool rule(const std::array<Frac, NS>& per, Frac least, bool more) {
        __int128 times = 1;
        for (auto& x : per) { times = times / std::gcd(i64(times), x.d) * x.d; if (times > 1000000000) return give_up("the weights of the goal are too fine"); }
        Rule r;
        for (int s = 0; s < NS; s++) r.times[s] = per[s].n * i64(times / per[s].d);
        r.need = more ? floor_div(least.n * times, least.d) + 1 : -floor_div(-least.n * times, least.d);
        rules.push_back(r);
        return true;
    }
    /// What a tenth of each stat adds to the goal.
    std::array<Frac, NS> weights() const {
        std::array<Frac, NS> per; const Frac tenth{1, 10};
        for (auto& [s, w] : ask.goal) for (int k = 0; k < NS; k++) if (s == EP) per[k] = per[k] + w * eng.ep_exact[k] * tenth; else if (s == k) per[k] = per[k] + w * tenth;
        return per;
    }
    Frac goal_of(const Slots& build) const {
        const auto per = weights(); const Totals t = eng.total(build, kit_for(eng, ask, build).points);
        Frac v;
        for (int s = 0; s < NS; s++) v = v + per[s] * Frac{t.tenths[s], 1};
        return v;
    }
    /// What a build with a goal above `top` has. Without a number the first rule is one that every build meets.
    /// `always`: builds that reach the site's caps are always a problem of their own, which is more exact.
    bool make_rules(std::optional<Frac> top, bool always) {
        rules.clear();
        if (!(top ? rule(weights(), *top, true) : rule({}, {}, false))) return false;
        auto limits = [&](const Limits& l, int sign, bool ep) {
            for (auto [s, v] : l.v) {
                if ((s == EP) != ep) continue;
                Frac x; std::array<Frac, NS> one; if (!typed(v, x)) return give_up("a rule has too many digits");
                if (ep) {                                   // the site shows two decimals, so what counts is the middle between two of them
                    for (int k = 0; k < NS; k++) one[k] = eng.ep_exact[k] * Frac{sign, 10};
                    Frac edge = Frac::make(__int128(2) * floor_div(__int128(x.n) * 100, x.d) + 1, 200);
                    if (!rule(one, sign > 0 ? edge : -edge, sign < 0)) return false;
                } else { one[s] = {sign, 10}; if (!rule(one, sign > 0 ? x : -x, false)) return false; }
            }
            return true;
        };
        if (!limits(ask.low, 1, false) || !limits(ask.high, -1, false) || !limits(ask.low, 1, true) || !limits(ask.high, -1, true)) return false;
        if (std::isfinite(ask.drawback)) { Limits l; l.set(DRA, ask.drawback); if (!limits(l, -1, false)) return false; }

        std::vector<Rule> others(1);
        others[0].times[INS] = -1; others[0].times[WAR] = ask.warded; others[0].need = -10 * i64(ask.insanity);
        for (auto& ids : ask.force) { Rule r; r.need = 1; r.items = &ids; others.push_back(r); }
        // the site stops counting insanity and warding at a cap, and rows can't. Where more of them is worse, builds above the cap are a problem of their own
        sets = {rules};
        auto split = [&](int s, i64 cap) {
            std::vector<std::vector<Rule>> out;
            for (auto& l : sets) {
                if (!always && std::none_of(l.begin(), l.end(), [&](auto& r) { return r.times[s] < 0; })) { out.push_back(l); continue; }
                auto above = l; Rule r;
                for (auto& x : above) x.need -= std::exchange(x.times[s], 0) * cap;
                r.times[s] = -1; r.need = -cap; out.push_back(l); out.back().push_back(r);
                r.times[s] = 1; r.need = cap + 1; out.push_back(above); out.back().push_back(r);
            }
            sets = out;
        };
        if (ask.warded || ask.insanity > eng.cap_insanity) split(INS, 10 * eng.cap_insanity);
        split(WAR, 10 * eng.cap_warding);
        for (auto& l : sets) l.insert(l.end(), others.begin(), others.end());
        if (eng.magics.size() > 64 || eng.styles.size() > 64) return give_up("there are too many magics");
        return std::all_of(sets.begin(), sets.end(), [](auto& l) { return l.size() <= size_t(MAXM); }) || give_up("there are too many rules");
    }

    void header(std::optional<Frac> top, const Slots* build) {
        auto limits = [&](const char* name, const Limits& l) {
            line(name); put(i64(std::count_if(l.v.begin(), l.v.end(), [](auto& x) { return x.first != EP; })));
            for (auto [s, v] : l.v) if (s != EP) { Frac x; typed(v, x); put(s); put(x); }
        };
        auto maybe = [&](const char* name, const double* v) { line(name); Frac x; if (v && std::isfinite(*v)) { typed(*v, x); put(x); } else put("-"); };
        auto own = [&](const char* name, const std::optional<std::vector<int>>& l) { line(name); if (l) put_all(*l); else put("-"); };
        text = "certificate 4\ndata " + eng.version;
        line("level"); put(eng.level);
        Frac goal_ep; int n = 0;
        for (auto& [s, w] : ask.goal) if (s == EP) goal_ep = goal_ep + w; else n++;
        line("goal"); put(n); for (auto& [s, w] : ask.goal) if (s != EP) { put(s); put(w); }
        line("goalEP"); put(goal_ep);
        limits("low", ask.low); limits("high", ask.high);
        maybe("lowEP", ask.low.find(EP)); maybe("highEP", ask.high.find(EP));
        line("shields"); put(ask.shields); line("insanity"); put(ask.insanity); line("warded"); put(ask.warded);
        maybe("drawback", &ask.drawback);
        line("tier"); put(ask.tier); line("ban"); put_all(ask.ban);
        line("force"); put(i64(ask.force.size())); for (auto& l : ask.force) put_all(l);
        line("class-gear"); put(ask.class_gear); own("magics", ask.magics); own("styles", ask.styles);
        line("claim"); put(build ? "best" : top ? "at-most" : "impossible"); if (top) put(*top);
        if (!build) return;
        const Kit kit = kit_for(eng, ask, *build);
        line("points"); for (int x : kit.points) put(x);
        line("with-magics"); put_all(kit.magics); line("with-styles"); put_all(kit.styles);
        for (auto& p : *build) {
            line("slot");
            if (!p) { put("-"); continue; }
            put(p.item); put(p.level); put_maybe(p.enchant); put_maybe(p.modifier); put_maybe(p.faction); put(i64(p.jewels.size()));
            for (auto& j : p.jewels) { put(j.gem); put(j.tier); if (j.fused < 0) put("-"); else { put(j.fused); put(j.fused_tier); } }
        }
    }

    Certificate write(std::optional<Frac> top, const Slots* build);
    template <int N> class Part;
    template <int N> bool prove(const std::vector<Rule>& l) { return Part<N>(*this, l).write(); }
};

/// The proof for one set of rules, of which there can be N. The fewer that are, the faster.
template <int N> class Certifier::Part {
public:
    Part(Certifier& c, const std::vector<Rule>& r) : top(c), eng(c.eng), ask(c.ask), rules(r), K(int(r.size())) {}
    bool write() {
        make_jewels(); make_pieces();
        if (top.late() || !first_step()) return false;
        Queue all; Case c = start();
        nothing = new_tree(); trees[0] = {REST};
        const int root = new_tree();
        all.push(std::make_unique<Task>(Task{std::move(c), 0, root}));
        std::vector<std::unique_ptr<Worker>> l; std::vector<std::thread> pool;
        for (int t = 0; t < top.threads; t++) l.push_back(std::make_unique<Worker>(*this, all));
        for (int t = 1; t < top.threads; t++) pool.emplace_back([&, t] { l[size_t(t)]->work(); });
        l[0]->work();
        for (auto& t : pool) t.join();
        for (auto& w : l) top.cases += w->cases;
        if (all.failed) return false;
        put_down(root);
        return true;
    }

private:
    /// One number per rule, and zeros. The numbers are whole, and small enough for a double to hold them exactly.
    struct alignas(64) Row {
        double v[N] = {};
        double& operator[](int i) { return v[i]; }
        double operator[](int i) const { return v[i]; }
        bool operator==(const Row& b) const { return std::equal(v, v + N, b.v); }
    };
    using Rows = std::vector<Row, Aligned<Row>>;
    /// The parts of a slot added up, and how many of them are no multiples of 1/2.
    struct Sum {
        i64 lo[NS] = {}, n[NS] = {};
        Sum() = default;
        explicit Sum(const Bag& x) { for (int s = 0; s < NS; s++) { lo[s] = i64(std::floor(static_cast<long double>(x.v[s]) * 10 * UNIT)); n[s] = x.v[s] * 2 != std::floor(x.v[s] * 2); } }  // 64 bits hold these products exactly
        Sum operator+(const Sum& b) const { Sum a = *this; for (int s = 0; s < NS; s++) { a.lo[s] += b.lo[s]; a.n[s] += b.n[s]; } return a; }
        bool none(int s) const { return !lo[s] && !n[s]; }
    };
    /// What the jewels of a piece have to do: each of the stats `needs` has to come from one, and `avoid` must not, or Atlantean
    /// gives something else. The stats are those of eng.missing, needs has a bit for each of them, and avoid -1 is nothing.
    struct Kind { int sockets = 0, needs = 0, avoid = -1; auto operator<=>(const Kind&) const = default; };
    /// A piece without its jewels. Item -1: an empty slot.
    struct Make { int item = -1; short level = 0, enchant = -1, modifier = -1, faction = -1, kind = 0; short group = 0; };
    struct Stone { Socketed jewel; std::array<int, NS> stats{}; Row row{}; int has = 0; };                 // has: which of eng.missing it brings
    /// Prices, with what the rules, a jewel, and the jewels of each kind of piece are worth
    struct Price { Row p{}; double needs = 0, socket = 0; std::vector<double> fill; };
    /// What the items need from whoever wears them: magics, fighting styles, or none of these.
    struct Demand {
        uint64_t magics = 0, styles = 0; bool no_magic = false, no_style = false;
        void add(const Item& it) {
            if (it.magic >= 0) magics |= uint64_t(1) << it.magic;
            if (it.style >= 0) styles |= uint64_t(1) << it.style;
            no_magic |= it.type == ARCANIUM && it.tmpl; no_style |= it.type == STRENGTH && it.tmpl;
        }
        void add(const Demand& d) { magics |= d.magics; styles |= d.styles; no_magic |= d.no_magic; no_style |= d.no_style; }
        bool any() const { return magics || styles || no_magic || no_style; }
    };
    enum { CHESTS, PANTS, SHIELDS, ACCESSORIES, GROUPS };
    static constexpr int MEMORY = 4;                        // how many prices a case remembers
    static constexpr double NO = -1e300;                    // what can't be done is worth this
    /// `count` pieces of the list. loss: per set of prices, the latest one first, how far each piece falls short of the best one. low: the least of these.
    struct Slot { int count = 1; std::vector<int> id; std::vector<double> loss[MEMORY]; double low[MEMORY] = {}; };
    /// room: what the open slots together can fall short by, at each of the prices. worn: the latest one first.
    struct Case { Row base{}; std::vector<int> worn; Demand demand; int slots = 0; Slot slot[GROUPS]; int prices = 0; double room[MEMORY] = {}; };
    enum Step : i64 { PRICES, CLOSE, WEAR, USE, LAST, SET, FILL, ONE, REST };
    /// Steps, each followed by its numbers. work: about how long they take the checker, without the branches
    struct Tree : std::vector<i64> { using std::vector<i64>::vector; double work = 0; };
    struct Known { Row base; int free; std::string text; }; // a choice of so many jewels that can't be enough
    /// One more rule for jewels: how many times a / b they bring of another one, each of them rounded up, is at least what is missing, rounded up. As it is about whole numbers, that can say more.
    struct Count { int rule; i64 a, b; double of(double x) const { return std::ceil(x * double(b) / double(a)); } bool operator==(const Count&) const = default; };
    struct Task { Case c; int depth, tree; };
    struct Queue {
        std::mutex lock; std::condition_variable news; std::deque<std::unique_ptr<Task>> l; int busy = 0; std::atomic<int> size{0}; std::atomic<bool> failed{false};
        void push(std::unique_ptr<Task> t) { std::lock_guard g(lock); l.push_back(std::move(t)); size = int(l.size()); news.notify_one(); }
        std::unique_ptr<Task> pop() {
            std::unique_lock g(lock); news.wait(g, [&] { return failed || !l.empty() || !busy; });
            if (failed || l.empty()) return nullptr;
            auto t = std::move(l.front()); l.pop_front(); size = int(l.size()); busy++; return t;
        }
        void finish(bool ok) { std::lock_guard g(lock); busy--; if (!ok) failed = true; news.notify_all(); }
    };
    class Worker;

    Certifier& top; const Engine& eng; const Ask& ask;
    std::vector<Rule> rules; const int K;
    int aim = 0;                                            // the prices are for as much as possible of the first rule. This one has traded places with it
    double scale[N] = {};
    Row need{}, unit{};                                     // unit: what the jewels bring comes in multiples of this. 0: they bring nothing
    bool even[NS] = {};                                     // all jewels have this stat in steps of half a point
    std::vector<Make> makes;
    std::vector<Kind> kinds; std::map<Kind, int> kind_no;
    // the pieces, by number. 0 is an empty slot. Pieces with the same key can't be worn together, unless it is 0
    Rows rows; std::vector<short> kind_of, key_of; std::vector<int> make_of; std::vector<Demand> demand_of;
    std::vector<int> entries[GROUPS], in_use;               // in_use: the kinds of the pieces that are left
    std::vector<Stone> stones;
    Rows gems;                                              // jewels as good as any other
    Rows classes; std::vector<int> has;                     // the same for each choice of eng.missing that they can bring
    std::vector<Count> counts;                              // that may be of use
    std::map<int, Rows> without;                            // the same among those that don't have a stat, with an empty socket
    Price first; double best_piece[3] = {}, best_accessory[3] = {}, slack = 0; int best_item[2] = {-1, -1};  // the first step. best_item: whose family the best accessories are of
    // what the workers have found
    std::mutex lock; std::deque<Row> prices; std::deque<Known> known; std::deque<Tree> trees; struct Open { Row base; int free, tried; }; std::vector<Open, Aligned<Open>> open;       // open: choices of jewels that can be enough. tried: after so many cases it isn't clear yet
    void keep(int tree, Tree t) { std::lock_guard g(lock); trees[size_t(tree)] = std::move(t); }
    int place(int i) const { return !i ? aim : i == aim ? 0 : i; }
    int nothing = 0;                                        // the tree for what is closed by itself
    int new_tree() { std::lock_guard g(lock); trees.emplace_back(); return int(trees.size()) - 1; }
    int new_price(const Row& p) { std::lock_guard g(lock); prices.push_back(p); return int(prices.size()) - 1; }
    int new_known(Known k) { std::lock_guard g(lock); known.push_back(std::move(k)); return int(known.size()) - 1; }

    // ---- rows
    using V8 [[gnu::may_alias]] = double __attribute__((vector_size(64)));
    static double worth(const Row& a, const Row& b) {
        const V8 *x = reinterpret_cast<const V8*>(a.v), *y = reinterpret_cast<const V8*>(b.v); V8 s = x[0] * y[0];
        for (int k = 1; k < N / 8; k++) s += x[k] * y[k];
        return ((s[0] + s[4]) + (s[2] + s[6])) + ((s[1] + s[5]) + (s[3] + s[7]));
    }
    static bool at_most(const Row& a, const Row& b) { bool ok = true; for (int i = 0; i < N; i++) ok &= a[i] <= b[i]; return ok; }
    static Row plus(Row a, const Row& b) { for (int i = 0; i < N; i++) a[i] += b[i]; return a; }
    static Row minus(Row a, const Row& b) { for (int i = 0; i < N; i++) a[i] -= b[i]; return a; }

    /// Leaves out what something else in the list beats.
    Rows best_rows(Rows l) const {
        for (int turn = 0; turn < 2; turn++) {
            Rows left;
            for (auto& x : l) if (top.late()) return l; else if (std::none_of(left.begin(), left.end(), [&](auto& y) { return at_most(x, y); })) left.push_back(x);
            std::reverse(left.begin(), left.end()); l = std::move(left);
        }
        return l;
    }
    /// A slot is at most what its parts add up to, and at least that rounded down, less if the noise can matter.
    Row row_of(const Sum& p, int item) const {
        i64 high[NS], low[NS]; Row r{};
        for (int s = 0; s < NS; s++) {
            high[s] = (p.lo[s] + p.n[s]) >> 24;
            low[s] = (p.lo[s] - !(even[s] && !p.n[s])) >> 24;
        }
        for (int i = 0; i < K; i++) {
            i64 v = rules[size_t(i)].items ? i64(rules[size_t(i)].items->count(item)) : 0;
            for (int s = 0; s < NS; s++) { const i64 t = rules[size_t(i)].times[s]; v += t * (t >= 0 ? high[s] : low[s]); }
            r[i] = double(v);
        }
        return r;
    }
    Row row_of(const std::array<int, NS>& tenths) const {
        Row r{};
        for (int i = 0; i < K; i++) { i64 v = 0; for (int s = 0; s < NS; s++) v += rules[size_t(i)].times[s] * tenths[size_t(s)]; r[i] = double(v); }
        return r;
    }
    static std::array<int, NS> tenths(const Bag& x) { std::array<int, NS> t; for (int s = 0; s < NS; s++) t[size_t(s)] = int(std::lround(x.v[s] * 10)); return t; }
    /// What the piece brings with these jewels, exactly.
    Row row_of(const Make& m, const std::vector<Socketed>& jewels) const {
        Worn w{m.item, m.level, m.enchant, m.modifier, m.faction, jewels};
        Row r = row_of(tenths(eng.slot_total(w)));
        for (int i = 0; i < K; i++) if (rules[size_t(i)].items) r[i] += double(rules[size_t(i)].items->count(m.item));
        return r;
    }

    // ---- pieces and jewels
    void make_jewels() {
        const int n = int(eng.gems.size());
        std::fill(even, even + NS, true);
        auto add = [&](const Socketed& j) {
            const auto t = tenths(eng.jewel(j)); int has = 0;
            for (int s = 0; s < NS; s++) even[s] &= t[size_t(s)] % 5 == 0;
            for (size_t k = 0; k < eng.missing.size(); k++) if (t[size_t(eng.missing[k])]) has |= 1 << k;
            stones.push_back({j, t, row_of(t), has});
        };
        for (int a = 0; a < n; a++) for (int t = 0; t <= ask.tier; t++) {
            add({a, t, -1, 5});
            for (int b = 0; b < n; b++) for (int u = 0; u <= ask.tier; u++) add({a, t, b, u});
        }
    }
    int kind(const Kind& k) { auto [at, fresh] = kind_no.try_emplace(k, int(kinds.size())); if (fresh) kinds.push_back(k); return at->second; }
    void make_pieces() {
        kind({});
        std::map<int, std::vector<int>> at;                 // which items can have a level
        for (size_t i = 0; i < eng.items.size(); i++) {
            const Item& it = eng.items[i];
            if ((it.type != NORMAL && !ask.class_gear) || ask.ban.count(int(i)) || (it.kind == SHIELD && !ask.shields)) continue;
            if (Demand d; d.add(it), clash(d)) continue;
            for (int lv : eng.item_levels(it)) at[lv].push_back(int(i));
        }
        std::vector<int> gifts = eng.missing;               // what Atlantean can give
        if (std::find(gifts.begin(), gifts.end(), POW) == gifts.end()) gifts.insert(gifts.begin(), POW);
        makes.push_back({}); rows.push_back({});
        for (auto& [lv, items] : at) {
            if (top.late()) return;
            std::vector<Sum> enchants(1), mods, factions, gives; // enchant 0: none
            for (size_t e = 0; e < eng.enchants.size(); e++) enchants.emplace_back(eng.enchant_stats(int(e), lv));
            for (size_t m = 0; m < eng.mods.size(); m++) mods.push_back(int(m) == eng.imbued ? Sum() : Sum(eng.modifier_stats(int(m), {}, lv)));
            for (size_t f = 0; f < eng.factions.size(); f++) factions.emplace_back(eng.faction_stats(int(f), lv));
            Bag cost; cost.set(INS, 1);
            for (int s : gifts) { Bag x; x.set(s, eng.essence(s, lv)); gives.push_back(Sum(x) + Sum(cost)); }
            for (int i : items) {
                const Item& it = eng.items[size_t(i)];
                const Bag stats = eng.item_stats(it, lv); const Sum base(stats);
                const short group = it.kind == CHEST ? CHESTS : it.kind == LEGS ? PANTS : it.kind == SHIELD ? SHIELDS : ACCESSORIES;
                auto add = [&](const Sum& extra, int sockets, int modifier, int faction, int gift) {
                    const Sum own = base + extra; sockets += it.sockets;
                    for (size_t e = 0; e < (it.kind == SHIELD ? 1 : enchants.size()); e++) {
                        if (gift >= 0 && e && eng.enchants[e - 1].removes_atlantean) continue;
                        auto put = [&](int needs, int avoid) {
                            makes.push_back({i, short(lv), short(int(e) - 1), short(modifier), short(faction), short(kind({sockets, needs, avoid})), group});
                            rows.push_back(row_of(own + enchants[e], i));
                        };
                        if (gift < 0) { put(0, -1); continue; }
                        int missing = 0;                    // the gift is the first stat that is still missing. Which ones the jewels have to bring depends on the piece
                        for (size_t k = 0; k < eng.missing.size(); k++) {
                            const int s = eng.missing[k];
                            if (base.lo[s] < 0 || enchants[e].lo[s] < 0) { if (s == gift) put(missing, -1); }
                            else if (base.none(s) && enchants[e].none(s)) { if (s == gift) put(missing, int(k)); missing |= 1 << k; }
                        }
                        if (gift == POW) put(missing, -1);
                    }
                };
                auto valid = it.valid; std::sort(valid.begin(), valid.end());       // modifiers first, then factions from 100
                add({}, 0, -1, -1, -1);
                for (int id : valid) if (id < 100 && id != eng.atlantean) add(id == eng.imbued ? Sum(eng.modifier_stats(id, stats, lv)) : mods[size_t(id)], id == eng.gilded, id, -1, -1);
                for (int id : valid) if (id >= 100) add(factions[size_t(id - 100)], 0, -1, id - 100, -1);
                if (std::binary_search(valid.begin(), valid.end(), eng.atlantean))
                    for (size_t g = 0; g < gifts.size(); g++) {
                        add(gives[g], 0, eng.atlantean, -1, gifts[g]);
                        for (int id : valid) if (id >= 100) add(gives[g] + factions[size_t(id - 100)], 0, eng.atlantean, id - 100, gifts[g]);
                    }
            }
        }
    }
    /// Is there nobody who can wear all this?
    bool clash(const Demand& all) const {
        auto points = [](const std::optional<std::vector<int>>& own, uint64_t used, bool none) {
            if (!own) return none && used ? 3 : std::popcount(used);
            for (int x : *own) used &= ~(uint64_t(1) << x);
            return used || (none && !own->empty()) ? 3 : int(own->size());
        };
        return points(ask.magics, all.magics, all.no_magic) + points(ask.styles, all.styles, all.no_style) > 2;
    }
    bool clash(Demand all, int piece) const { const Demand& d = demand_of[size_t(piece)]; if (!d.any()) return false; all.add(d); return clash(all); }

    // ---- what jewels are worth
    /// For each choice of stats, the best jewel that brings all of them, and which one that is. By the stat that it must not bring; the last one is for nothing to avoid.
    struct Fill { double most[8][64]; int arg[8][64]; };
    int avoid_of(const Kind& k) const { return k.avoid < 0 ? int(eng.missing.size()) : k.avoid; }
    /// What the jewels of these kinds of pieces are worth
    void fill(const Row& p, const std::vector<int>& wanted, std::vector<double>& worths, Fill& f) const {
        worths.resize(kinds.size());
        const int B = int(eng.missing.size()), size = 1 << B; unsigned avoids = 0;
        for (int k : wanted) avoids |= 1u << avoid_of(kinds[size_t(k)]);
        double best[64]; int at[64]; std::fill(best, best + 64, NO); std::fill(at, at + 64, -1);
        for (size_t j = 0; j < has.size(); j++) { const double v = worth(p, classes[j]); const int k = has[j]; if (v > best[k]) best[k] = v, at[k] = int(j); }
        for (int a = 0; a <= B; a++) if (avoids >> a & 1) {
            double* m = f.most[a]; int* g = f.arg[a];
            for (int k = 0; k < size; k++) { const bool ok = a == B || !(k >> a & 1); m[k] = ok ? best[k] : NO; g[k] = ok ? at[k] : -1; }
            for (int b = 0; b < B; b++) for (int k = 0; k < size; k++) if (!(k >> b & 1) && m[k | 1 << b] > m[k]) m[k] = m[k | 1 << b], g[k] = g[k | 1 << b];
            if (m[0] < 0) m[0] = 0, g[0] = -1;              // an empty socket
        }
        for (int k : wanted) { const Kind& x = kinds[size_t(k)]; worths[size_t(k)] = reach(f, avoid_of(x), x.sockets, x.needs, nullptr); }
    }
    /// The most that n jewels with these stats are worth. pick: which ones
    static double reach(const Fill& f, int a, int n, int needs, std::vector<int>* pick) {
        if (!needs) { if (pick) for (int k = 0; k < n; k++) if (f.arg[a][0] >= 0) pick->push_back(f.arg[a][0]); return n * f.most[a][0]; }
        if (!n) return NO;
        if (n == 1) { if (pick) pick->push_back(f.arg[a][needs]); return f.most[a][needs]; }
        double best = NO; int at = 0;
        for (int sub = needs; sub; sub = (sub - 1) & needs) {
            if (f.most[a][sub] == NO) continue;
            const double w = reach(f, a, n - 1, needs & ~sub, nullptr);
            if (w > NO && f.most[a][sub] + w > best) best = f.most[a][sub] + w, at = sub;
        }
        if (pick && best > NO) { pick->push_back(f.arg[a][at]); reach(f, a, n - 1, needs & ~at, pick); }
        return best;
    }
    void price_jewels(Price& x, const std::vector<int>& wanted) const {
        static thread_local Fill f;
        x.needs = worth(x.p, need); x.socket = 0; for (auto& g : gems) x.socket = std::max(x.socket, worth(x.p, g));
        fill(x.p, wanted, x.fill, f);
    }
    double worth(const Price& x, int i) const { return worth(x.p, rows[size_t(i)]) + x.fill[size_t(kind_of[size_t(i)])]; }
    /// The jewels that are left, for the prices
    void sort_jewels() {
        Rows l; for (auto& j : stones) l.push_back(j.row);
        gems = best_rows(std::move(l)); classes.clear(); has.clear();
        for (int k = 0; k < 1 << eng.missing.size(); k++) {
            Rows own; for (auto& j : stones) if (j.has == k) own.push_back(j.row);
            for (auto& r : best_rows(std::move(own))) classes.push_back(r), has.push_back(k);
        }
        for (int i = 0; i < K; i++) { i64 g = 0; for (auto& r : classes) g = std::gcd(g, i64(r[i])); unit[i] = double(g); }
    }

    /// Leaves the jewels that can be part of a piece that is good enough, with the best jewels in its other sockets. best_at: what a piece is compared to
    void drop_jewels(const std::vector<int>& every, auto best_at) {
        std::vector<double> most(kinds.size(), NO), any;    // what the pieces of each kind are worth without jewels, compared to the best
        for (int g = 0; g < GROUPS; g++) for (int i : entries[g]) if (i) { double& m = most[size_t(kind_of[size_t(i)])]; m = std::max(m, worth(first.p, rows[size_t(i)]) - best_at(g, i)); }
        Fill f; fill(first.p, every, any, f);
        double chance[64]; std::fill(chance, chance + 64, NO);
        for (int has_ = 0; has_ < 1 << eng.missing.size(); has_++) for (size_t k = 0; k < kinds.size(); k++) {
            const Kind& x = kinds[k];
            if (most[k] == NO || !x.sockets || (x.avoid >= 0 && has_ >> x.avoid & 1)) continue;
            if (const double w = reach(f, avoid_of(x), x.sockets - 1, x.needs & ~has_, nullptr); w > NO) chance[has_] = std::max(chance[has_], most[k] + slack + w);
        }
        std::erase_if(stones, [&](auto& j) { return worth(first.p, j.row) + chance[j.has] < 0; });
    }

    // ---- cases. These steps have to leave exactly what the checker's leave
    /// The best values of a list with different keys, and the first two of these keys. An empty slot can be there more than once.
    struct Best {
        double v[3] = {NO, NO, NO}; int key[3] = {-1, -1, -1}, id[3] = {-1, -1, -1};
        void add(double x, int k, int i) {
            if (x <= v[2]) return;
            int at = 2; if (k) for (int q = 0; q < 2; q++) if (key[q] == k) at = q;
            if (x <= v[at]) return;
            for (; at && v[at - 1] < x; at--) v[at] = v[at - 1], key[at] = key[at - 1], id[at] = id[at - 1];
            v[at] = x; key[at] = k; id[at] = i;
        }
        void finish() { for (int q = 0; q < 2; q++) if (!key[q]) { for (int r = q + 1; r < 3; r++) v[r] = v[q], key[r] = 0, id[r] = id[q]; return; } }
        double sum(int count) const { double s = 0; for (int q = 0; q < count; q++) { if (v[q] == NO) return NO; s += v[q]; } return s; }
        /// The most that a piece with this key adds to the sum
        double cap(int count, int k) const { for (int q = 0; q + 1 < count; q++) if (k && key[q] == k) return v[q]; return v[count - 1]; }
    };
    static bool empty(const Case& c) { return std::any_of(c.slot, c.slot + c.slots, [](auto& s) { return s.id.empty(); }); }
    /// Copies the pieces that `keep` wants and that don't fall short by more than what is left. From and to can be the same.
    template <class Keep> static void sieve(const Slot& a, Slot& b, const double* most, int prices, Keep keep) {
        static thread_local std::vector<char> ok; const size_t n = a.id.size(); ok.assign(n, 1);
        for (int l = 0; l < prices; l++) { const double *x = a.loss[l].data(), m = most[l]; char* o = ok.data(); for (size_t q = 0; q < n; q++) o[q] &= x[q] <= m; }
        size_t kept = 0; for (size_t q = 0; q < n; q++) kept += ok[q] = ok[q] && keep(q);
        auto pack = [&](const auto& from, auto& to) { if (&from != &to) to.resize(n); size_t k = 0; for (size_t q = 0; q < n; q++) if (ok[q]) to[k++] = from[q]; to.resize(kept); };
        pack(a.id, b.id); for (int l = 0; l < prices; l++) pack(a.loss[l], b.loss[l]);
    }
    /// What is left of the room when every slot falls short by the least it can
    static void rest(const Case& c, double* out) { for (int l = 0; l < c.prices; l++) { out[l] = c.room[l]; for (int s = 0; s < c.slots; s++) out[l] -= c.slot[s].count * c.slot[s].low[l]; } }
    static void tighten(Case& c) {
        double left[MEMORY], most[MEMORY]; rest(c, left);
        for (int s = 0; s < c.slots; s++) { for (int l = 0; l < c.prices; l++) most[l] = left[l] + c.slot[s].low[l]; sieve(c.slot[s], c.slot[s], most, c.prices, [](size_t) { return true; }); }
    }
    /// True: some slot has nothing left, so the case is closed.
    static bool settle(Case& c) {
        if (empty(c)) return true;
        if (c.slots <= 1) return false;
        for (int s = 0; s < c.slots; s++) for (int l = 0; l < c.prices; l++) c.slot[s].low[l] = *std::min_element(c.slot[s].loss[l].begin(), c.slot[s].loss[l].end());
        tighten(c);
        return empty(c);
    }
    /// New prices. True: they close the case.
    bool apply(Case& c, const Price& x) const {
        const int L = std::min(c.prices + 1, MEMORY);
        double room = worth(x.p, c.base) - x.needs; for (int i : c.worn) room += x.fill[size_t(kind_of[size_t(i)])];
        for (int l = L - 1; l > 0; l--) c.room[l] = c.room[l - 1];
        for (int s = 0; s < c.slots; s++) {
            Slot& a = c.slot[s];
            for (int l = MEMORY - 1; l > 0; l--) { a.loss[l].swap(a.loss[l - 1]); a.low[l] = a.low[l - 1]; }
            auto& v = a.loss[0]; v.resize(a.id.size()); a.low[0] = 0;
            Best b; for (size_t q = 0; q < v.size(); q++) { v[q] = worth(x, a.id[q]); b.add(v[q], a.count > 1 ? key_of[size_t(a.id[q])] : int(q) + 1, a.id[q]); }
            if (a.count > 1) b.finish();
            const double sum = b.sum(a.count); if (sum == NO) return true;
            room += sum;
            if (a.count == 1) for (double& y : v) y = b.v[0] - y; else for (size_t q = 0; q < v.size(); q++) v[q] = b.cap(a.count, key_of[size_t(a.id[q])]) - v[q];
        }
        c.room[0] = room; c.prices = L;
        tighten(c);
        return settle(c);
    }
    /// The case in which slot s holds its q-th piece, and none of those before it. True: it is closed.
    bool wear(const Case& c, int s, size_t q, Case& d) const {
        const Slot& from = c.slot[s]; const int p = from.id[q], L = c.prices, key = key_of[size_t(p)];
        d.base = plus(c.base, rows[size_t(p)]); d.worn.assign(1, p); d.worn.insert(d.worn.end(), c.worn.begin(), c.worn.end());
        d.demand = c.demand; d.demand.add(demand_of[size_t(p)]); const bool picky = d.demand.any();
        d.prices = L; d.slots = 0; double left[MEMORY], most[MEMORY]; rest(c, left);
        for (int l = 0; l < L; l++) { d.room[l] = c.room[l] - from.loss[l][q]; left[l] += from.low[l] - from.loss[l][q]; }
        for (int k = 0; k < c.slots; k++) {
            const Slot& a = c.slot[k]; const int count = a.count - (k == s); if (!count) continue;
            Slot& b = d.slot[d.slots++]; b.count = count; std::copy(a.low, a.low + MEMORY, b.low);
            for (int l = 0; l < L; l++) most[l] = left[l] + a.low[l];
            sieve(a, b, most, L, [&](size_t r) { return (k != s || (r >= q && (!key || key_of[size_t(a.id[r])] != key))) && (!picky || !clash(d.demand, a.id[r])); });
        }
        return settle(d);
    }
    static void copy(const Case& a, Case& b) {              // without what the slots don't use
        b.base = a.base; b.worn = a.worn; b.demand = a.demand; b.slots = a.slots; b.prices = a.prices; std::copy(a.room, a.room + MEMORY, b.room);
        for (int s = 0; s < a.slots; s++) { const Slot& x = a.slot[s]; Slot& y = b.slot[s]; y.count = x.count; y.id = x.id; for (int l = 0; l < a.prices; l++) y.loss[l] = x.loss[l]; std::copy(x.low, x.low + MEMORY, y.low); }
    }
    static void drop(Slot& a, size_t n, int prices) {       // the first n pieces
        auto cut = [&](auto& l) { l.erase(l.begin(), l.begin() + long(n)); };
        cut(a.id); for (int l = 0; l < prices; l++) cut(a.loss[l]);
    }
    /// By how far they fall short at the latest prices
    static void sort(Slot& a, int prices) {
        const size_t n = a.id.size(); std::vector<std::pair<double, int>> o(n); for (size_t q = 0; q < n; q++) o[q] = {a.loss[0][q], int(q)};
        std::sort(o.begin(), o.end());
        auto move = [&](auto& l) { auto t = l; for (size_t q = 0; q < n; q++) l[q] = t[size_t(o[q].second)]; };
        move(a.id); for (int l = 0; l < prices; l++) move(a.loss[l]);
    }
    Case start() const {
        Case c;
        for (int g = 0; g < GROUPS; g++) if (g != SHIELDS || ask.shields) { Slot& a = c.slot[c.slots++]; a.count = g == ACCESSORIES ? 3 : 1; a.id = entries[g]; }
        return c;
    }

    // ---- the first step, over all pieces
    void swap(int k) { std::swap(rules[0], rules[size_t(k)]); std::swap(need[0], need[k]); std::swap(scale[0], scale[k]); for (auto& r : rows) std::swap(r[0], r[k]); for (auto& j : stones) std::swap(j.row[0], j.row[k]); for (auto& r : gems) std::swap(r[0], r[k]); for (auto& r : classes) std::swap(r[0], r[k]); }
    bool first_step() {
        for (int i = 0; i < K; i++) {
            need[i] = double(rules[size_t(i)].need);
            double m = 0; for (auto& j : stones) m = std::max(m, std::abs(j.row[i]));
            if (!m) for (auto& r : rows) m = std::max(m, std::abs(r[i]));
            scale[i] = m ? m : 1;
        }
        sort_jewels();
        kind_of.resize(makes.size()); key_of.resize(makes.size());
        for (size_t i = 0; i < makes.size(); i++) {
            const Make& m = makes[i]; kind_of[i] = m.kind; key_of[i] = 0; if (m.item < 0) continue;
            entries[m.group].push_back(int(i));
            const Item& it = eng.items[size_t(m.item)]; key_of[i] = short(it.kind == CHEST || it.kind == LEGS || it.kind == SHIELD ? 0 : it.sub == AMULET ? 1 : it.sub == HELMET ? 2 : it.name_id + 3);
        }
        for (auto& l : entries) l.push_back(0);
        std::vector<int> every; for (size_t k = 0; k < kinds.size(); k++) every.push_back(int(k));
        Queue none; Worker w(*this, none); Case c = start();
        if (std::all_of(rules[0].times, rules[0].times + NS, [](i64 x) { return !x; })) { // no goal. The rule that is hardest to meet will do
            double least = INFINITY; int best = 0;
            for (int k = 1; k < K && least > 0 && !top.late(); k++) {
                swap(k);
                w.find(c, first, 46);
                double left = worth(first.p, c.base) - first.needs; for (int s = 0; s < c.slots; s++) { Best b; for (int i : c.slot[s].id) b.add(worth(first, i), c.slot[s].count > 1 ? key_of[size_t(i)] : i + 1, i); if (c.slot[s].count > 1) b.finish(); left += b.sum(c.slot[s].count); }
                const double gap = left > 0 ? left / (first.p[0] * scale[0]) : 0;
                if (gap < least) least = gap, best = k;
                swap(k);
            }
            swap(aim = best);
        }
        w.find(c, first, 46);
        Best best[GROUPS]; double room = 0;
        auto look = [&] {
            price_jewels(first, every); room = -first.needs;
            for (int s = 0, g = 0; g < GROUPS; g++) {
                if (g == SHIELDS && !ask.shields) continue;
                const Slot& a = c.slot[s++]; best[g] = {}; for (int i : a.id) best[g].add(worth(first, i), g == ACCESSORIES ? key_of[size_t(i)] : i + 1, i);
                if (g == ACCESSORIES) best[g].finish(); else best_piece[g] = best[g].v[0];
                room += best[g].sum(a.count);
            }
        };
        look();
        if (room < 0) {                                     // that is all, but rules that contradict each other can make many pieces worth the same. Slightly different prices don't
            const Row exact = first.p; double most = 0; for (int i = 0; i < K; i++) most = std::max(most, exact[i] * scale[i]);
            for (double part = 0.25; part > 1e-6 && (part == 0.25 || room >= 0); part /= 4) {
                std::mt19937 rng(1); for (int i = 0; i < K; i++) first.p[i] = exact[i] + std::floor(part * most / scale[i] * (double(rng()) / 4294967296.0));
                look();
            }
            if (room >= 0) { first.p = exact; look(); }
        }
        const Best& b = best[ACCESSORIES]; std::copy(b.v, b.v + 3, best_accessory); for (int q = 0; q < 2; q++) best_item[q] = makes[size_t(b.id[q])].item;
        slack = std::max(0.0, room);
        // what is left of the jewels and the pieces
        auto best_at = [&](int g, int i) { return g == ACCESSORIES ? b.cap(3, key_of[size_t(i)]) : best_piece[g]; };
        for (int g = 0; g < GROUPS; g++) std::erase_if(entries[g], [&](int i) { return i && best_at(g, i) - worth(first, i) > slack; });
        drop_jewels(every, best_at);
        sort_jewels();
        std::vector<double> can; { Fill f; fill(Row{}, every, can, f); }
        Rows r{Row{}}; std::vector<short> kind{0}, key{0}; make_of = {0}; demand_of = {{}};
        for (int g = 0; g < GROUPS; g++) {
            std::vector<int> l;
            for (int i : entries[g]) {
                if (!i) { l.push_back(0); continue; }
                if (can[size_t(kind_of[size_t(i)])] == NO) continue;
                l.push_back(int(make_of.size())); make_of.push_back(i); r.push_back(rows[size_t(i)]); kind.push_back(kind_of[size_t(i)]); key.push_back(key_of[size_t(i)]);
                Demand d; d.add(eng.items[size_t(makes[size_t(i)].item)]); demand_of.push_back(d);
            }
            entries[g] = std::move(l);
        }
        rows.swap(r); kind_of.swap(kind); key_of.swap(key);
        const std::set<int> used(kind_of.begin(), kind_of.end()); in_use.assign(used.begin(), used.end());
        for (int k : in_use) if (auto [at, fresh] = without.try_emplace(kinds[size_t(k)].avoid); fresh) {
            Rows l(1); for (auto& j : stones) if (at->first < 0 || !(j.has >> at->first & 1)) l.push_back(j.row);
            at->second = best_rows(std::move(l));
        }
        for (int i = 0; i < K; i++) {
            std::set<i64> l; for (auto& g : gems) if (g[i] > 0) l.insert(i64(g[i]));
            for (i64 a : l) for (i64 b = 1; b <= 12; b++) if (std::gcd(a, b) == 1 && double(a) > unit[i] * double(b)) counts.push_back({i, a, b});
        }
        return !top.late();
    }

    // ---- the text
    /// How many numbers a step has.
    size_t numbers(const Tree& t, size_t at) const {
        switch (t[at]) {
            case PRICES: case CLOSE: case USE: return 1;
            case WEAR: return 3;
            case LAST: case SET: return 1 + size_t(t[at + 1]);
            case FILL: return 3 + size_t(t[at + 3]);
            default: return 0;
        }
    }
    void put_down(int root) {
        std::vector<i64> price_no(prices.size(), -1), known_no(known.size(), -1); i64 n_prices = 0, n_known = 0;
        std::vector<double> work(trees.size());             // with all branches
        auto use = [&](i64 i) { if (i64& x = price_no[size_t(i)]; x < 0) x = n_prices++; };
        auto look = [&](auto&& self, const Tree& t) -> double {
            double n = t.work;
            for (size_t at = 0; at < t.size(); at += 1 + numbers(t, at)) {
                if (t[at] == PRICES || t[at] == CLOSE) use(t[at + 1]);
                if (t[at] == LAST) for (size_t k = at + 2; k <= at + numbers(t, at); k++) use(t[k]);
                if (t[at] == FILL) for (size_t k = at + 4; k <= at + numbers(t, at); k++) use(t[k]);
                if (t[at] == USE) known_no[size_t(t[at + 1])] = 0;
                if (t[at] == WEAR) { const size_t k = size_t(t[at + 3]); n += work[k] = self(self, trees[k]); }
            }
            return n;
        };
        const double all = look(look, trees[size_t(root)]);
        for (i64& x : known_no) if (!x) x = n_known++;
        std::vector<size_t> in_order(static_cast<size_t>(n_prices)); for (size_t i = 0; i < prices.size(); i++) if (price_no[i] >= 0) in_order[size_t(price_no[i])] = i;
        auto row = [&](const Row& r) { for (int i = 0; i < K; i++) top.put(i64(r[place(i)])); };
        auto write = [&](auto&& self, const Tree& t, double total) -> void {
            const double part = all / 300; double since = part; // the checker can go through parts of a long tree at the same time
            for (size_t at = 0; at < t.size(); at += 1 + numbers(t, at)) {
                top.text += ' ';
                if (t[at] == WEAR) {
                    const size_t k = size_t(t[at + 3]);
                    if (total > 2 * part && since >= part) { top.text += "b "; since = 0; }
                    since += work[k]; top.text += 'w'; top.put(t[at + 1]); top.put(t[at + 2]); self(self, trees[k], work[k]); continue;
                }
                top.text += "pxwulsfor"[t[at]];
                const size_t n = numbers(t, at), from = t[at] == LAST ? 2 : t[at] == FILL ? 4 : t[at] == PRICES || t[at] == CLOSE ? 1 : n + 1;
                for (size_t q = 1; q <= n; q++) top.put(t[at] == USE ? known_no[size_t(t[at + q])] : q >= from ? price_no[size_t(t[at + q])] : t[at + q]);
            }
        };
        top.line("rules"); top.put(K);
        top.line("first"); row(first.p);
        top.line("best-pieces"); for (double x : best_piece) top.put(i64(x));
        top.line("best-accessories"); for (int q = 0; q < 3; q++) { top.put(i64(best_accessory[q])); if (q < 2) top.put_maybe(best_item[q]); }
        top.line("slack"); top.put(i64(slack));
        top.line("prices"); top.put(n_prices);
        for (size_t i : in_order) { top.text += '\n'; row(prices[i]); }
        top.line("jewels"); top.put(n_known);
        for (size_t i = 0; i < known.size(); i++) if (known_no[i] >= 0) { top.text += '\n'; row(known[i].base); top.put(known[i].free); top.text += known[i].text; }
        top.line("pieces"); write(write, trees[size_t(root)], all);
        top.prices += long(n_prices);
    }
};

/// Goes through cases, as one of several that do so at the same time.
template <int N> class Certifier::Part<N>::Worker {
public:
    Worker(Part& part, Queue& queue) : p(part), q(queue), K(part.K) {}
    void work() { while (auto t = q.pop()) { Tree own; const bool ok = walk(t->c, t->depth, own); p.keep(t->tree, std::move(own)); q.finish(ok); } }
    long cases = 0;

    // ---- prices from the linear program
    /// The best prices for a case. below: some that close it will do. False: nothing fits in one of the slots.
    void find(const Case& c, Price& out, int bits = 30) {
        const int m = K - 1;
        std::vector<int> special;                           // the worn pieces that need something from their jewels
        int free = 0; for (int i : c.worn) { const int k = p.kind_of[size_t(i)]; if (plain(k)) free += p.kinds[size_t(k)].sockets; else special.push_back(k); }
        const int B = c.slots, X = int(special.size());
        double rhs[MAXM]; bool must[MAXR]; std::fill(must, must + MAXR, true);
        for (int i = 0; i < m; i++) rhs[i] = (p.need[i + 1] - c.base[i + 1]) / p.scale[i + 1];
        lp.start(m, B + X, rhs, free, must);
        wanted.clear();
        { in.assign(p.kinds.size(), 0); for (int i : c.worn) in[size_t(p.kind_of[size_t(i)])] = 1; for (int s = 0; s < B; s++) for (int i : c.slot[s].id) in[size_t(p.kind_of[size_t(i)])] = 1; for (size_t k = 0; k < in.size(); k++) if (in[k]) wanted.push_back(int(k)); }
        alignas(64) double a[MAXR] = {}; Row w{}, best_w{}, u{}; double sockets = 0, least = INF;
        auto add_jewels = [&](int k) {
            const Kind& x = p.kinds[size_t(k)]; if (plain(k)) { sockets += x.sockets; return; }
            picked.clear(); reach(jewels, p.avoid_of(x), x.sockets, x.needs, &picked); for (int j : picked) u = plus(u, p.classes[size_t(j)]);
        };
        auto enter = [&](int row, int tag) {
            std::fill(a, a + lp.R, 0.0); for (int i = 0; i < m; i++) a[i] = u[i + 1] / p.scale[i + 1];
            a[m] = -sockets; a[m + 1 + row] = 1;
            return lp.enter(a, u[0] / p.scale[0], tag, 1e-8);
        };
        // most rounds only look at the pieces that were close to the best
        constexpr size_t HOT = 96;
        for (int s = 0; s < B; s++) {
            const Slot& b = c.slot[s]; hot[s].clear(); if (b.id.size() <= 3 * HOT) continue;
            if (!c.prices) { for (size_t k = 0; k < HOT; k++) hot[s].push_back(b.id[k * b.id.size() / HOT]); continue; }
            const auto& x = b.loss[0]; chosen.clear(); double cut = INF;
            auto shorten = [&] { std::nth_element(chosen.begin(), chosen.begin() + HOT, chosen.end()); cut = chosen[HOT].first; chosen.resize(HOT); };
            for (size_t k = 0; k < x.size(); k++) if (x[k] < cut) { chosen.push_back({x[k], b.id[k]}); if (chosen.size() == 4 * HOT) shorten(); }
            if (chosen.size() > HOT) shorten();
            for (auto& o : chosen) hot[s].push_back(o.second);
        }
        bool full = false;
        for (int round = 0; round < 1000; round++) {
            double socket = 0;
            for (int k = 0; k < 1000; k++) {
                if (lp.fix_signs(1e-8)) continue;
                w[0] = 1 / p.scale[0]; for (int i = 0; i < m; i++) w[i + 1] = std::max(0.0, -lp.y[i]) / p.scale[i + 1];
                const Row* at = nullptr; double most = 0;
                for (auto& g : p.gems) if (double v = worth(w, g); v > most) most = v, at = &g;
                socket = most;
                if (!at || !(most - lp.y[m] > 1e-8)) break;
                std::fill(a, a + lp.R, 0.0); for (int i = 0; i < m; i++) a[i] = (*at)[i + 1] / p.scale[i + 1];
                a[m] = 1;
                if (!lp.enter(a, (*at)[0] / p.scale[0], -1, 1e-8)) break;
            }
            p.fill(w, wanted, worths, jewels);
            double all = worth(w, c.base) - worth(w, p.need) + socket * free; bool moved = false, whole = true;
            for (int s = 0; s < X; s++) {
                const double v = worths[size_t(special[size_t(s)])]; all += v;
                if (v - lp.y[m + 1 + B + s] > 1e-8) { u = {}; sockets = 0; add_jewels(special[size_t(s)]); moved |= enter(B + s, -1); }
            }
            for (int s = 0; s < B; s++) {
                const bool some = !full && !hot[s].empty(); whole &= !some; const int count = c.slot[s].count;
                Best b; for (int i : some ? hot[s] : c.slot[s].id) b.add(worth(w, p.rows[size_t(i)]) + worths[size_t(p.kind_of[size_t(i)])], count > 1 ? p.key_of[size_t(i)] : i + 1, i);
                if (count > 1) b.finish();
                if (!some && !hot[s].empty()) for (int k = 0; k < count; k++) if (b.id[k] >= 0) hot[s].push_back(b.id[k]);
                const double v = b.sum(count);
                if (v == NO) { if (some) { full = true; continue; } best_w = w; goto done; }     // not enough pieces for the slot
                all += v;
                if (!(v - lp.y[m + 1 + s] > 1e-8)) continue;
                u = {}; sockets = 0; for (int k = 0; k < count; k++) { u = plus(u, p.rows[size_t(b.id[k])]); add_jewels(p.kind_of[size_t(b.id[k])]); }
                moved |= enter(s, -1);
            }
            if (whole && all < least) { least = all; best_w = w; if (all < -1e-7) break; }
            if (!moved) { if (whole) break; full = true; } else full = false;
        }
        done:
        whole(best_w, out.p, bits); p.price_jewels(out, wanted);
    }
    /// Large enough that rounding them does no harm, and small enough that the checker's sums stay below 2^31, where it is faster.
    void whole(const Row& w, Row& out, int bits) const {
        double sum = 0; for (int i = 0; i < K; i++) sum += w[i] * std::max(std::abs(p.need[i]), 4 * p.scale[i]);
        const double f = std::exp2(bits) / sum;
        for (int i = 0; i < K; i++) out[i] = std::nearbyint(w[i] * f);
    }

private:
    Part& p; Queue& q; const int K;
    Simplex lp; std::vector<int> in, wanted, picked, hot[GROUPS]; std::vector<double> worths; Fill jewels; std::vector<std::pair<double, int>> chosen;
    std::deque<Case> store; Case spare;                     // a case per level
    Case& at(int depth) { while (int(store.size()) <= depth) store.emplace_back(); return store[size_t(depth)]; }
    bool plain(int kind) const { const Kind& k = p.kinds[size_t(kind)]; return !k.needs && k.avoid < 0; }

    // ---- the tree
    static constexpr size_t MANY = 16000;                   // so many accessories are gone through at once
    static constexpr int DEEP = 12;                         // from here on it isn't worth it to share the work
    /// Writes down why nothing in this case beats the answer. own: prices for it, if there are some already. False: there is no time left, or something does.
    bool walk(Case& c, int depth, Tree& out, const Price* own = nullptr) {
        cases++;
        if (p.top.late() || q.failed) return false;
        Price x; if (own) x = *own; else find(c, x);
        const auto size = [](const Case& a) { double n = 0; for (int k = 0; k < a.slots; k++) n += double(a.slot[k].id.size()); return n; };
        const int number = p.new_price(x.p); out.work += 2 * size(c);
        if (p.apply(c, x)) { out.insert(out.end(), {CLOSE, number}); return true; }
        out.insert(out.end(), {PRICES, number});
        p.price_jewels(x, p.in_use);
        if (c.slots == 1 && (c.slot[0].count < 3 || c.slot[0].id.size() <= MANY)) return last(c, x, number, out);
        int s = -1; for (int k = 0; k < c.slots; k++) if (c.slot[k].count == 1 && (s < 0 || c.slot[k].id.size() < c.slot[s].id.size())) s = k;
        if (s < 0) s = 0;
        if (depth) take(x, number);
        sort(c.slot[s], c.prices);
        for (;;) {
            Slot& a = c.slot[s]; Case& d = at(depth);
            size_t i = 0; while (i < a.id.size() && p.wear(c, s, i, d)) out.insert(out.end(), {WEAR, s, a.id[i++], p.nothing}), out.work += size(c);
            if (i == a.id.size()) { out.push_back(REST); return true; }
            const int branch = p.new_tree(); out.insert(out.end(), {WEAR, s, a.id[i], branch}); out.work += size(c);
            drop(a, i + 1, c.prices); const bool over = settle(c);
            Price y; bool priced = false; Tree t;
            if (depth) {                                    // prices that close the case of one piece rule out more pieces here
                find(d, y); priced = true; copy(d, spare);
                if (p.apply(spare, y)) {
                    const int no = p.new_price(y.p); t = {CLOSE, no}; p.keep(branch, std::move(t));
                    if (over) { out.push_back(REST); return true; }
                    p.price_jewels(y, p.in_use);
                    if (p.apply(c, y)) { out.insert(out.end(), {CLOSE, no}); return true; }
                    out.insert(out.end(), {PRICES, no}); out.work += 2 * size(c); sort(c.slot[s], c.prices); continue;
                }
            }
            if (q.size < 8 && depth < DEEP) { auto next = std::make_unique<Task>(); copy(d, next->c); next->depth = depth + 1; next->tree = branch; q.push(std::move(next)); }
            else { if (!walk(d, depth + 1, t, priced ? &y : nullptr)) return false; p.keep(branch, std::move(t)); }
            if (over) { out.push_back(REST); return true; }
        }
    }

    // ---- the last open slot. It goes through all ways to fill it, with several prices at once
    static constexpr int P = 16;                            // the first ones are the case's own, the others were of use lately
    struct Lane { Price x; int number = -1; long used = 0; unsigned news = 0; } lanes[P];
    struct alignas(64) Lanes { double v[P]; const V8& half(int h) const { return reinterpret_cast<const V8*>(v)[h]; } V8& half(int h) { return reinterpret_cast<V8*>(v)[h]; } };
    std::vector<Lanes, Aligned<Lanes>> value; std::vector<unsigned> seen; unsigned news = 0; long now = 0;      // what the pieces are worth in each lane, and when that was worked out
    static unsigned closed(const Lanes& a, const Lanes& b) { return below(a.half(0) + b.half(0), V8{}) | below(a.half(1) + b.half(1), V8{}) << 8; }     // one bit per lane
    void set(int l, const Price& x, int number) { lanes[l] = {x, number, ++now, ++news}; }
    void take(const Price& x, int number) {
        if (seen.empty()) { value.resize(p.rows.size()); seen.assign(p.rows.size(), 0); for (int l = 0; l < P; l++) set(l, x, number); return; }
        int l = 1; for (int k = 2; k < P; k++) if (lanes[k].used < lanes[l].used) l = k;
        set(l, x, number);
    }
    const Lanes& values(int i) {
        Lanes& v = value[size_t(i)]; unsigned& t = seen[size_t(i)];
        if (t != news) { for (int l = 0; l < P; l++) if (lanes[l].news > t) v.v[l] = p.worth(lanes[l].x, i); t = news; }
        return v;
    }
    /// Everything is worn. The latest one first
    struct Leaf { Row base{}; std::vector<int> worn; };
    double over(const Price& x, const Row& base, const std::vector<int>& worn) const { double v = worth(x.p, base) - x.needs; for (int i : worn) v += x.fill[size_t(p.kind_of[size_t(i)])]; return v; }
    /// Jewels come in steps, so a little less of a rule can be as good as this.
    Row round_down(Row b) const {
        for (int i = 0; i < K; i++) if (const double g = p.unit[i], lack = p.need[i] - b[i]; g && lack > 0) b[i] = p.need[i] - std::ceil(lack / g) * g;
        return b;
    }
    /// What can still be worn in a slot, and the most that one or two of the pieces from here on are worth
    struct Level { std::vector<int> id; std::vector<Lanes, Aligned<Lanes>> v, one, two; unsigned at = 0; };
    Level level[3];
    void refresh(Level& l, int left) {
        const size_t n = l.id.size(); l.at = news; l.v.resize(n);
        if (left < 2) { for (size_t k = 0; k < n; k++) l.v[k] = values(l.id[k]); return; }
        l.one.resize(n + 1); if (left > 2) l.two.resize(n + 1);
        double a[P], b[P]; int key[P]; std::fill(a, a + P, NO); std::fill(b, b + P, NO); std::fill(key, key + P, -1);
        auto put = [&](size_t k) { for (int h = 0; h < P; h++) l.one[k].v[h] = a[h]; if (left > 2) for (int h = 0; h < P; h++) l.two[k].v[h] = a[h] + b[h]; };
        put(n);
        for (size_t k = n; k-- > 0;) {
            const Lanes& v = l.v[k] = values(l.id[k]); const int own = p.key_of[size_t(l.id[k])];
            for (int h = 0; h < P; h++) {
                const double x = v.v[h]; const bool more = x > a[h], same = own && key[h] == own;
                b[h] = !own && more ? x : same ? b[h] : more ? a[h] : std::max(b[h], x);    // an empty slot can be there twice
                key[h] = more ? own : key[h]; a[h] = more ? x : a[h];
            }
            put(k);
        }
    }
    bool last(const Case& c, const Price& own, int number, Tree& out) {
        if (seen.empty()) take(own, number);
        set(0, own, number);
        const Slot& a = c.slot[0]; const int count = a.count;
        std::vector<i64> list{number}; unsigned used = 1; std::vector<Price> gone;       // the prices for the checker. gone: those that lost their lane
        std::vector<Leaf> open;
        Lanes base[4]; Row sum[4]; sum[0] = c.base; int worn[3]; std::vector<int> all;
        for (int l = 0; l < P; l++) base[0].v[l] = over(lanes[l].x, c.base, c.worn);
        auto use = [&](unsigned f) {                        // some lanes close this
            if (!(f & used)) { int best = -1; for (int l = 0; l < P; l++) if (f >> l & 1 && (best < 0 || lanes[l].used > lanes[best].used)) best = l; used |= 1u << best; list.push_back(lanes[best].number); }
            for (unsigned g = f & used; g; g &= g - 1) lanes[std::countr_zero(g)].used = ++now;
        };
        { std::vector<std::pair<double, int>> o; for (size_t k = 0; k < a.id.size(); k++) o.push_back({-values(a.id[k]).v[0], int(k)}); std::sort(o.begin(), o.end());
          level[0].id.clear(); for (auto& x : o) level[0].id.push_back(a.id[size_t(x.second)]); level[0].at = 0; }
        auto set_done = [&] {                               // is what is worn now closed? Otherwise it needs prices of its own
            const Row b = round_down(sum[count]); all.assign(worn, worn + count); std::sort(all.begin(), all.end()); all.insert(all.end(), c.worn.begin(), c.worn.end());
            for (int turn = 0; turn < 2; turn++) for (int l = 0; l < P; l++) if ((used >> l & 1) != unsigned(turn) && over(lanes[l].x, b, all) < 0) { use(1u << l); return; }
            Case e; e.base = b; e.worn = all; Price x; find(e, x);
            if (over(x, b, all) >= 0) { open.push_back({sum[count], all}); return; }
            int l = -1; for (int turn = 0; turn < 2 && l < 0; turn++) for (int k = 1; k < P; k++) if ((turn || !(used >> k & 1)) && (l < 0 || lanes[k].used < lanes[l].used)) l = k;
            if (used >> l & 1) gone.push_back(lanes[l].x);
            p.price_jewels(x, p.in_use); set(l, x, p.new_price(x.p)); used |= 1u << l; list.push_back(lanes[l].number);
            base[0].v[l] = over(x, c.base, c.worn); for (int k = 0; k < count; k++) base[k + 1].v[l] = base[k].v[l] + values(worn[k]).v[l];
        };
        bool stop = false;
        auto go = [&](auto&& self, int k, const Demand& demand) -> void {
            if (k > 2) return;
            const int left = count - k; Level& l = level[k]; const size_t size = l.id.size();
            for (size_t n = 0; n < size && !stop; n++) {
                if (l.at != news) refresh(l, left);
                if (left > 1 && n % 64 == 0 && (p.top.late() || this->q.failed)) { stop = true; return; }
                const int i = l.id[n], key = p.key_of[size_t(i)]; const size_t next = n + (key != 0);
                Lanes t; for (int h = 0; h < 2; h++) t.half(h) = base[k].half(h) + l.v[n].half(h);
                if (left > 1) if (const unsigned f = closed(t, left == 3 ? l.two[next] : l.one[next])) { use(f); if (f & 1) return; continue; }     // the pieces are in the order of the first lane
                worn[k] = i; base[k + 1] = t; sum[k + 1] = plus(sum[k], p.rows[size_t(i)]);
                if (left == 1) { set_done(); continue; }
                Demand d = demand; d.add(p.demand_of[size_t(i)]); const bool picky = d.any();
                Level& m = level[k + 1]; m.id.clear(); m.at = 0;
                if (left == 3) for (int h = 0; h < 2; h++) t.half(h) = t.half(h) + l.one[next].half(h);
                for (size_t r = next; r < size; r++) {
                    const int e = l.id[r];
                    if (const unsigned f = closed(t, l.v[r])) { if (!(f & used)) use(f); if (f & 1) break; continue; }
                    if ((key && p.key_of[size_t(e)] == key) || (picky && p.clash(d, e))) continue;
                    m.id.push_back(e);
                }
                if (left == 3) for (int again = 0; again < 6 && m.id.size() > 1; again++) {      // each of them needs a partner that is left
                    Lanes most; std::fill(most.v, most.v + P, NO);
                    for (int e : m.id) { const Lanes& v = values(e); for (int h = 0; h < 2; h++) most.half(h) = larger(most.half(h), v.half(h)); }
                    for (int h = 0; h < 2; h++) most.half(h) = base[k + 1].half(h) + most.half(h);
                    const size_t before = m.id.size();
                    std::erase_if(m.id, [&](int e) { const unsigned f = closed(most, values(e)); if (f && !(f & used)) use(f); return f != 0; });
                    if (m.id.size() * 10 > before * 9) break;
                }
                if (!m.id.empty()) self(self, k + 1, d);
            }
        };
        go(go, 0, c.demand);
        if (stop) return false;
        out.insert(out.end(), {LAST, i64(list.size())}); out.insert(out.end(), list.begin(), list.end());
        out.work += double(a.id.size() * list.size()) * (count > 1 ? 2.5 : 1);
        for (int l = 0; l < P; l++) if (used >> l & 1) gone.push_back(lanes[l].x);
        for (auto& x : open) {
            const Row b = round_down(x.base);
            if (std::any_of(gone.begin(), gone.end(), [&](auto& y) { return over(y, b, x.worn) < 0; })) continue;
            out.insert(out.end(), {SET, count}); out.insert(out.end(), x.worn.begin(), x.worn.begin() + count);
            if (!finish(x, out)) return false;
        }
        out.push_back(REST);
        return true;
    }

    // ---- all but the jewels is decided
    bool stopped = false;                                   // no prices, and no jewels in the pieces that depend on them, close the case
    bool finish(const Leaf& c, Tree& out) {
        if (settled(c, out)) return true;
        const size_t here = out.size(); stopped = false;
        if (fill(c, false, out)) return true;
        if (!stopped) return false;
        stopped = false; out.resize(here);
        if (fill(c, true, out)) return true;
        if (stopped) p.top.give_up(NEAR_MISS);
        return false;
    }
    int sockets(const Leaf& c) const { int n = 0; for (int i : c.worn) n += p.kinds[size_t(p.kind_of[size_t(i)])].sockets; return n; }
    std::vector<Open, Aligned<Open>> known, open;           // what this worker has seen of the two lists. With them it can search while the others go on
    /// Closes the case without a look at the pieces, if that is possible.
    bool settled(const Leaf& c, Tree& out, int most = TRIES) {
        const Row base = round_down(c.base); const int free = sockets(c); int i = -1;
        {
            std::lock_guard g(p.lock);
            for (size_t k = known.size(); k < p.known.size(); k++) known.push_back({p.known[k].base, p.known[k].free, 0});
            open.insert(open.end(), p.open.begin() + long(open.size()), p.open.end());
        }
        for (size_t k = known.size(); k-- > 0 && i < 0;) if (free <= known[k].free && at_most(base, known[k].base)) i = int(k);
        if (i < 0) {
            for (auto& x : open) if (free >= x.free && most <= x.tried && at_most(x.base, base)) return false;
            std::string text; std::vector<int> all(p.gems.size()); std::iota(all.begin(), all.end(), 0); tries = most;
            if (!choose(base, free, all, text)) { std::lock_guard g(p.lock); p.open.push_back({base, free, tries < 0 ? most : ENOUGH}); return false; }
            i = p.new_known({base, free, std::move(text)});
        }
        out.insert(out.end(), {USE, i});
        return true;
    }
    static constexpr int TRIES = 2000, ENOUGH = 1000000;      // if this many cases aren't enough, a look at the pieces will be cheaper. The second number is for when that didn't help
    int tries = 0;                                          // how many are left
    std::vector<Count> with;                                // the counts that are in use
    std::vector<double> used, priced;                       // how often the linear program takes each jewel, and its prices, for the rules and then for the counts
    /// Prices for a choice of so many of these jewels.
    void find(const Row& base, int free, const std::vector<int>& l) {
        const int M = K + int(with.size()), m = M - 1; double rhs[MAXM], scale[MAXM + 1];
        const auto lack = [&](int i) { return p.need[i] - base[i]; };
        for (int i = 0; i < M; i++) { const Count* c = i < K ? nullptr : &with[size_t(i - K)]; scale[i] = c ? c->of(p.scale[c->rule]) : p.scale[i]; if (i) rhs[i - 1] = (c ? c->of(lack(c->rule)) : lack(i)) / scale[i]; }
        std::vector<std::array<double, MAXM + 1>> rows(l.size());
        for (size_t j = 0; j < l.size(); j++) { const Row& g = p.gems[size_t(l[j])]; for (int i = 0; i < M; i++) rows[j][size_t(i)] = i < K ? g[i] / scale[i] : with[size_t(i - K)].of(g[with[size_t(i - K)].rule]) / scale[i]; }
        lp.start(m, 0, rhs, free, nullptr);
        alignas(64) double a[MAXR] = {}; a[m] = 1; priced.assign(size_t(M), 0); priced[0] = 1;
        for (int k = 0; k < 1000; k++) {
            if (lp.fix_signs(1e-8)) continue;
            for (int i = 0; i < m; i++) priced[size_t(i + 1)] = std::max(0.0, -lp.y[i]);
            int best = -1; double most = 0;
            for (size_t j = 0; j < l.size(); j++) { double v = 0; for (int i = 0; i < M; i++) v += priced[size_t(i)] * rows[j][size_t(i)]; if (v > most) most = v, best = int(j); }
            if (best < 0 || !(most - lp.y[m] > 1e-8)) break;
            std::copy(&rows[size_t(best)][1], &rows[size_t(best)][0] + M, a);
            if (!lp.enter(a, rows[size_t(best)][0], best, 1e-8)) break;
        }
        used.assign(l.size(), 0); for (int i = 0; i < lp.R; i++) if (lp.tag[i] >= 0) used[size_t(lp.tag[i])] += lp.x[i];
        double sum = 0; for (int i = 0; i < M; i++) sum += priced[size_t(i)] * std::max(i ? std::abs(rhs[i - 1]) : std::abs(lack(0)) / scale[0], 4.0);
        for (int i = 0; i < M; i++) priced[size_t(i)] = std::nearbyint(priced[size_t(i)] / scale[i] * std::exp2(30) / sum);
    }
    /// Counts of which the jewels in this answer of the linear program don't have enough. False: there is none.
    bool count(const Row& base, const std::vector<int>& l) {
        for (size_t k = with.size(); k-- > 0;) if (!priced[size_t(K) + k]) { with.erase(with.begin() + long(k)); priced.erase(priced.begin() + K + long(k)); }
        std::vector<double> gap(size_t(K), 0.01); std::vector<const Count*> best(size_t(K), nullptr);
        for (auto& c : p.counts) {
            double have = 0; for (size_t j = 0; j < l.size(); j++) if (used[j] > 0) have += used[j] * c.of(p.gems[size_t(l[j])][c.rule]);
            const double want = c.of(p.need[c.rule] - base[c.rule]), short_ = (want - have) / std::max(want, 1.0);
            if (short_ > gap[size_t(c.rule)] && std::find(with.begin(), with.end(), c) == with.end()) gap[size_t(c.rule)] = short_, best[size_t(c.rule)] = &c;
        }
        bool any = false; for (auto* c : best) if (c && K + int(with.size()) < MAXM) with.push_back(*c), any = true;
        return any;
    }
    /// Goes through the jewels, of which these are left. False: some of them get everything, or that may be.
    bool choose(Row base, int free, std::vector<int> l, std::string& text) {
        cases++; base = round_down(base);
        int bad = -1; for (int i = 0; i < K && bad < 0; i++) if (base[i] < p.need[i]) bad = i;
        if (bad < 0 || --tries < 0 || (tries % 64 == 0 && p.top.late())) return false;
        std::vector<double> v(l.size()); double socket = 0, room = 0;
        for (int round = 0; round < 12; round++) {
            if (free && !l.empty()) find(base, free, l); else { with.clear(); used.assign(l.size(), 0); priced.assign(size_t(K), 0); priced[size_t(bad)] = 1; }
            auto value = [&](const Row& x) { double t = 0; for (int i = 0; i < K; i++) t += priced[size_t(i)] * x[i]; for (size_t k = 0; k < with.size(); k++) t += priced[size_t(K) + k] * with[k].of(x[with[k].rule]); return t; };
            socket = 0; for (size_t j = 0; j < l.size(); j++) socket = std::max(socket, v[j] = value(p.gems[size_t(l[j])]));
            room = socket * free - value(minus(p.need, base));
            if (room < 0 || round == 11 || !count(base, l)) break;
        }
        auto put = [&](char step) {
            auto add = [&](i64 x) { char b[24]; text += ' '; text.append(b, std::to_chars(b, b + sizeof b, x).ptr); };
            text += ' '; text += step; for (int i = 0; i < K; i++) add(i64(priced[size_t(p.place(i))]));
            i64 n = 0; for (size_t k = 0; k < with.size(); k++) n += priced[size_t(K) + k] > 0; add(n);
            for (size_t k = 0; k < with.size(); k++) if (const i64 x = i64(priced[size_t(K) + k])) { add(p.place(with[k].rule)); add(with[k].a); add(with[k].b); add(x); }
        };
        if (room < 0) { put('x'); return true; }
        const size_t n = l.size(); size_t kept = 0, at = 0; double most = -1;
        for (size_t k = 0; k < n; k++) {                    // branch on the jewel that the linear program splits most
            if (socket - v[k] > room) continue;
            const double f = used[k] - std::floor(used[k] + 1e-7), x = f > 1e-6 ? 1 + std::min(f, 1 - f) : used[k] > 1e-6 ? 0.5 : 0;
            if (x > most) most = x, at = kept;
            l[kept++] = l[k];
        }
        l.resize(kept);
        if (kept < n) put('p');
        if (l.empty()) return choose(base, free, l, text);
        text += " g "; text += std::to_string(at);
        if (!choose(plus(base, p.gems[size_t(l[at])]), free - 1, l, text)) return false;
        l.erase(l.begin() + long(at));
        return choose(base, free, std::move(l), text);
    }

    /// Prices for cases that are hard to close, with what jewels are worth at them
    struct Tight { Price x; Fill f; int number; double loss; };
    std::deque<Tight> tight;
    std::vector<const Tight*> tight_lanes(const Leaf& c) {
        if (tight.size() < 200) {
            std::mt19937 rng(unsigned(tight.size()) + 7);
            for (int k = 0; k < 9; k++) {
                Case x; x.base = c.base; x.worn = c.worn;
                if (k) for (int i = 1; i < K; i++) { i64 u = 0; for (i64 t : p.rules[size_t(i)].times) u = std::max(u, std::abs(t)); x.base[i] += std::floor(20 * double(u) * (double(rng()) / 4294967296.0 - 0.5)); }
                tight.emplace_back(); Tight& t = tight.back(); find(x, t.x); p.price_jewels(t.x, p.in_use); p.fill(t.x.p, p.in_use, worths, t.f);
                t.number = p.new_price(t.x.p); t.loss = 1; for (auto& g : p.gems) t.loss += t.x.socket - worth(t.x.p, g);
            }
        }
        std::vector<std::pair<double, const Tight*>> l; for (auto& t : tight) l.push_back({over(t.x, c.base, c.worn) / t.loss, &t});
        std::sort(l.begin(), l.end()); l.resize(std::min(l.size(), size_t(8)));
        std::vector<const Tight*> r; for (auto& x : l) r.push_back(x.second);
        return r;
    }
    /// One of the worn pieces with its jewels, in every way that these prices don't rule out. whole: false if there are more than `most`
    struct Filled { size_t at = 0; std::vector<const Tight*> use; Rows rows; size_t work = 0; Leaf rest; bool whole = true; };
    Filled fill(const Leaf& c, size_t at, bool exactly, size_t most) {
        Filled f{at, tight_lanes(c), {}, 0, c};
        auto stop = [&] { return !f.whole || p.top.late() || !(f.whole = f.rows.size() <= most); };
        const int i = c.worn[at]; const Make& m = p.makes[size_t(p.make_of[size_t(i)])]; const Kind& kind = p.kinds[size_t(m.kind)]; const Row& row = p.rows[size_t(i)];
        f.rest.base = minus(c.base, row); f.rest.worn.erase(f.rest.worn.begin() + long(at));
        std::vector<double> left; for (auto* t : f.use) left.push_back(over(t->x, f.rest.base, f.rest.worn));
        auto hopeless = [&](const Row& r, int n, int needs) {
            for (size_t k = 0; k < left.size(); k++) { const Tight& t = *f.use[k]; if (left[k] + worth(t.x.p, r) + (exactly ? t.x.socket * n : reach(t.f, p.avoid_of(kind), n, needs, nullptr)) < 0) return true; }
            return false;
        };
        const int stat = kind.avoid < 0 ? -1 : p.eng.missing[size_t(kind.avoid)];
        if (exactly) {
            std::vector<const Stone*> l;
            for (size_t k = p.stones.size(); k-- > 0;) {    // of several with the same stats, the last one
                const Stone& x = p.stones[k];
                if ((stat >= 0 && x.stats[size_t(stat)]) || hopeless(plus(row, x.row), std::max(kind.sockets - 1, 0), 0)) continue;
                if (std::none_of(l.begin(), l.end(), [&](auto* y) { return y->stats == x.stats; })) l.push_back(&x);
            }
            std::reverse(l.begin(), l.end());
            std::vector<Socketed> js;
            auto go = [&](auto&& self, int n, const Row& r) -> void {
                if (stop()) return;
                if (!hopeless(r, 0, 0)) f.rows.push_back(p.row_of(m, js));
                if (n) for (auto* x : l) if (const Row y = plus(r, x->row); !hopeless(y, n - 1, 0)) { js.push_back(x->jewel); self(self, n - 1, y); js.pop_back(); }
            };
            go(go, kind.sockets, row);
        } else {
            const Rows& l = p.without.at(kind.avoid);
            auto go = [&](auto&& self, int n, int needs, size_t from, const Row& r) -> void {
                if (stop()) return;
                if (needs) {
                    const int first = needs & -needs;
                    if (n) for (size_t k = 0; k < p.classes.size(); k++) if (const int h = p.has[k]; h & first && (kind.avoid < 0 || !(h >> kind.avoid & 1)))
                        if (const Row x = plus(r, p.classes[k]); !hopeless(x, n - 1, needs & ~h)) self(self, n - 1, needs & ~h, 0, x);
                    return;
                }
                if (!n) { f.rows.push_back(r); return; }
                for (size_t k = from; k < l.size(); k++) if (const Row x = plus(r, l[k]); !hopeless(x, n - 1, 0)) self(self, n - 1, 0, k, x);
            };
            go(go, kind.sockets, kind.needs, 0, row);
        }
        if (stop()) return f;
        f.work = f.rows.size();
        f.rows = p.best_rows(std::move(f.rows));
        std::erase_if(f.rows, [&](const Row& r) { const Row b = round_down(plus(f.rest.base, r)); return std::any_of(f.use.begin(), f.use.end(), [&](auto* t) { return over(t->x, b, f.rest.worn) < 0; }); });
        return f;
    }
    /// Puts the jewels in the sockets of one piece after another. A piece whose Atlantean depends on the jewels can't have all of them.
    /// `exactly`: with the site's own rounding, in every order.
    bool fill(const Leaf& c, bool exactly, Tree& out) {
        cases++;
        if (p.top.late()) return false;
        std::vector<size_t> can;
        for (size_t k = 0; k < c.worn.size(); k++) if (const int kind = p.kind_of[size_t(c.worn[k])]; c.worn[k] && (exactly || (!plain(kind) && p.kinds[size_t(kind)].sockets))) can.push_back(k);
        if (can.empty()) { if (settled(c, out, ENOUGH)) return true; stopped = true; return false; }
        std::vector<Filled> l;
        for (size_t most = 2000; l.empty(); most *= 10) {
            if (most > 200000) return p.top.give_up("some pieces can have too many different jewels");
            for (size_t k : can) if (Filled f = fill(c, k, exactly, most); f.whole) l.push_back(std::move(f));
            if (p.top.late()) return false;
        }
        std::sort(l.begin(), l.end(), [](auto& a, auto& b) { return a.work < b.work; });     // this is what takes the checker long
        auto with = [&](const Filled& f, const Row& r) { Leaf e = f.rest; e.base = plus(e.base, r); return e; };
        Tree none;                                          // is there one that closes the case right away?
        auto best = std::find_if(l.begin(), l.end(), [&](auto& f) { return std::all_of(f.rows.begin(), f.rows.end(), [&](auto& r) { return settled(with(f, r), none); }); });
        const Filled& f = best == l.end() ? l[0] : *best;
        out.insert(out.end(), {FILL, i64(f.at), i64(exactly), i64(f.use.size())}); for (auto* t : f.use) out.push_back(t->number);
        for (auto& r : f.rows) {
            out.push_back(ONE);
            const Leaf e = with(f, r);
            if (!settled(e, out) && !fill(e, exactly, out)) return false;
        }
        out.push_back(REST);
        return true;
    }
};

inline Certificate Certifier::write(std::optional<Frac> top, const Slots* build) {
    for (bool always : {false, true}) {
        if (always) problem.clear();
        if (!make_rules(top, always)) break;
        header(top, build);
        line("always"); put(always); line("parts"); put(i64(sets.size()));
        if (std::all_of(sets.begin(), sets.end(), [&](auto& l) { return l.size() <= 8 ? prove<8>(l) : l.size() <= 16 ? prove<16>(l) : prove<32>(l); })) { text += "\nend\n"; return std::move(*this); }
        text.clear();
        if (problem != NEAR_MISS) break;
    }
    return *this;
}
