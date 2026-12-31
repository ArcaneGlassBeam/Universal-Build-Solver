// Writes a certificate: a text from which the checker in proof/ can tell that nothing beats the answer.
//
// The search in search.hpp proves its answer, but that proof is only as good as its code. The checker is
// small, and Lean 4 has verified a proof that it is right, so it doesn't matter how a certificate was found.
//
// Nearly everything in it is one argument. Every rule gets a price, and then the sum of the best pieces and
// the best jewels is a ceiling for any build. If it is too low, the case is closed. If not, whatever falls
// short of the best by more than what is left can go, and one more piece gets decided.
//
// All numbers here are whole. A piece has one per rule, worked out from its stats before the site rounds
// the slot down, so it is a little more than the piece really brings. Where that is too coarse, the checker
// goes through the jewels of the piece. It works out the same numbers itself and names pieces, jewels and
// prices by their place in its lists. So the lists have to come out the same, which is why the steps here
// follow proof/BuildProof/{Asks,Rows,Jewels,Pieces,Fills,Cases,Check}.lean closely.
#pragma once
#include "search.hpp"
#include <bit>
#include <charconv>
#include <deque>
#include <random>
#include <unordered_map>
#include <utility>

struct Certificate {
    std::string text, problem;                              // without a text: why there is none
    long cases = 0, prices = 0;                             // for the report
};

class Certifier : Certificate {
public:
    Certifier(const Engine& e, const Ask& a, double limit) : eng(e), ask(a), until(Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(limit))) {}

    /// The certificate that no allowed build beats this one.
    Certificate best(const Slots& build) { return write(goal_of(build), &build); }
    /// The certificate that no allowed build has a higher goal than this.
    Certificate at_most(Frac goal) { return write(goal, nullptr); }
    /// The certificate that no build is allowed.
    Certificate impossible() { return write(std::nullopt, nullptr); }

private:
    static constexpr const char* NEAR_MISS = "a build that is no worse than the answer was found";
    static constexpr i64 UNIT = 1 << 24;                    // the parts of a slot are counted in 1/2^24 tenths
    enum Group { G_CHEST, G_LEGS, G_SHIELD, G_AMULET, G_HELMET, G_OTHER, GROUPS };
    struct Rule { i64 times[NS] = {}; i64 need = 0; const std::set<int>* items = nullptr; };       // items: each of these counts as 1

    const Engine& eng; const Ask& ask; const Clock::time_point until;
    std::vector<Rule> rules;
    std::vector<std::vector<Rule>> sets;                    // an allowed build that beats the answer meets all rules of one of them

    bool give_up(const std::string& why) { if (problem.empty()) problem = why; return false; }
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
        text = "certificate 3\ndata " + eng.version;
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
        make_pieces(); make_jewels();
        if (top.late() || !first_step()) return false;
        std::vector<size_t> roots;
        for (int k = 0; k < 4; k++) {
            auto l = places(ask.shields, k & 1, k >> 1);
            Case c = start(l);
            Tree t; out = &t;
            if (!walk(c, true)) return false;
            learn(std::move(l), Row{}, 0, std::move(t), false);
            roots.push_back(known.size() - 1);
        }
        put_down(roots);
        return true;
    }

private:
    using Row = std::array<i64, N>;                         // one number per rule, and zeros
    /// The parts of a slot added up, and how many of them are no multiples of 1/2.
    struct Sum {
        i64 lo[NS] = {}, n[NS] = {};
        Sum() = default;
        explicit Sum(const Bag& x) { for (int s = 0; s < NS; s++) { lo[s] = i64(std::floor(static_cast<long double>(x.v[s]) * 10 * UNIT)); n[s] = x.v[s] * 2 != std::floor(x.v[s] * 2); } }  // 64 bits hold these products exactly
        Sum operator+(const Sum& b) const { Sum a = *this; for (int s = 0; s < NS; s++) { a.lo[s] += b.lo[s]; a.n[s] += b.n[s]; } return a; }
        bool none(int s) const { return !lo[s] && !n[s]; }
    };
    /// A piece without its jewels. needs: each of these stats has to come from a jewel, and avoid must not, or Atlantean gives something else.
    struct Make { Worn w; Group group = G_OTHER; int sockets = 0; Row row{}; std::vector<int> needs; int avoid = -1; };
    /// Something that can go in a slot, with this many open sockets. family -1: an empty slot. from: nothing for that, and for a piece with all its jewels.
    struct Cand { int family = -1; const Item* item = nullptr; int sockets = 0; Row row{}; const Make* from = nullptr; };
    struct Stone { Socketed jewel; std::array<int, NS> stats{}; Row row{}; };
    using Pieces = std::vector<const Cand*>;
    using Losses = std::vector<std::vector<i64>>;           // per set of prices, the latest one last: how far each piece falls short of the best one
    struct Slot { int rank = 0; Group group = G_OTHER; Pieces pieces; Losses loss; std::vector<i64> low; };        // rank 1 to 3: accessories whose families go up
    struct Case { Row base{}; int free = 0; Pieces worn; std::vector<Slot> slots; std::vector<i64> room; };         // worn: the latest one first
    struct Lane { Row price; i64 socket, needs; };          // prices, with what a jewel and the rules are worth
    enum Step : i64 { PRICES, CLOSE, WEAR, DONE, USE, LAST, FILL, ONE, REST, JEWEL };
    using Tree = std::vector<i64>;                          // steps, each followed by its numbers
    struct Known { std::vector<std::pair<int, Group>> slots; Row base; int free; Tree tree; bool jewels; };         // a closed case

    static constexpr size_t MEMORY = 16;                    // how many prices a case remembers

    Certifier& top; const Engine& eng; const Ask& ask;
    std::vector<Rule> rules; const int K;
    int aim = 0;                                            // the prices are for as much as possible of the first rule. This one has traded places with it
    std::deque<Make> makes; std::vector<Stone> stones; std::deque<Cand> cands;
    double scale[N] = {};
    bool even[NS] = {};                                     // all jewels have this stat in steps of half a point
    Row first{}; i64 best_piece[GROUPS] = {}, first_socket = 0, slack = 0;    // the first step
    std::vector<Row> filters;                               // prices for all pieces that are left, one after the other
    Pieces entries[GROUPS];
    std::vector<Row> gems;                                  // jewels as good as any other
    std::map<int, std::vector<Row>> without;                // the same among those that don't have a stat, with an empty socket
    std::vector<Lane> lanes;
    std::vector<int> recent, tight;                         // lanes that closed something, the latest one first, and those for cases that are hard to close
    std::vector<Known> known;
    /// The known cases with the same open slots. For every 16 and every 256 of them, the most that they have of everything
    struct Shelf { std::vector<int> all; std::vector<std::pair<Row, int>> most[2]; };
    std::unordered_map<i64, Shelf> known_at;                // by slots
    std::vector<std::pair<Row, int>> open;                  // where some jewels get everything
    Tree* out = nullptr;
    bool trying = false, stopped = false;                   // looking for a case that is easy to close, and not finding one

    // ---- rows
    static i64 worth(const Row& price, const Row& x) { i64 v = 0; for (int i = 0; i < N; i++) v += price[i] * x[i]; return v; }
    i64 needs(const Row& price) const { i64 v = 0; for (int i = 0; i < K; i++) v += price[i] * rules[i].need; return v; }
    static bool at_most(const Row& a, const Row& b) { bool ok = true; for (int i = 0; i < N; i++) ok &= a[i] <= b[i]; return ok; }
    static Row plus(Row a, const Row& b) { for (int i = 0; i < N; i++) a[i] += b[i]; return a; }
    static Row minus(Row a, const Row& b) { for (int i = 0; i < N; i++) a[i] -= b[i]; return a; }
    i64 worth(const Row& price, i64 socket, const Cand& p) const { return worth(price, p.row) + socket * p.sockets; }

    /// Leaves out what something else in the list beats.
    template <class T, class Beats> void thin(std::vector<T>& l, Beats beats) const {
        for (int turn = 0; turn < 2; turn++) {
            std::vector<T> left;
            for (auto& x : l) if (top.late()) return; else if (std::none_of(left.begin(), left.end(), [&](auto& y) { return beats(y, x); })) left.push_back(x);
            std::reverse(left.begin(), left.end()); l = std::move(left);
        }
    }
    std::vector<Row> best_rows(std::vector<Row> l) const { thin(l, [&](const Row& y, const Row& x) { return at_most(x, y); }); return l; }

    /// A slot is at most what its parts add up to, and at least that rounded down, less if the noise can matter.
    Row row_of(const Sum& p, int item) const {
        i64 high[NS], low[NS]; Row r{};
        for (int s = 0; s < NS; s++) {
            high[s] = (p.lo[s] + p.n[s]) >> 24;
            low[s] = (p.lo[s] - !(even[s] && !p.n[s])) >> 24;
        }
        for (int i = 0; i < K; i++) {
            for (int s = 0; s < NS; s++) r[i] += rules[i].times[s] * (rules[i].times[s] >= 0 ? high[s] : low[s]);
            if (rules[i].items) r[i] += rules[i].items->count(item);
        }
        return r;
    }
    Row row_of(const std::array<int, NS>& tenths) const {
        Row r{};
        for (int i = 0; i < K; i++) for (int s = 0; s < NS; s++) r[i] += rules[i].times[s] * tenths[s];
        return r;
    }
    static std::array<int, NS> tenths(const Bag& x) { std::array<int, NS> t; for (int s = 0; s < NS; s++) t[s] = int(std::lround(x.v[s] * 10)); return t; }
    /// What the piece brings with these jewels, exactly.
    Row row_of(const Make& m, const std::vector<Socketed>& jewels) const {
        Worn w = m.w; w.jewels = jewels;
        Row r = row_of(tenths(eng.slot_total(w)));
        for (int i = 0; i < K; i++) if (rules[i].items) r[i] += rules[i].items->count(w.item);
        return r;
    }

    // ---- pieces and jewels
    void make_jewels() {
        const int n = int(eng.gems.size());
        auto add = [&](const Socketed& j) { auto t = tenths(eng.jewel(j)); stones.push_back({j, t, row_of(t)}); };
        for (int a = 0; a < n; a++) for (int t = 0; t <= ask.tier; t++) {
            add({a, t, -1, 5});
            for (int b = 0; b < n; b++) for (int u = 0; u <= ask.tier; u++) add({a, t, b, u});
        }
    }
    void make_pieces() {
        std::fill(even, even + NS, true);
        const int n = int(eng.gems.size());
        auto look = [&](const Socketed& j) { auto t = tenths(eng.jewel(j)); for (int s = 0; s < NS; s++) even[s] &= t[s] % 5 == 0; };
        for (int a = 0; a < n; a++) for (int t = 0; t <= ask.tier; t++) { look({a, t, -1, 5}); for (int b = 0; b < n; b++) for (int u = 0; u <= ask.tier; u++) look({a, t, b, u}); }

        std::map<int, std::vector<int>> at;                 // which items can have a level
        for (size_t i = 0; i < eng.items.size(); i++) {
            const Item& it = eng.items[i];
            if ((it.type != NORMAL && !ask.class_gear) || ask.ban.count(int(i)) || (it.kind == SHIELD && !ask.shields)) continue;
            for (int lv : eng.item_levels(it)) at[lv].push_back(int(i));
        }
        std::vector<int> gifts = eng.missing;               // what Atlantean can give
        if (std::find(gifts.begin(), gifts.end(), POW) == gifts.end()) gifts.insert(gifts.begin(), POW);
        for (auto& [lv, items] : at) {
            if (top.late()) return;
            std::vector<Sum> enchants(1), mods, factions, gives; // enchant 0: none
            for (size_t e = 0; e < eng.enchants.size(); e++) enchants.emplace_back(eng.enchant_stats(int(e), lv));
            for (size_t m = 0; m < eng.mods.size(); m++) mods.push_back(int(m) == eng.imbued ? Sum() : Sum(eng.modifier_stats(int(m), {}, lv)));
            for (size_t f = 0; f < eng.factions.size(); f++) factions.emplace_back(eng.faction_stats(int(f), lv));
            Bag cost; cost.set(INS, 1);
            for (int s : gifts) { Bag x; x.set(s, eng.essence(s, lv)); gives.push_back(Sum(x) + Sum(cost)); }
            for (int i : items) {
                const Item& it = eng.items[i];
                const Bag stats = eng.item_stats(it, lv); const Sum base(stats);
                const Group group = it.kind == CHEST ? G_CHEST : it.kind == LEGS ? G_LEGS : it.kind == SHIELD ? G_SHIELD : it.sub == AMULET ? G_AMULET : it.sub == HELMET ? G_HELMET : G_OTHER;
                auto add = [&](const Sum& extra, int sockets, int modifier, int faction, int gift) {
                    const Sum own = base + extra;
                    for (size_t e = 0; e < (it.kind == SHIELD ? 1 : enchants.size()); e++) {
                        if (gift >= 0 && e && eng.enchants[e - 1].removes_atlantean) continue;
                        Make m{Worn{i, lv, int(e) - 1, modifier, faction, {}}, group, it.sockets + sockets, row_of(own + enchants[e], i), {}, -1};
                        if (gift < 0) { makes.push_back(std::move(m)); continue; }
                        std::vector<int> missing;           // the gift is the first stat that is still missing. Which ones the jewels have to bring depends on the piece
                        auto choose = [&](int s, int avoid) { if (s == gift) { makes.push_back(m); makes.back().needs = missing; makes.back().avoid = avoid; } };
                        for (int s : eng.missing) {
                            if (base.lo[s] < 0 || enchants[e].lo[s] < 0) choose(s, -1);
                            else if (base.none(s) && enchants[e].none(s)) { choose(s, s); missing.push_back(s); }
                        }
                        choose(POW, -1);
                    }
                };
                auto valid = it.valid; std::sort(valid.begin(), valid.end());       // modifiers first, then factions from 100
                add({}, 0, -1, -1, -1);
                for (int id : valid) if (id < 100 && id != eng.atlantean) add(id == eng.imbued ? Sum(eng.modifier_stats(id, stats, lv)) : mods[id], id == eng.gilded, id, -1, -1);
                for (int id : valid) if (id >= 100) add(factions[id - 100], 0, -1, id - 100, -1);
                if (std::binary_search(valid.begin(), valid.end(), eng.atlantean))
                    for (size_t g = 0; g < gifts.size(); g++) {
                        add(gives[g], 0, eng.atlantean, -1, gifts[g]);
                        for (int id : valid) if (id >= 100) add(gives[g] + factions[id - 100], 0, eng.atlantean, id - 100, gifts[g]);
                    }
            }
        }
    }

    // ---- prices
    /// Prices from the linear program for a case, as whole numbers. `used`: how often it would take each gem.
    Row find(const Row& base, int free, const std::vector<const Pieces*>& slots, const std::vector<Row>& jewels, int bits = 30, std::vector<double>* used = nullptr) const {
        static thread_local Simplex lp;
        const int m = K - 1, B = int(slots.size());
        double rhs[MAXM], w[N] = {}; bool must[MAXR]; std::fill(must, must + MAXR, true);
        for (int i = 0; i < m; i++) rhs[i] = double(rules[i + 1].need - base[i + 1]) / scale[i + 1];
        lp.start(m, B, rhs, free, must);
        alignas(64) double a[MAXR] = {};
        auto value = [&](const Row& r) { double v = 0; for (int i = 0; i < N; i++) v += w[i] * double(r[i]); return v; };
        auto column = [&](const Row& r, int slot, int sockets) {
            std::fill(a, a + lp.R, 0.0);
            for (int i = 0; i < m; i++) a[i] = double(r[i + 1]) / scale[i + 1];
            if (slot < 0) a[m] = 1; else a[m] = -sockets, a[m + 1 + slot] = 1;
        };
        for (int round = 0; round < 1000; round++) {
            for (int k = 0; k < 1000; k++) {
                if (lp.fix_signs(1e-8)) continue;
                w[0] = 1 / scale[0]; for (int i = 0; i < m; i++) w[i + 1] = std::max(0.0, -lp.y[i]) / scale[i + 1];
                int at = -1; double most = 0;
                for (size_t q = 0; q < jewels.size(); q++) if (double v = value(jewels[q]); v > most) most = v, at = int(q);
                if (at < 0 || !(most - lp.y[m] > 1e-8)) break;
                column(jewels[size_t(at)], -1, 0);
                if (!lp.enter(a, double(jewels[size_t(at)][0]) / scale[0], at, 1e-8)) break;
            }
            const double socket = lp.y[m]; bool moved = false;
            for (int s = 0; s < B; s++) {
                const Cand* at = nullptr; double most = -INF;
                for (auto* p : *slots[size_t(s)]) if (double v = socket * p->sockets + value(p->row); v > most) most = v, at = p;
                if (!at || !(most - lp.y[m + 1 + s] > 1e-8)) continue;
                column(at->row, s, at->sockets);
                moved |= lp.enter(a, double(at->row[0]) / scale[0], -1, 1e-8);
            }
            if (!moved) break;
        }
        if (used) { used->assign(jewels.size(), 0); for (int i = 0; i < lp.R; i++) if (lp.tag[i] >= 0) (*used)[size_t(lp.tag[i])] += lp.x[i]; }
        // large enough that rounding them does no harm, and small enough that the checker's sums stay below 2^31, where it is faster
        double sum = 0; for (int i = 0; i < K; i++) sum += w[i] * std::max(double(std::abs(rules[i].need)), 4 * scale[i]);
        const double f = std::exp2(bits) / sum;
        Row price{}; for (int i = 0; i < K; i++) price[i] = std::llround(w[i] * f);
        return price;
    }
    Row find(const Case& c) const {
        std::vector<const Pieces*> l; for (auto& s : c.slots) l.push_back(&s.pieces);
        return find(c.base, c.free, l, gems);
    }
    i64 socket_of(const Row& price) const { i64 v = 0; for (auto& g : gems) v = std::max(v, worth(price, g)); return v; }

    // ---- the first step, over all pieces
    static std::vector<std::pair<int, Group>> places(bool shields, bool amulet, bool helmet) {
        std::vector<std::pair<int, Group>> l = {{0, G_CHEST}, {0, G_LEGS}};
        if (shields) l.push_back({0, G_SHIELD});
        if (amulet) l.push_back({0, G_AMULET});
        if (helmet) l.push_back({0, G_HELMET});
        for (int k = 1; k <= 3 - amulet - helmet; k++) l.push_back({k, G_OTHER});
        return l;
    }
    void swap(int k) { std::swap(rules[0], rules[size_t(k)]); for (auto& m : makes) std::swap(m.row[0], m.row[size_t(k)]); for (auto& j : stones) std::swap(j.row[0], j.row[size_t(k)]); }
    /// The prices of the first step. Returns what is left at them.
    i64 price_all() {
        for (int i = 0; i < K; i++) {
            i64 m = 0;
            for (auto& j : stones) m = std::max(m, std::abs(j.row[i]));
            if (!m) for (auto& p : makes) m = std::max(m, std::abs(p.row[i]));
            scale[i] = m ? double(m) : 1;
        }
        std::vector<Cand> all(makes.size() + 1); Pieces by[GROUPS];     // the last one: an empty slot
        for (size_t i = 0; i < makes.size(); i++) { all[i].row = makes[i].row; all[i].sockets = makes[i].sockets; by[makes[i].group].push_back(&all[i]); }
        std::vector<const Pieces*> slots; std::vector<Row> rows;
        for (int g : {G_CHEST, G_LEGS, G_SHIELD, G_OTHER}) by[g].push_back(&all.back());
        for (auto [rank, g] : places(ask.shields, true, true)) slots.push_back(&by[g]);
        for (auto& j : stones) rows.push_back(j.row);
        first = find(Row{}, 0, slots, best_rows(rows), 46);
        auto left = [&] {
            first_socket = 0; for (auto& r : rows) first_socket = std::max(first_socket, worth(first, r));
            for (int g = 0; g < GROUPS; g++) best_piece[g] = g == G_AMULET || g == G_HELMET ? -(i64(1) << 60) : 0;
            for (auto& m : makes) best_piece[m.group] = std::max(best_piece[m.group], value(m));
            i64 most = -(i64(1) << 60);
            for (int k = 0; k < 4; k++) { i64 v = -needs(first); for (auto [rank, g] : places(ask.shields, k & 1, k >> 1)) v += best_piece[g]; most = std::max(most, v); }
            return most;
        };
        i64 most = left();
        if (most < 0) {                                     // that is all, but rules that contradict each other can make many pieces worth the same. Slightly different prices don't
            const Row exact = first; double unit = 0; for (int i = 0; i < K; i++) unit = std::max(unit, double(exact[i]) * scale[i]);
            for (double part = 0.25; part > 1e-6 && (part == 0.25 || most >= 0); part /= 4) {
                std::mt19937 rng(1); for (int i = 0; i < K; i++) first[i] = exact[i] + i64(part * unit / scale[i] * (double(rng()) / 4294967296.0));
                most = left();
            }
            if (most >= 0) { first = exact; most = left(); }
        }
        return slack = std::max(i64(0), most);
    }
    i64 value(const Make& m) const { return worth(first, m.row) + first_socket * m.sockets; }
    bool first_step() {
        if (std::all_of(rules[0].times, rules[0].times + NS, [](i64 x) { return !x; })) { // no goal. The rule that is hardest to meet will do
            double least = INFINITY; int best = 0;
            for (int k = 1; k < K && least > 0 && !top.late(); k++) {
                swap(k);
                const double left = double(price_all()), gap = left > 0 ? left / (double(first[0]) * scale[0]) : 0;
                if (gap < least) least = gap, best = k;
                swap(k);
            }
            swap(aim = best);
        }
        price_all();
        std::erase_if(stones, [&](auto& j) { return first_socket - worth(first, j.row) > slack; });
        std::vector<Row> rows; for (auto& j : stones) rows.push_back(j.row);
        gems = best_rows(rows);
        std::map<std::pair<std::vector<int>, int>, std::vector<const Stone*>> picks;
        for (auto& m : makes) {
            const i64 least = best_piece[m.group] - slack;
            if (value(m) < least) continue;
            const Item& it = eng.items[m.w.item];
            const Cand whole{it.name_id, it.type == NORMAL ? nullptr : &it, m.sockets, m.row, &m};
            if (clash({}, whole)) continue;
            std::vector<Cand> l;
            if (m.needs.empty()) l.push_back(whole);
            else {                                          // all ways to get what the piece needs from its jewels
                auto [at, fresh] = picks.try_emplace({m.needs, m.avoid});
                if (fresh) {
                    for (auto& x : stones) if ((m.avoid < 0 || !x.stats[m.avoid]) && std::any_of(m.needs.begin(), m.needs.end(), [&](int s) { return x.stats[s]; })) at->second.push_back(&x);
                    thin(at->second, [&](const Stone* y, const Stone* x) { return std::all_of(m.needs.begin(), m.needs.end(), [&](int s) { return !x->stats[s] || y->stats[s]; }) && at_most(x->row, y->row); });
                }
                auto expand = [&](auto&& self, int n, const std::vector<int>& need, const Row& r) -> void {
                    if (top.late()) return;
                    if (need.empty()) { l.push_back(whole); l.back().sockets = n; l.back().row = r; return; }
                    if (n) for (auto* x : at->second) {
                        if (!x->stats[need[0]]) continue;
                        const Row q = plus(r, x->row);
                        if (worth(first, q) + first_socket * (n - 1) < least) continue;
                        std::vector<int> rest; for (int s : need) if (!x->stats[s]) rest.push_back(s);
                        self(self, n - 1, rest, q);
                    }
                };
                expand(expand, m.sockets, m.needs, m.row);
                thin(l, [&](const Cand& y, const Cand& x) { return x.sockets <= y.sockets && at_most(x.row, y.row); });
            }
            for (auto& p : l) { cands.push_back(p); entries[m.group].push_back(&cands.back()); }
        }
        cands.emplace_back();
        for (auto& l : entries) l.push_back(&cands.back());
        sift();
        return !top.late();
    }
    /// More prices for all pieces, now that the jewels are known better: the best ones for each pattern.
    void sift() {
        for (int k = 0; k < 4; k++) {
            const Row price = find(start(places(ask.shields, k & 1, k >> 1)));
            const i64 socket = socket_of(price);
            std::vector<i64> w[GROUPS]; i64 most[GROUPS], room = 0;
            for (int g = 0; g < GROUPS; g++) {
                for (auto* p : entries[g]) w[g].push_back(worth(price, socket, *p));
                most[g] = *std::max_element(w[g].begin(), w[g].end());
            }
            for (int q = 0; q < 4; q++) { i64 v = -needs(price); for (auto [rank, g] : places(ask.shields, q & 1, q >> 1)) v += most[g]; room = std::max(room, v); }
            size_t gone = 0;
            for (int g = 0; g < GROUPS; g++) {
                size_t q = 0; const size_t before = entries[g].size();
                std::erase_if(entries[g], [&](auto*) { return most[g] - w[g][q++] > room; });
                gone += before - entries[g].size();
            }
            if (gone) filters.push_back(price);
        }
    }
    Case start(const std::vector<std::pair<int, Group>>& l) const { Case c; for (auto [rank, g] : l) c.slots.push_back({rank, g, entries[g], {}, {}}); return c; }

    /// What the items need from whoever wears them: magics, fighting styles, or none of these.
    struct Demand {
        uint64_t magics = 0, styles = 0; bool no_magic = false, no_style = false;
        void add(const Item& it) {
            if (it.magic >= 0) magics |= uint64_t(1) << it.magic;
            if (it.style >= 0) styles |= uint64_t(1) << it.style;
            no_magic |= it.type == ARCANIUM && it.tmpl; no_style |= it.type == STRENGTH && it.tmpl;
        }
    };
    /// Is there nobody who can wear p with these?
    bool clash(Demand all, const Cand& p) const {
        if (!p.item) return false;
        all.add(*p.item);
        auto points = [](const std::optional<std::vector<int>>& own, uint64_t used, bool none) {
            if (!own) return none && used ? 3 : std::popcount(used);
            for (int x : *own) used &= ~(uint64_t(1) << x);
            return used || (none && !own->empty()) ? 3 : int(own->size());
        };
        return points(ask.magics, all.magics, all.no_magic) + points(ask.styles, all.styles, all.no_style) > 2;
    }

    // ---- cases. These steps have to leave exactly what the checker's leave
    static bool before(const Cand& p, const Cand& q) { return q.family < 0 || (p.family >= 0 && p.family < q.family); }
    static bool fits(int r, const Cand& p, int t, const Cand& q) { return !r || !t || r == t || (r < t ? before(p, q) : before(q, p)); }
    static bool empty(const Case& c) { return std::any_of(c.slots.begin(), c.slots.end(), [](auto& s) { return s.pieces.empty(); }); }

    /// Leaves the pieces that `keep` wants and that don't fall short by more than what is left.
    template <class Keep> static void trim(Case& c, Keep keep) {
        const size_t L = c.room.size();
        std::vector<i64> here = c.room;
        for (auto& s : c.slots) for (size_t l = 0; l < L; l++) here[l] -= s.low[l];
        for (auto& s : c.slots) {
            size_t n = 0;
            for (size_t q = 0; q < s.pieces.size(); q++) {
                bool ok = true;
                for (size_t l = L; l-- > 0 && ok;) ok = s.loss[l][q] <= here[l] + s.low[l];
                if (!ok || !keep(s, *s.pieces[q])) continue;
                if (n != q) { s.pieces[n] = s.pieces[q]; for (size_t l = 0; l < L; l++) s.loss[l][n] = s.loss[l][q]; }
                n++;
            }
            s.pieces.resize(n); for (auto& l : s.loss) l.resize(n);
        }
    }
    static void tighten(Case& c) { trim(c, [](auto&, auto&) { return true; }); }
    /// True: some slot has nothing left, so the case is closed.
    static bool settle(Case& c) {
        if (empty(c)) return true;
        if (c.slots.size() <= 1) return false;
        bool same = true;
        for (auto& s : c.slots) for (size_t l = 0; l < c.room.size(); l++) {
            i64 low = s.loss[l][0]; for (i64 x : s.loss[l]) low = std::min(low, x);
            same &= std::exchange(s.low[l], low) == low;
        }
        if (same) return false;                             // these pieces have passed already
        tighten(c);
        return empty(c);
    }
    /// New prices. True: they close the case.
    bool apply(Case& c, const Row& price) const {
        const i64 socket = socket_of(price);
        i64 room = worth(price, c.base) + socket * c.free - needs(price);
        const bool full = c.room.size() == MEMORY;
        if (full) c.room.erase(c.room.begin());
        for (auto& s : c.slots) {
            if (full) { s.loss.erase(s.loss.begin()); s.low.erase(s.low.begin()); }
            std::vector<i64> l; l.reserve(s.pieces.size());
            for (auto* p : s.pieces) l.push_back(worth(price, socket, *p));
            const i64 most = *std::max_element(l.begin(), l.end());
            for (i64& x : l) x = most - x;
            room += most; s.loss.push_back(std::move(l)); s.low.push_back(0);
        }
        c.room.push_back(room);
        tighten(c);
        return settle(c);
    }
    /// The case in which slot s holds its q-th piece. True: it is closed.
    bool put(const Case& c, size_t s, size_t q, Case& d) const {
        const Slot& from = c.slots[s]; const Cand& p = *from.pieces[q]; const size_t L = c.room.size();
        d.base = plus(c.base, p.row); d.free = c.free + p.sockets;
        d.worn.assign(1, &p); d.worn.insert(d.worn.end(), c.worn.begin(), c.worn.end());
        d.room = c.room; for (size_t l = 0; l < L; l++) d.room[l] -= from.loss[l][q];
        Demand demand; for (auto* w : d.worn) if (w->item) demand.add(*w->item);
        std::vector<i64> here = d.room;
        for (size_t k = 0; k < c.slots.size(); k++) if (k != s) for (size_t l = 0; l < L; l++) here[l] -= c.slots[k].low[l];
        d.slots.resize(c.slots.size() - 1);
        for (size_t k = 0, at = 0; k < c.slots.size(); k++) {
            if (k == s) continue;
            const Slot& a = c.slots[k]; Slot& b = d.slots[at++];
            b.rank = a.rank; b.group = a.group; b.low = a.low; b.pieces.clear(); b.loss.resize(L); for (auto& l : b.loss) l.clear();
            for (size_t r = 0; r < a.pieces.size(); r++) {
                bool ok = true;
                for (size_t l = L; l-- > 0 && ok;) ok = a.loss[l][r] <= here[l] + a.low[l];
                if (!ok || !fits(from.rank, p, a.rank, *a.pieces[r]) || clash(demand, *a.pieces[r])) continue;
                b.pieces.push_back(a.pieces[r]); for (size_t l = 0; l < L; l++) b.loss[l].push_back(a.loss[l][r]);
            }
            if (b.pieces.empty()) return true;
        }
        return settle(d);
    }
    static void drop(Case& c, size_t s, size_t n) {         // the first n pieces of a slot
        auto cut = [&](auto& l) { l.erase(l.begin(), l.begin() + long(n)); };
        cut(c.slots[s].pieces); for (auto& l : c.slots[s].loss) cut(l);
    }

    // ---- closed cases
    template <class Slots> static i64 key(const Slots& l) { i64 k = 1; for (auto& [rank, group] : l) k = k * 32 + rank * GROUPS + group; return k; }
    static std::vector<std::pair<int, Group>> slots_of(const Case& c) { std::vector<std::pair<int, Group>> l; for (auto& s : c.slots) l.push_back({s.rank, s.group}); return l; }
    void learn(std::vector<std::pair<int, Group>> slots, const Row& base, int free, Tree tree, bool jewels) {
        Shelf& at = known_at[key(slots)];
        for (int k = 0; k < 2; k++) {
            if (at.all.size() % (k ? 256 : 16) == 0) at.most[k].push_back({base, free});
            auto& [row, n] = at.most[k].back();
            for (int i = 0; i < K; i++) row[i] = std::max(row[i], base[i]);
            n = std::max(n, free);
        }
        at.all.push_back(int(known.size()));
        known.push_back({std::move(slots), base, free, std::move(tree), jewels});
    }
    int find_known(const Case& c) const {
        const auto found = known_at.find(key(slots_of(c)));
        if (found == known_at.end()) return -1;
        const Shelf& at = found->second;
        auto covers = [&](const Row& base, int free) { return c.free <= free && at_most(c.base, base); };
        for (size_t i = 0; i < at.all.size();) {
            if (i % 256 == 0 && !covers(at.most[1][i / 256].first, at.most[1][i / 256].second)) { i += 256; continue; }
            if (i % 16 == 0 && !covers(at.most[0][i / 16].first, at.most[0][i / 16].second)) { i += 16; continue; }
            if (const Known& k = known[size_t(at.all[i])]; covers(k.base, k.free)) return at.all[i];
            i++;
        }
        return -1;
    }

    // ---- the tree
    size_t mark() const { return out->size(); }
    void step(Step s, std::initializer_list<i64> l = {}) { out->push_back(s); out->insert(out->end(), l); }
    void step(Step s, const Row& price) { out->push_back(s); out->insert(out->end(), price.begin(), price.begin() + K); top.prices++; }
    void step(Step s, const std::vector<int>& l) { out->push_back(s); out->push_back(i64(l.size())); out->insert(out->end(), l.begin(), l.end()); }

    /// Writes down why nothing in this case beats the answer. False: there is no time left, or `stopped`.
    bool walk(Case& c, bool whole = false) {
        top.cases++;
        if (top.late()) return false;
        if (!whole) if (int i = find_known(c); i >= 0) { step(USE, {i}); return true; }
        if (c.slots.size() == 1) return last(c);
        const Row price = find(c);
        const size_t here = mark(); i64 left = 0;
        step(PRICES, price);
        if (apply(c, price)) { (*out)[here] = CLOSE; return true; }
        left = c.room.back();
        // a little more of everything and all pieces in the open slots again: if that is closed too, it closes more than this case
        if (!whole) for (double part : {0.1, 0.01}) {
            Case d = start(slots_of(c)); d.base = c.base; d.free = c.free;
            if (!trying) for (int i = 0; i < K; i++) {      // most of what is cheap, and of what costs nothing not without end
                const double cost = std::max(double(price[i]), 0.2 * double(price[0]) * scale[0] / scale[i]), more = part * double(left) / K;
                d.base[i] += i64(more < cost * 10 * scale[i] ? more / cost : 10 * scale[i]);
            }
            const Row base = d.base; Tree t, *before = std::exchange(out, &t); const bool outer = std::exchange(trying, true);
            const bool ok = walk(d, true);
            out = before; trying = outer;
            if (ok) { learn(slots_of(c), base, c.free, std::move(t), false); out->resize(here); step(USE, {i64(known.size()) - 1}); return true; }
            if (!stopped || outer) return false;
            stopped = false;
        }
        size_t s = 0; for (size_t k = 1; k < c.slots.size(); k++) if (c.slots[k].pieces.size() < c.slots[s].pieces.size()) s = k;
        std::set<const Cand*> done;                         // closed by themselves a moment ago, and likely still
        Case d;
        for (;;) {
            size_t q = 0; const auto& l = c.slots[s].pieces;
            for (; q < l.size(); q++) if (!done.count(l[q])) { if (!put(c, s, q, d)) break; done.insert(l[q]); }
            const Cand* p = q < l.size() ? l[q] : nullptr;
            if (p && find_known(d) < 0 && d.slots.size() > 1) { // prices that close the case of one piece rule out more pieces here
                const Row own = find(d); Case e = d;
                if (apply(e, own)) {
                    step(PRICES, own);
                    if (apply(c, own)) { (*out)[mark() - size_t(K) - 1] = CLOSE; return true; }
                    if (std::find(c.slots[s].pieces.begin(), c.slots[s].pieces.end(), p) == c.slots[s].pieces.end()) continue;
                }
            }
            for (q = 0; q < l.size() && put(c, s, q, d); q++) {}
            if (q == l.size()) { step(DONE, {i64(s)}); return true; }
            step(WEAR, {i64(s)});
            if (!walk(d)) return false;
            drop(c, s, q + 1);
        }
    }

    // ---- all but the jewels is decided
    i64 over(const Lane& l, const Row& base, int free) const { return worth(l.price, base) + l.socket * free - l.needs; }
    int add_lane(const Row& price) { lanes.push_back({price, socket_of(price), needs(price)}); return int(lanes.size()) - 1; }
    bool closed_by(const std::vector<int>& l, const Row& base, int free) const { return std::any_of(l.begin(), l.end(), [&](int i) { return over(lanes[size_t(i)], base, free) < 0; }); }
    /// A lane that closes this, or -1.
    int close(const Row& base, int free) {
        for (size_t i = 0; i < recent.size(); i++) if (over(lanes[size_t(recent[i])], base, free) < 0) { std::rotate(recent.begin(), recent.begin() + long(i), recent.begin() + long(i) + 1); return recent[0]; }
        Row price{};
        if (!free) for (int i = 0; i < K && !price[i]; i++) if (base[i] < rules[i].need) { price[i] = 1; for (int k = 0; k < i; k++) price[k] = 0; }
        if (free || std::none_of(price.begin(), price.begin() + K, [](i64 x) { return x; })) price = find(base, free, {}, gems);
        const int l = add_lane(price);
        if (over(lanes[size_t(l)], base, free) < 0) { recent.insert(recent.begin(), l); return l; }
        lanes.pop_back();
        return -1;
    }

    /// The last open slot: every piece in it.
    bool last(const Case& c) {
        std::vector<int> use; std::vector<const Cand*> left;
        Case d;
        auto leaf = [&](const Cand& p) { d.base = plus(c.base, p.row); d.free = c.free + p.sockets; };
        for (auto* p : c.slots[0].pieces) {
            leaf(*p);
            if (closed_by(use, d.base, d.free)) continue;
            if (int l = close(d.base, d.free); l >= 0) use.insert(use.begin(), l); else left.push_back(p);
        }
        step(LAST, use);
        for (auto* p : left) {
            leaf(*p);
            if (closed_by(use, d.base, d.free)) continue;
            d.worn.assign(1, p); d.worn.insert(d.worn.end(), c.worn.begin(), c.worn.end());
            step(ONE);
            if (!jewels(d)) return false;
        }
        step(REST);
        return true;
    }
    /// No prices close this by themselves.
    bool jewels(const Case& c) {
        if (settled(c)) return true;
        if (trying) { stopped = true; return false; }
        const size_t here = mark();
        if (fill(c, false)) return true;
        if (!stopped) return false;
        stopped = false; out->resize(here);
        if (fill(c, true)) return true;
        if (stopped) top.give_up(NEAR_MISS);
        return false;
    }
    /// Closes the case without a look at the pieces, if that is possible.
    bool settled(const Case& c) {
        int i = find_known(c);
        if (i < 0) {
            for (auto& [base, free] : open) if (c.free >= free && at_most(base, c.base)) return false;
            Tree t, *before = std::exchange(out, &t);
            const bool ok = choose(c.base, c.free, gems);
            out = before;
            if (!ok) { open.push_back({c.base, c.free}); return false; }
            learn({}, c.base, c.free, std::move(t), true); i = int(known.size()) - 1;
        }
        step(USE, {i});
        return true;
    }
    /// Goes through the jewels. False: some of them get everything.
    bool choose(const Row& base, int free, std::vector<Row> l) {
        top.cases++;
        int bad = -1; for (int i = 0; i < K && bad < 0; i++) if (base[i] < rules[i].need) bad = i;
        if (bad < 0 || top.late()) return false;
        std::vector<double> used; Row price{};
        if (free && !l.empty()) price = find(base, free, {}, l, 30, &used); else price[bad] = 1;
        i64 socket = 0; for (auto& g : l) socket = std::max(socket, worth(price, g));
        const i64 room = worth(price, base) + socket * free - needs(price);
        if (room < 0) { step(CLOSE, price); return true; }
        const size_t n = l.size(); size_t kept = 0, at = 0; double most = -1;
        for (size_t q = 0; q < n; q++) {                    // branch on the jewel that the linear program splits most
            if (socket - worth(price, l[q]) > room) continue;
            const double f = used[q] - std::floor(used[q] + 1e-7), v = f > 1e-6 ? 1 + std::min(f, 1 - f) : used[q] > 1e-6 ? 0.5 : 0;
            if (v > most) most = v, at = kept;
            l[kept++] = l[q];
        }
        l.resize(kept);
        if (kept < n) step(PRICES, price);
        if (l.empty()) return choose(base, free, l);
        step(JEWEL, {i64(at)});
        const Row with = plus(base, l[at]);
        if (!choose(with, free - 1, l)) return false;
        l.erase(l.begin() + long(at));
        return choose(base, free, std::move(l));
    }

    /// Lanes that leave little of a case that isn't closed.
    std::vector<int> tight_lanes(const Row& base, int free) {
        if (tight.size() < 200) {
            std::mt19937 rng(unsigned(tight.size()) + 7);
            for (int k = 0; k < 9; k++) {
                Row x = base;
                if (k) for (int i = 1; i < K; i++) { i64 u = 0; for (i64 t : rules[i].times) u = std::max(u, std::abs(t)); x[i] += i64(20 * double(u) * (double(rng()) / 4294967296.0 - 0.5)); }
                tight.push_back(add_lane(find(x, free, {}, gems)));
            }
        }
        std::vector<std::pair<double, int>> l;
        for (int i : tight) { const Lane& a = lanes[size_t(i)]; double loss = 1; for (auto& g : gems) loss += double(a.socket - worth(a.price, g)); l.push_back({double(over(a, base, free)) / loss, i}); }
        std::sort(l.begin(), l.end()); l.resize(std::min(l.size(), size_t(8)));
        std::vector<int> r; for (auto& x : l) r.push_back(x.second);
        return r;
    }
    /// The k-th worn piece with its jewels, in every way that these lanes don't rule out.
    struct Filled { size_t at = 0; std::vector<int> use; std::vector<Row> rows; size_t work = 0; Case rest; };
    Filled fill(const Case& c, size_t at, bool exactly) {
        Filled f{at, tight_lanes(c.base, c.free), {}, 0, c};
        const Cand& p = *c.worn[at]; const Make& m = *p.from; Case& d = f.rest;
        d.base = minus(c.base, p.row); d.free -= p.sockets; d.worn.erase(d.worn.begin() + long(at));
        std::vector<i64> left; for (int i : f.use) left.push_back(over(lanes[size_t(i)], d.base, d.free));
        auto hopeless = [&](const Row& r, int n) {
            for (size_t i = 0; i < left.size(); i++) if (const Lane& l = lanes[size_t(f.use[i])]; left[i] + worth(l.price, r) + l.socket * n < 0) return true;
            return false;
        };
        if (exactly) {
            std::vector<const Stone*> l;
            for (size_t i = stones.size(); i-- > 0;) {      // of several with the same stats, the last one
                const Stone& x = stones[i];
                if ((m.avoid >= 0 && x.stats[size_t(m.avoid)]) || hopeless(plus(m.row, x.row), std::max(m.sockets - 1, 0))) continue;
                if (std::none_of(l.begin(), l.end(), [&](auto* y) { return y->stats == x.stats; })) l.push_back(&x);
            }
            std::reverse(l.begin(), l.end());
            std::vector<Socketed> js;
            auto go = [&](auto&& self, int n, const Row& r) -> void {
                if (top.late()) return;
                if (!hopeless(r, 0)) f.rows.push_back(row_of(m, js));
                if (n) for (auto* x : l) if (const Row q = plus(r, x->row); !hopeless(q, n - 1)) { js.push_back(x->jewel); self(self, n - 1, q); js.pop_back(); }
            };
            go(go, m.sockets, m.row);
        } else {
            auto [l, fresh] = without.try_emplace(m.avoid);
            if (fresh) { std::vector<Row> all(1); for (auto& x : stones) if (m.avoid < 0 || !x.stats[size_t(m.avoid)]) all.push_back(x.row); l->second = best_rows(all); }
            auto go = [&](auto&& self, int n, size_t from, const Row& r) -> void {
                if (top.late()) return;
                if (!n) { f.rows.push_back(r); return; }
                for (size_t q = from; q < l->second.size(); q++) if (const Row x = plus(r, l->second[q]); !hopeless(x, n - 1)) self(self, n - 1, q, x);
            };
            go(go, p.sockets, 0, p.row);
        }
        f.work = f.rows.size();
        f.rows = best_rows(std::move(f.rows));
        std::erase_if(f.rows, [&](const Row& r) { return hopeless(r, 0); });
        return f;
    }
    /// Puts the jewels in the sockets of one piece after another. A piece whose Atlantean depends on the jewels can't have all of them.
    /// `exactly`: with the site's own rounding, in every order.
    bool fill(const Case& c, bool exactly) {
        top.cases++;
        if (top.late()) return false;
        std::vector<Filled> l;
        for (size_t k = 0; k < c.worn.size(); k++) if (const Cand& p = *c.worn[k]; p.from && (exactly || (p.from->avoid >= 0 && p.sockets))) l.push_back(fill(c, k, exactly));
        if (top.late()) return false;
        if (l.empty()) { stopped = true; return false; }
        std::sort(l.begin(), l.end(), [](auto& a, auto& b) { return a.work < b.work; });     // this is what takes the checker long
        auto with = [&](const Filled& f, const Row& r) {
            cands.push_back({-1, nullptr, 0, r, nullptr});
            Case e = f.rest; e.base = plus(e.base, r); e.worn.insert(e.worn.begin(), &cands.back());
            return e;
        };
        Tree none, *before = std::exchange(out, &none);     // is there one that closes the case right away?
        auto best = std::find_if(l.begin(), l.end(), [&](auto& f) { return std::all_of(f.rows.begin(), f.rows.end(), [&](auto& r) { return settled(with(f, r)); }); });
        out = before;
        const Filled& f = best == l.end() ? l[0] : *best;
        out->insert(out->end(), {FILL, i64(f.at), i64(exactly), i64(f.use.size())}); out->insert(out->end(), f.use.begin(), f.use.end());
        for (auto& r : f.rows) {
            step(ONE);
            const Case e = with(f, r);
            if (!settled(e) && !fill(e, exactly)) return false;
        }
        step(REST);
        return true;
    }

    // ---- the text
    /// How many numbers a step has.
    size_t numbers(const Tree& t, size_t at) const {
        switch (t[at]) {
            case PRICES: case CLOSE: return size_t(K);
            case WEAR: case DONE: case USE: case JEWEL: return 1;
            case LAST: return 1 + size_t(t[at + 1]);
            case FILL: return 3 + size_t(t[at + 3]);
            default: return 0;
        }
    }
    void put_down(const std::vector<size_t>& roots) {
        std::vector<i64> case_no(known.size(), -1), lane_no(lanes.size(), -1); i64 n_cases = 0, n_lanes = 0;
        for (size_t i : roots) case_no[i] = 0;
        for (size_t i = known.size(); i-- > 0;) {           // only what is used
            if (case_no[i] < 0) continue;
            const Tree& t = known[i].tree;
            for (size_t at = 0; at < t.size(); at += 1 + numbers(t, at)) {
                if (t[at] == USE) case_no[size_t(t[at + 1])] = 0;
                if (t[at] == LAST || t[at] == FILL) for (size_t k = at + (t[at] == LAST ? 2 : 4); k <= at + numbers(t, at); k++) lane_no[size_t(t[k])] = 0;
            }
        }
        for (i64& x : case_no) if (!x) x = n_cases++;
        for (i64& x : lane_no) if (!x) x = n_lanes++;
        auto place = [&](int i) { return size_t(!i ? aim : i == aim ? 0 : i); };
        auto row = [&](const Row& r) { for (int i = 0; i < K; i++) top.put(r[place(i)]); };
        top.line("rules"); top.put(K);
        top.line("prices"); row(first);
        top.line("best-pieces"); for (i64 x : best_piece) top.put(x);
        top.line("slack"); top.put(slack);
        top.line("filters"); top.put(i64(filters.size())); for (auto& r : filters) row(r);
        top.line("lanes"); top.put(n_lanes);
        for (size_t i = 0; i < lanes.size(); i++) if (lane_no[i] >= 0) { top.text += '\n'; row(lanes[i].price); }
        top.line("cases"); top.put(n_cases);
        for (size_t i = 0; i < known.size(); i++) {
            if (case_no[i] < 0) continue;
            const Known& k = known[i]; const Tree& t = k.tree;
            top.line("case"); top.put(i64(k.slots.size())); for (auto [rank, group] : k.slots) { top.put(rank); top.put(group); }
            row(k.base); top.put(k.free);
            top.text += k.jewels ? " gems" : " pieces";
            for (size_t at = 0; at < t.size(); at += 1 + numbers(t, at)) {
                top.text += ' '; top.text += "pxwdulforg"[t[at]];
                if (t[at] == PRICES || t[at] == CLOSE) { for (int i = 0; i < K; i++) top.put(t[at + 1 + place(i)]); continue; }
                const size_t first_lane = t[at] == LAST ? 2 : 4;
                for (size_t q = 1; q <= numbers(t, at); q++) {
                    const i64 x = t[at + q];
                    top.put(t[at] == USE ? case_no[size_t(x)] : (t[at] == LAST || t[at] == FILL) && q >= first_lane ? lane_no[size_t(x)] : x);
                }
            }
        }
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
