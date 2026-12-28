// Writes a certificate: a text from which the checker in proof/ can tell that nothing beats the answer.
//
// The search in search.hpp proves its answer, but that proof is only as good as its code. The checker is
// small, and Lean 4 has verified a proof that it is right, so it doesn't matter how a certificate was found.
//
// A certificate uses one argument only. Every rule gets a price, and then the sum of the best pieces and
// the best jewels is a ceiling for any build. If it is too low, the case is closed. If not, whatever falls
// short of the best by more than what is left can go, and one more piece or jewel gets decided.
//
// All numbers here are whole. A piece has one per rule, worked out from its stats before the site rounds
// the slot down, so it is a little more than the piece really brings. The checker works out the same numbers
// itself and names pieces and jewels by their place in its lists. So the lists have to come out the same,
// which is why the steps here follow proof/BuildProof/{Asks,Rows,Pieces,Jewels,Cases,Check}.lean closely.
#pragma once
#include "search.hpp"
#include <charconv>

class Certifier {
public:
    long cases = 0, prices = 0;                             // for the report
    std::string problem;                                    // why there is no certificate

    Certifier(const Engine& e, const Ask& a, double limit) : eng(e), ask(a), until(Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(limit))) {}

    /// The certificate for this build, or nothing if these rules need more than a certificate can say.
    std::optional<std::string> write(const Slots& build) {
        if (ask.class_gear || !ask.force.empty()) return fail("class gear and --force are not covered");
        if (!make_rules(eng.total(build, {}))) return std::nullopt;
        header(build);
        make_pieces(); make_jewels();
        if (!first_step()) return std::nullopt;
        for (int k = 0; k < 4; k++) {
            text += "\ncases";
            Node nd = start(k & 1, k >> 1);
            text += " t"; thin(nd);
            if (!close(nd)) return std::nullopt;
        }
        text += "\nend\n";
        return std::move(text);
    }

private:
    static constexpr int MAXK = MAXM;                       // rules
    static constexpr i64 UNIT = 1 << 24;                    // the parts of a slot are counted in 1/2^24 tenths
    using Row = std::array<i64, MAXK>;                      // one number per rule
    using Part = std::array<i64, 2 * NS>;                   // the parts of a slot added up, and how many there are of each stat
    enum Group { G_CHEST, G_LEGS, G_SHIELD, G_AMULET, G_HELMET, G_OTHER, GROUPS };
    struct Piece { int family = -1, sockets = 0; Group group = G_OTHER; Row row{}; };        // family -1: an empty slot
    struct Rule { i64 times[NS] = {}; i64 need = 0; };
    using List = std::vector<const Piece*>;
    struct Place { int rank; List pieces; };                // rank 1 to 3: accessories whose families go up
    struct Node { Row base{}; int free = 0; std::vector<Place> slots; std::vector<const Row*> gems; };

    const Engine& eng; const Ask& ask; const Clock::time_point until;
    std::string text;
    std::vector<Rule> rules; int K = 0;
    Frac best;
    std::vector<Piece> pieces; std::vector<Row> jewels;
    double scale[MAXK] = {};
    List kept[GROUPS]; std::vector<const Row*> kept_jewels;

    std::nullopt_t fail(const std::string& why) { if (problem.empty()) problem = why; return std::nullopt; }
    bool give_up(const std::string& why) { fail(why); return false; }

    // ---- the text
    void put(const std::string& s) { text += ' '; text += s; }
    void put(i64 x) { char b[24]; auto end = std::to_chars(b, b + sizeof b, x).ptr; text += ' '; text.append(b, end); }
    void put(Frac x) { put(x.n); text += '/'; text += std::to_string(x.d); }
    void put_maybe(int x) { if (x < 0) put("-"); else put(x); }
    void line(const char* name) { text += '\n'; text += name; }

    /// The number as it was typed, not the double closest to it.
    static bool typed(double v, Frac& out) {
        char b[64]; auto end = std::to_chars(b, b + sizeof b, v).ptr;
        return Frac::parse(std::string_view(b, size_t(end - b)), out) && out.d <= 1000000 && std::abs(out.n) <= i64(1) << 40;
    }
    static i64 floor_div(__int128 a, __int128 b) { __int128 q = a / b; return i64(a % b < 0 ? q - 1 : q); }

    // ---- the goal and the rules. The checker derives the same ones from the header
    /// `per`, times the stats in tenths, is at least `least`, or more than that.
    bool rule(const Frac (&per)[NS], Frac least, bool more) {
        if (K == MAXK - 1) return give_up("there are too many rules");
        __int128 times = 1;
        for (auto& x : per) { times = times / std::gcd(i64(times), x.d) * x.d; if (times > 1000000000) return give_up("the weights of the goal are too fine"); }
        Rule r;
        for (int s = 0; s < NS; s++) r.times[s] = per[s].n * i64(times / per[s].d);
        r.need = more ? floor_div(least.n * times, least.d) + 1 : -floor_div(-least.n * times, least.d);
        // the rows count warding and insanity without the site's caps, which has to be on the safe side
        if (r.times[WAR] < 0 || (r.times[INS] < 0 && (ask.warded || ask.insanity > eng.cap_insanity))) return give_up("warding or that much insanity can't lower the goal or a rule in a certificate");
        rules.push_back(r); K++;
        return true;
    }
    bool make_rules(const Totals& t) {
        Frac per[NS], tenth{1, 10};
        for (auto& [s, w] : ask.goal) for (int k = 0; k < NS; k++) if (s == EP) per[k] = per[k] + w * eng.ep_exact[k] * tenth; else if (s == k) per[k] = per[k] + w * tenth;
        best = {0, 1};
        for (int s = 0; s < NS; s++) best = best + per[s] * Frac{t.tenths[s], 1};
        if (!rule(per, best, true)) return false;
        auto limits = [&](const Limits& l, int sign, bool ep) {
            for (auto [s, v] : l.v) {
                if ((s == EP) != ep) continue;
                Frac x, one[NS]; if (!typed(v, x)) return give_up("a rule has too many digits");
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
        Rule ins; ins.times[INS] = -1; ins.times[WAR] = ask.warded; ins.need = -10 * i64(ask.insanity);
        rules.push_back(ins); K++;
        return true;
    }

    void header(const Slots& build) {
        auto limits = [&](const char* name, const Limits& l) {
            line(name); put(i64(std::count_if(l.v.begin(), l.v.end(), [](auto& x) { return x.first != EP; })));
            for (auto [s, v] : l.v) if (s != EP) { Frac x; typed(v, x); put(s); put(x); }
        };
        auto maybe = [&](const char* name, const double* v) { line(name); Frac x; if (v && std::isfinite(*v)) { typed(*v, x); put(x); } else put("-"); };
        text = "certificate 1\ndata " + eng.version;
        line("level"); put(eng.level);
        Frac goal_ep; int n = 0;
        for (auto& [s, w] : ask.goal) if (s == EP) goal_ep = goal_ep + w; else n++;
        line("goal"); put(n); for (auto& [s, w] : ask.goal) if (s != EP) { put(s); put(w); }
        line("goalEP"); put(goal_ep);
        limits("low", ask.low); limits("high", ask.high);
        maybe("lowEP", ask.low.find(EP)); maybe("highEP", ask.high.find(EP));
        line("shields"); put(ask.shields); line("insanity"); put(ask.insanity); line("warded"); put(ask.warded);
        maybe("drawback", &ask.drawback);
        line("tier"); put(ask.tier); line("ban"); put(i64(ask.ban.size())); for (int i : ask.ban) put(i);
        line("best"); put(best);
        for (auto& p : build) {
            line("slot");
            if (!p) { put("-"); continue; }
            put(p.item); put(p.level); put_maybe(p.enchant); put_maybe(p.modifier); put_maybe(p.faction); put(i64(p.jewels.size()));
            for (auto& j : p.jewels) { put(j.gem); put(j.tier); if (j.fused < 0) put("-"); else { put(j.fused); put(j.fused_tier); } }
        }
        line("rules"); put(K);
    }

    // ---- pieces and jewels
    static Part part(const Bag& x) {
        Part p;                                             // 64 bits of a long double hold these products exactly
        for (int s = 0; s < NS; s++) { p[s] = i64(std::floor(static_cast<long double>(x.v[s]) * 10 * UNIT)); p[NS + s] = x.v[s] != 0; }
        return p;
    }
    static Part sum(Part a, const Part& b) { for (int i = 0; i < 2 * NS; i++) a[i] += b[i]; return a; }
    static bool rare(int s) { return s >= INS; }

    /// A slot is at most what its parts add up to, and at least that rounded down, less if the noise can matter.
    Row row_of(const Part& p) const {
        i64 high[NS], low[NS]; Row r{};
        for (int s = 0; s < NS; s++) {
            high[s] = (p[s] + p[NS + s]) >> 24;
            low[s] = rare(s) && !p[s] && !p[NS + s] ? 0 : (p[s] - 1) >> 24;
        }
        for (int i = 0; i < K; i++) for (int s = 0; s < NS; s++) r[i] += rules[i].times[s] * (rules[i].times[s] >= 0 ? high[s] : low[s]);
        return r;
    }

    void make_pieces() {
        std::map<int, std::vector<int>> at;                 // which items can have a level
        for (size_t i = 0; i < eng.items.size(); i++) {
            const Item& it = eng.items[i];
            if (it.type != NORMAL || ask.ban.count(int(i)) || (it.kind == SHIELD && !ask.shields)) continue;
            for (int lv : eng.item_levels(it)) at[lv].push_back(int(i));
        }
        for (auto& [lv, items] : at) {
            std::vector<Part> enchants(1), factions, gifts; std::vector<Part> mods;      // enchant 0: none
            for (size_t e = 0; e < eng.enchants.size(); e++) enchants.push_back(part(eng.enchant_stats(int(e), lv)));
            for (size_t m = 0; m < eng.mods.size(); m++) mods.push_back(int(m) == eng.imbued ? Part{} : part(eng.modifier_stats(int(m), {}, lv)));
            for (size_t f = 0; f < eng.factions.size(); f++) factions.push_back(part(eng.faction_stats(int(f), lv)));
            Bag cost; cost.set(INS, 1);
            for (int s : eng.missing) { Bag x; x.set(s, eng.essence(s, lv)); gifts.push_back(sum(part(x), part(cost))); }
            for (int i : items) {
                const Item& it = eng.items[i];
                Bag stats = eng.item_stats(it, lv); const Part base = part(stats);
                Group group = it.kind == CHEST ? G_CHEST : it.kind == LEGS ? G_LEGS : it.kind == SHIELD ? G_SHIELD : it.sub == AMULET ? G_AMULET : it.sub == HELMET ? G_HELMET : G_OTHER;
                auto add = [&](const Part& extra, int sockets, bool atlantean) {
                    const Part own = sum(base, extra);
                    for (size_t e = 0; e < (it.kind == SHIELD ? 1 : enchants.size()); e++)
                        if (!(atlantean && e && eng.enchants[e - 1].removes_atlantean)) pieces.push_back({it.name_id, it.sockets + sockets, group, row_of(sum(own, enchants[e]))});
                };
                auto valid = it.valid; std::sort(valid.begin(), valid.end());       // modifiers first, then factions from 100
                add({}, 0, false);
                for (int id : valid) if (id < 100 && id != eng.atlantean) add(id == eng.imbued ? part(eng.modifier_stats(id, stats, lv)) : mods[id], id == eng.gilded, false);
                for (int id : valid) if (id >= 100) add(factions[id - 100], 0, false);
                if (std::binary_search(valid.begin(), valid.end(), eng.atlantean))
                    for (auto& gift : gifts) {
                        add(gift, 0, true);
                        for (int id : valid) if (id >= 100) add(sum(gift, factions[id - 100]), 0, true);
                    }
            }
        }
    }

    void make_jewels() {
        auto add = [&](const Socketed& j) {
            Bag x = eng.jewel(j); Row r{};
            for (int s = 0; s < NS; s++) {
                i64 k = std::lround(x.v[s] * 10); if (!k) continue;
                for (int i = 0; i < K; i++) r[i] += rules[i].times[s] * (rare(s) && rules[i].times[s] < 0 ? k - 1 : k);
            }
            jewels.push_back(r);
        };
        const int n = int(eng.gems.size());
        for (int a = 0; a < n; a++) for (int t = 0; t <= ask.tier; t++) {
            add({a, t, -1, 5});
            for (int b = 0; b < n; b++) for (int u = 0; u <= ask.tier; u++) add({a, t, b, u});
        }
    }

    // ---- prices
    i64 worth(const Row& price, const Row& x) const { i64 v = 0; for (int i = 0; i < K; i++) v += price[i] * x[i]; return v; }

    /// Prices from the linear program for a case, as whole numbers. `used`: how often it would take each gem.
    Row find(const Node& nd, std::vector<double>* used = nullptr) const {
        static thread_local Simplex lp;
        const int m = K - 1, B = int(nd.slots.size());
        double rhs[MAXM], w[MAXK]; bool must[MAXR]; std::fill(must, must + MAXR, true);
        for (int i = 0; i < m; i++) rhs[i] = double(rules[i + 1].need - nd.base[i + 1]) / scale[i + 1];
        lp.start(m, B, rhs, nd.free, must);
        alignas(64) double a[MAXR] = {};
        auto value = [&](const Row& r) { double v = 0; for (int i = 0; i < K; i++) v += w[i] * double(r[i]); return v; };
        auto column = [&](const Row& r, int slot, int sockets) {
            std::fill(a, a + lp.R, 0.0);
            for (int i = 0; i < m; i++) a[i] = double(r[i + 1]) / scale[i + 1];
            if (slot < 0) a[m] = 1; else a[m] = -sockets, a[m + 1 + slot] = 1;
        };
        for (int round = 0; round < 1000; round++) {
            for (int k = 0; k < 1000; k++) {
                if (lp.fix_signs(1e-8)) continue;
                w[0] = 1 / scale[0]; for (int i = 0; i < m; i++) w[i + 1] = std::max(0.0, -lp.y[i]) / scale[i + 1];
                int top = -1; double most = 0;
                for (size_t q = 0; q < nd.gems.size(); q++) if (double v = value(*nd.gems[q]); v > most) most = v, top = int(q);
                if (top < 0 || !(most - lp.y[m] > 1e-8)) break;
                column(*nd.gems[top], -1, 0);
                if (!lp.enter(a, double((*nd.gems[top])[0]) / scale[0], top, 1e-8)) break;
            }
            const double socket = lp.y[m]; bool moved = false;
            for (int s = 0; s < B; s++) {
                const Piece* top = nullptr; double most = -INF;
                for (auto* p : nd.slots[s].pieces) if (double v = socket * p->sockets + value(p->row); v > most) most = v, top = p;
                if (!top || !(most - lp.y[m + 1 + s] > 1e-8)) continue;
                column(top->row, s, top->sockets);
                moved |= lp.enter(a, double(top->row[0]) / scale[0], -1, 1e-8);
            }
            if (!moved) break;
        }
        if (used) { used->assign(nd.gems.size(), 0); for (int i = 0; i < lp.R; i++) if (lp.tag[i] >= 0) (*used)[size_t(lp.tag[i])] += lp.x[i]; }
        double big = 0; for (int i = 0; i < K; i++) big = std::max(big, w[i] * scale[i]);
        const double f = std::min(scale[0] * 0x1p34, 0x1p46 / big);                  // then no product with a row overflows
        Row price{}; for (int i = 0; i < K; i++) price[i] = std::llround(w[i] * f);
        return price;
    }

    /// The ceiling of a case at these prices, less what is needed. Below 0 the case is closed.
    i64 slack(const Node& nd, const Row& price) const {
        i64 socket = 0; for (auto* g : nd.gems) socket = std::max(socket, worth(price, *g));
        i64 v = worth(price, nd.base) + socket * nd.free - needs(price);
        for (auto& s : nd.slots) {
            if (s.pieces.empty()) return -1;
            i64 most = std::numeric_limits<i64>::min();
            for (auto* p : s.pieces) most = std::max(most, worth(price, p->row) + socket * p->sockets);
            v += most;
        }
        return v;
    }
    i64 needs(const Row& price) const { i64 v = 0; for (int i = 0; i < K; i++) v += price[i] * rules[i].need; return v; }

    static size_t size_of(const Node& nd) { size_t n = nd.gems.size(); for (auto& s : nd.slots) n += s.pieces.size(); return n; }

    /// Takes out what these prices rule out, and writes that down if it is any use. True: the case is closed.
    bool apply(Node& nd, const Row& price) {
        const i64 left = slack(nd, price); const size_t before = size_of(nd);
        if (left >= 0) {
            i64 socket = 0; for (auto* g : nd.gems) socket = std::max(socket, worth(price, *g));
            for (auto& s : nd.slots) {
                i64 most = std::numeric_limits<i64>::min();
                auto value = [&](const Piece* p) { return worth(price, p->row) + socket * p->sockets; };
                for (auto* p : s.pieces) most = std::max(most, value(p));
                std::erase_if(s.pieces, [&](const Piece* p) { return most - value(p) > left; });
            }
            std::erase_if(nd.gems, [&](const Row* g) { return socket - worth(price, *g) > left; });
            if (size_of(nd) == before) return false;
        }
        text += " p"; for (int i = 0; i < K; i++) put(price[i]);
        prices++;
        if (left < 0) text += " e";
        return left < 0;
    }

    // ---- the first step, over all pieces
    bool first_step() {
        for (int i = 0; i < K; i++) {
            i64 m = 0;
            for (auto& j : jewels) m = std::max(m, std::abs(j[i]));
            if (!m) for (auto& p : pieces) m = std::max(m, std::abs(p.row[i]));
            scale[i] = m ? double(m) : 1;
        }
        static const Piece none;
        for (auto& p : pieces) kept[p.group].push_back(&p);
        for (int g : {G_CHEST, G_LEGS, G_SHIELD, G_OTHER}) kept[g].push_back(&none);
        for (auto& j : jewels) kept_jewels.push_back(&j);
        const Row price = find(start(true, true));

        i64 socket = 0, top[GROUPS] = {}, most = 0;
        for (auto& j : jewels) socket = std::max(socket, worth(price, j));
        auto value = [&](const Piece& p) { return worth(price, p.row) + socket * p.sockets; };
        for (int g : {G_AMULET, G_HELMET}) top[g] = -(i64(1) << 60);
        for (auto& p : pieces) top[p.group] = std::max(top[p.group], value(p));
        for (int k = 0; k < 4; k++) {
            const int amulet = k & 1, helmet = k >> 1;
            most = std::max(most, top[G_CHEST] + top[G_LEGS] + ask.shields * top[G_SHIELD] + (amulet ? top[G_AMULET] : 0) + (helmet ? top[G_HELMET] : 0) + (3 - amulet - helmet) * top[G_OTHER] - needs(price));
        }
        for (int g = 0; g < GROUPS; g++) { std::erase_if(kept[g], [&](const Piece* p) { return p == &none || top[g] - value(*p) > most; }); kept[g].push_back(&none); }
        std::erase_if(kept_jewels, [&](const Row* j) { return socket - worth(price, *j) > most; });
        line("prices"); for (int i = 0; i < K; i++) put(price[i]);
        line("best-pieces"); for (i64 x : top) put(x);
        line("slack"); put(most);
        return true;
    }
    Node start(bool amulet, bool helmet) const {
        Node nd; nd.gems = kept_jewels;
        nd.slots = {{0, kept[G_CHEST]}, {0, kept[G_LEGS]}};
        if (ask.shields) nd.slots.push_back({0, kept[G_SHIELD]});
        if (amulet) nd.slots.push_back({0, kept[G_AMULET]});
        if (helmet) nd.slots.push_back({0, kept[G_HELMET]});
        for (int k = 1; k <= 3 - amulet - helmet; k++) nd.slots.push_back({k, kept[G_OTHER]});
        return nd;
    }

    /// Leaves out what something else in the list beats for every rule.
    bool at_most(const Row& a, const Row& b) const { for (int i = 0; i < K; i++) if (a[i] > b[i]) return false; return true; }
    template <class T, class Beats> static void sweep(std::vector<T>& l, Beats beats) {
        std::vector<T> out;
        for (auto& x : l) if (std::none_of(out.begin(), out.end(), [&](auto& y) { return beats(y, x); })) out.push_back(x);
        std::reverse(out.begin(), out.end()); l = std::move(out);
    }
    void thin(Node& nd) const {
        for (int turn = 0; turn < 2; turn++) {
            for (auto& s : nd.slots) sweep(s.pieces, [&](const Piece* q, const Piece* p) { return (!s.rank || q->family == p->family) && p->sockets <= q->sockets && at_most(p->row, q->row); });
            sweep(nd.gems, [&](const Row* q, const Row* p) { return at_most(*p, *q); });
        }
    }

    // ---- the cases
    static bool before(const Piece* p, const Piece* q) { return q->family < 0 || (p->family >= 0 && p->family < q->family); }
    static bool fits(int r, const Piece* p, int t, const Piece* q) { return !r || !t || r == t || (r < t ? before(p, q) : before(q, p)); }
    /// The case in which slot s holds p.
    Node wear(const Node& nd, size_t s, const Piece* p) const {
        Node c; c.base = nd.base; c.free = nd.free + p->sockets; c.gems = nd.gems;
        for (int i = 0; i < K; i++) c.base[i] += p->row[i];
        for (size_t k = 0; k < nd.slots.size(); k++) {
            if (k == s) continue;
            auto& to = c.slots.emplace_back(Place{nd.slots[k].rank, {}});
            for (auto* q : nd.slots[k].pieces) if (fits(nd.slots[s].rank, p, to.rank, q)) to.pieces.push_back(q);
        }
        return c;
    }
    static bool empty(const Node& nd) { return std::any_of(nd.slots.begin(), nd.slots.end(), [](auto& s) { return s.pieces.empty(); }); }

    bool close(Node& nd) {
        cases++;
        if (Clock::now() > until) return give_up("the time ran out");
        if (empty(nd)) { text += " e"; return true; }
        if (nd.slots.empty()) return fill(nd);
        if (apply(nd, find(nd))) return true;
        size_t s;
        for (;;) {                                          // prices that close the case of one piece rule that piece out here
            s = 0; for (size_t k = 1; k < nd.slots.size(); k++) if (nd.slots[k].pieces.size() < nd.slots[s].pieces.size()) s = k;
            const size_t before = size_of(nd);
            for (auto* p : List(nd.slots[s].pieces)) {
                if (std::find(nd.slots[s].pieces.begin(), nd.slots[s].pieces.end(), p) == nd.slots[s].pieces.end()) continue;
                Node c = wear(nd, s, p); if (empty(c)) continue;
                Row price = find(c);
                if (slack(c, price) < 0 && apply(nd, price)) return true;
            }
            if (size_of(nd) * 10 > before * 9) break;
        }
        while (!nd.slots[s].pieces.empty()) {
            text += " c"; put(i64(s)); put(0);
            Node c = wear(nd, s, nd.slots[s].pieces[0]);
            if (!close(c)) return false;
            nd.slots[s].pieces.erase(nd.slots[s].pieces.begin());
        }
        text += " e";
        return true;
    }

    /// The pieces are set. Which jewels?
    bool fill(Node& nd) {
        cases++;
        if (Clock::now() > until) return give_up("the time ran out");
        int bad = -1; for (int i = 0; i < K && bad < 0; i++) if (nd.base[i] < rules[i].need) bad = i;
        if (bad < 0) return give_up("the answer is too close to the next one to tell them apart in whole numbers");
        if (!nd.free || nd.gems.empty()) { Row price{}; price[bad] = 1; return apply(nd, price); }
        std::vector<double> used; Row price = find(nd, &used);
        const auto old = nd.gems;
        if (apply(nd, price)) return true;
        size_t at = 0; double most = -1;                    // branch on the gem that the linear program splits most
        for (size_t q = 0; q < old.size(); q++) {
            double f = used[q] - std::floor(used[q] + 1e-7), v = f > 1e-6 ? 1 + std::min(f, 1 - f) : used[q] > 1e-6 ? 0.5 : 0;
            if (v > most) if (auto it = std::find(nd.gems.begin(), nd.gems.end(), old[q]); it != nd.gems.end()) most = v, at = size_t(it - nd.gems.begin());
        }
        text += " g"; put(i64(at));
        Node with = nd; with.free--; for (int i = 0; i < K; i++) with.base[i] += (*nd.gems[at])[i];
        if (!fill(with)) return false;
        nd.gems.erase(nd.gems.begin() + long(at));
        return fill(nd);
    }
};
