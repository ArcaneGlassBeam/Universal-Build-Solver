// Compares the search with a separate, exhaustive one on small random problems.
// fuzz DATA [SEED] [COUNT] [threads] [level] [seconds]
// Half the problems are solved by several threads, and the hunt runs from the start.
#include "../search.hpp"
#include "../verify.hpp"
#include <cinttypes>

using Rng = std::mt19937_64;
static int pick(Rng& r, int n) { return int(r() % uint64_t(n)); }
static bool chance(Rng& r, double p) { return double(r() >> 11) / 9007199254740992.0 < p; }

constexpr int K = 12;                                       // goal, EP, then the rules
using Vec = std::array<double, K>;
struct State { Vec v; };
using Key = std::array<int, 8>;                             // warding, insanity, magics, styles, unattuned, forced, helmet/amulet, accessories
using Set = std::map<Key, std::vector<Vec>>;

struct Too_big {};
struct Reference {
    const Engine& eng; const Ask& ask; bool real; int dims = 2;
    Units g, ep; std::vector<std::pair<int, int>> rule;     // stat (or EP), sign
    std::vector<double> least;                              // in tenths, for stats
    double extra = 0, ep_slack = 0;

    Reference(const Engine& e, const Ask& a, bool r) : eng(e), ask(a), real(r) {
        g = goal_units(eng, ask); ep = ep_units(eng);
        const double slack = ask.shields ? 6 : 5;
        if (real) for (int s = 0; s < WAR; s++) if (g.k[s] < 0) extra -= double(g.k[s]) * slack;
        for (auto [s, v] : ask.low.v) { rule.emplace_back(s, 1); least.push_back(s == EP ? v : v * 10); }
        for (auto [s, v] : ask.high.v) { rule.emplace_back(s, -1); least.push_back(s == EP ? v : -v * 10 - (real && s < WAR ? slack : 0)); }
        if (real) for (int s = 0; s < WAR; s++) ep_slack += double(ep.k[s]) * slack;      // a maximum on EP: every stat can show less
        if (std::isfinite(ask.drawback)) { rule.emplace_back(DRA, -1); least.push_back(-ask.drawback * 10); }
        dims = 2 + int(rule.size());
        if (dims > K) throw Too_big{};
    }
    static bool beats(const Vec& a, const Vec& b, int n) { for (int k = 0; k < n; k++) if (a[k] < b[k] - 1e-9) return false; return true; }
    void thin(std::vector<Vec>& v) const {
        std::sort(v.begin(), v.end(), std::greater<>());
        std::vector<Vec> keep; size_t work = 0;
        for (auto& x : v) {
            bool out = false;
            for (auto& k : keep) { work++; if (beats(k, x, dims)) { out = true; break; } }
            if (!out) keep.push_back(x);
            if (work > 60000000) throw Too_big{};
        }
        v = keep;
    }
    void thin(Set& s) const { for (auto& [k, v] : s) thin(v); }

    /// What the site's formulas give before the last step, rounding down
    Bag raw(const Worn& p) const {
        const Item& it = eng.items[p.item]; double lv = p.level;
        Bag base = eng.item_stats(it, lv), total = base;
        if (p.modifier >= 0 && p.modifier == eng.imbued) total.add(eng.modifier_stats(eng.imbued, base, lv));
        for (auto& j : p.jewels) total.add(eng.jewel(j));
        Bag ench; if (p.enchant >= 0) ench = eng.enchant_stats(p.enchant, lv);
        int gives = -1;
        if (p.modifier >= 0 && p.modifier == eng.atlantean && !(p.enchant >= 0 && eng.enchants[p.enchant].removes_atlantean)) {
            gives = POW;
            for (int s : eng.missing) if (total.get(s) + ench.get(s) == 0) { gives = s; break; }
        }
        total.add(ench);
        if (gives >= 0) { total.add(gives, eng.essence(gives, lv)); total.add(INS, 1); }
        else if (p.modifier >= 0 && p.modifier != eng.imbued && p.modifier != eng.atlantean) total.add(eng.modifier_stats(p.modifier, base, lv));
        if (p.faction >= 0) total.add(eng.faction_stats(p.faction, lv));
        return total;
    }
    /// Everything one item can be.
    Set options(int id) const {
        Set out;
        const Item& it = eng.items[id];
        if (it.min_level > eng.level) return out;
        if (it.kind == SHIELD && !ask.shields) return out;
        if (it.type != NORMAL && !ask.class_gear) return out;
        std::vector<Socketed> js; std::set<std::vector<double>> seen;
        for (int a = 0; a < int(eng.gems.size()); a++) for (int t = 0; t <= ask.tier; t++) {
            auto offer = [&](Socketed s) { Bag b = eng.jewel(s); std::vector<double> v(b.v, b.v + NS); if (seen.insert(v).second) js.push_back(s); };
            offer({a, t, -1, 5});
            for (int b = 0; b < int(eng.gems.size()); b++) for (int u = 0; u <= ask.tier; u++) offer({a, t, b, u});
        }
        size_t made = 0;
        for (int lv : eng.item_levels(it))
            for (int mod = -1; mod < int(eng.mods.size()); mod++) {
                if (mod >= 0 && std::find(it.valid.begin(), it.valid.end(), mod) == it.valid.end()) continue;
                if (mod == eng.atlantean && !ask.atlantean()) continue;
                for (int f = -1; f < int(eng.factions.size()); f++) {
                    if (f >= 0 && std::find(it.valid.begin(), it.valid.end(), 100 + f) == it.valid.end()) continue;
                    if (f >= 0 && mod >= 0 && mod != eng.atlantean) continue;            // the site only lets Atlantean have both
                    for (int e = -1; e < (it.kind == SHIELD ? 0 : int(eng.enchants.size())); e++) {
                        const int sockets = it.sockets + (mod == eng.gilded);
                        Worn p; p.item = id; p.level = lv; p.modifier = mod; p.faction = f; p.enchant = e;
                        auto go = [&](auto&& self, size_t from) -> void {
                            add(out, p); if (++made > 400000) throw Too_big{};
                            if (int(p.jewels.size()) == sockets) return;
                            for (size_t j = real && mod != eng.atlantean ? from : 0; j < js.size(); j++) { p.jewels.push_back(js[j]); self(self, j); p.jewels.pop_back(); }
                        };
                        go(go, 0);
                    }
                }
            }
        thin(out);
        return out;
    }
    void add(Set& out, const Worn& p) const {
        Bag b = real ? raw(p) : eng.slot_total(p);
        const Item& it = eng.items[p.item];
        double x[NS]; for (int s = 0; s < NS; s++) x[s] = real ? b.get(s) * 10 : double(std::llround(b.get(s) * 10));
        Key key{}; key[0] = int(std::llround(b.get(WAR) * 10)); key[1] = int(std::llround(b.get(INS) * 10));
        if (it.magic >= 0) key[2] = 1 << it.magic;
        if (it.style >= 0) key[3] = 1 << it.style;
        if (it.tmpl) key[4] = it.type == ARCANIUM ? 1 : it.type == STRENGTH ? 2 : 0;
        for (size_t k = 0; k < ask.force.size(); k++) if (ask.force[k].count(p.item)) key[5] |= 1 << k;
        Vec v{};
        for (int s = 0; s < NS; s++) if (s != WAR && s != INS) { v[0] += double(g.k[s]) * x[s]; v[1] += double(ep.k[s]) * x[s]; }
        for (size_t k = 0; k < rule.size(); k++) {
            auto [s, sign] = rule[k];
            if (s == EP) v[2 + k] = sign * v[1]; else if (s != WAR && s != INS) v[2 + k] = sign * x[s];
        }
        out[key].push_back(v);
    }
    Set join(const Set& a, const Set& b) const {
        Set out; size_t n = 0;
        for (auto& [ka, va] : a) for (auto& [kb, vb] : b) {
            n += va.size() * vb.size(); if (n > 1500000) throw Too_big{};
            Key k = ka; k[0] += kb[0]; k[1] += kb[1]; for (int i = 2; i < 6; i++) k[i] |= kb[i]; k[6] |= kb[6]; k[7] += kb[7];
            auto& to = out[k];
            for (auto& x : va) for (auto& y : vb) { Vec z; for (int i = 0; i < K; i++) z[i] = x[i] + y[i]; to.push_back(z); }
        }
        thin(out);
        return out;
    }
    static void merge(Set& a, const Set& b) { for (auto& [k, v] : b) { auto& to = a[k]; to.insert(to.end(), v.begin(), v.end()); } }

    std::map<int, Set> table;                               // per item
    void prepare(const std::vector<int>& items) { for (int i : items) table[i] = options(i); }
    /// best goal and the most EP with it, in units; nothing if no build passes
    std::optional<std::pair<double, double>> solve(const std::vector<int>& items) {
        Set acc; acc[Key{}] = {Vec{}};
        std::map<int, std::vector<int>> names; Set kind[4];
        for (int i : items) {
            const Item& it = eng.items[i];
            if (it.kind == ACC) names[it.name_id].push_back(i); else merge(kind[it.kind], table[i]);
        }
        for (auto& [name, ids] : names) {
            Set next = acc;
            for (int i : ids) for (auto& [ka, va] : acc) {
                int sub = eng.items[i].sub;
                if (ka[7] == 3 || (sub && ka[6] >> sub & 1)) continue;
                Set one = table[i], from; from[ka] = va;
                Set got; for (auto& [k, v] : one) { Key q = k; q[7] = 1; if (sub) q[6] = 1 << sub; got[q] = v; }
                merge(next, join(from, got));
            }
            thin(next); acc = next;
        }
        for (int k : {CHEST, LEGS, SHIELD}) { Set s = kind[k]; s[Key{}].push_back(Vec{}); thin(s); acc = join(acc, s); }
        std::optional<std::pair<double, double>> best;
        for (auto& [k, list] : acc) {
            if (k[5] != (1 << ask.force.size()) - 1) continue;
            int mags = ask.magics ? int(ask.magics->size()) : std::popcount(unsigned(k[2])), stys = ask.styles ? int(ask.styles->size()) : std::popcount(unsigned(k[3]));
            if (ask.magics) { unsigned own = 0; for (int x : *ask.magics) own |= 1u << x; if (unsigned(k[2]) & ~own) continue; }
            if (ask.styles) { unsigned own = 0; for (int x : *ask.styles) own |= 1u << x; if (unsigned(k[3]) & ~own) continue; }
            if (mags + stys > 2 || ((k[4] & 1) && mags) || ((k[4] & 2) && stys)) continue;
            if (k[1] - (ask.warded ? k[0] : 0) > 10 * ask.insanity) continue;
            double war = std::min(k[0], 10 * eng.cap_warding), ins = std::min(k[1], 10 * eng.cap_insanity);
            for (auto& v : list) {
                double e = v[1] + double(ep.k[WAR]) * war + double(ep.k[INS]) * ins, o = v[0] + double(g.k[WAR]) * war + double(g.k[INS]) * ins;
                bool ok = true;
                for (size_t r = 0; r < rule.size() && ok; r++) {
                    auto [s, sign] = rule[r];
                    if (s == EP) { if (real) ok = sign > 0 ? e >= double(ep_limit(ep.per, least[r], true)) - 1e-7 : e - ep_slack <= double(ep_limit(ep.per, least[r], false)) + 1e-7;
                    else { double shown = std::floor(e / ep.per * 100 + 0.5) / 100; ok = sign > 0 ? shown > least[r] : shown <= least[r]; } }
                    else ok = (s == WAR ? sign * war : s == INS ? sign * ins : v[2 + r]) >= least[r] - 1e-7;
                }
                if (ok && (!best || o > best->first + 1e-9 || (o > best->first - 1e-9 && e > best->second))) best = {o, e};
            }
        }
        if (best) best->first += extra;
        return best;
    }
};

struct Problem { std::unique_ptr<Engine> eng; Ask ask; std::vector<int> items; std::string text; };

static std::string say(const Problem& p) {
    const Engine& eng = *p.eng; const Ask& a = p.ask; std::string o = "level " + std::to_string(eng.level) + " goal";
    auto name = [](int s) { return std::string(s == EP ? "EP" : STATS[s]); }; char b[100];
    for (auto& [s, w] : a.goal) { std::snprintf(b, 100, " %s=%g", name(s).c_str(), w.value()); o += b; }
    for (auto [s, v] : a.low.v) { std::snprintf(b, 100, ", %s>=%g", name(s).c_str(), v); o += b; }
    for (auto [s, v] : a.high.v) { std::snprintf(b, 100, ", %s<=%g", name(s).c_str(), v); o += b; }
    std::snprintf(b, 100, ", drawback %g insanity %d warded %d shields %d class %d tier %d force %zu", a.drawback, a.insanity, a.warded, a.shields, a.class_gear, a.tier, a.force.size()); o += b;
    if (a.magics) o += " magics " + std::to_string(a.magics->size());
    if (a.styles) o += " styles " + std::to_string(a.styles->size());
    o += "\n     items:"; for (int i : p.items) o += " [" + eng.items[i].name + " s" + std::to_string(eng.items[i].sockets) + " v" + std::to_string(eng.items[i].valid.size()) + "]";
    o += "\n     enchants:"; for (auto& e : eng.enchants) o += " " + e.name; o += "; gems:"; for (auto& e : eng.gems) o += " " + e.name;
    return o;
}

static Problem make(const std::string& blob, uint64_t seed, int fixed_level) {
    Rng r(seed); Problem p;
    static const int levels[] = {175, 175, 175, 175, 150, 100, 73, 40, 20, 5};
    int level = fixed_level ? fixed_level : levels[pick(r, 10)];
    // One in five has Atlantean items with a negative stat, and gems that can bring it to exactly 0. The site takes it for a missing one then
    Rng z(seed ^ 0xda942042e4dd58b5ull); static const int with_negative[] = {100, 120, 140, 150, 160, 170, 175};
    const bool zeros = chance(z, 0.2); if (zeros && !fixed_level) level = with_negative[pick(z, 7)];
    p.eng = std::make_unique<Engine>(blob, level); Engine& eng = *p.eng; Ask& ask = p.ask;
    ask.low.v.clear();
    ask.shields = chance(r, 0.4); ask.class_gear = chance(r, 0.3);
    int atl = pick(r, 5);                                   // 0: warded, 1: insanity, 2: both
    if (atl < 3) { ask.warded = atl != 1; if (atl) ask.insanity = 1 + pick(r, 4); }
    if (chance(r, 0.35)) ask.drawback = chance(r, 0.5) ? INFINITY : 1 + pick(r, 12);
    bool maxima = chance(r, 0.3);
    // One in six has a lot of warding and insanity. The site stops counting at 6 and 5, so more of it can be worth nothing.
    Rng q(~seed); const bool piles = chance(q, 1 / 6.0);
    if (piles) { ask.warded = chance(q, 0.6); ask.insanity = pick(q, 9); }
    // items: anything that can be worn, more often good ones
    std::vector<int> can[4];
    for (size_t i = 0; i < eng.items.size(); i++) {
        const Item& it = eng.items[i];
        if (it.min_level > level || (it.type != NORMAL && !ask.class_gear) || (it.kind == SHIELD && !ask.shields)) continue;
        if (it.type != NORMAL && !it.tmpl && it.magic > 1 && !chance(r, 0.1)) continue;
        can[it.kind].push_back(int(i));
    }
    if (piles) for (auto& list : can) {
        std::vector<int> some;
        for (int i : list) { Bag b = eng.item_stats(eng.items[i], eng.item_levels(eng.items[i])[0]); if (b.get(WAR) > 0 || b.get(INS) > 0 || chance(q, 0.1)) some.push_back(i); }
        if (!some.empty()) list = some;
    }
    bool top = chance(r, 0.5);
    std::set<int> chosen; int counts[4] = {2 + pick(r, 6), 1 + pick(r, 3), 1 + pick(r, 3), ask.shields ? 1 + pick(r, 2) : 0};
    for (int k = 0; k < 4; k++) for (int n = 0; n < counts[k] && !can[k].empty(); n++) {
        int id = can[k][size_t(pick(r, int(can[k].size())))];
        if (top) for (int t = 0; t < 6; t++) { int o = can[k][size_t(pick(r, int(can[k].size())))]; if (eng.items[o].min_level > eng.items[id].min_level) id = o; }
        chosen.insert(id);
        if (chance(r, 0.15)) for (int o : can[k]) if (eng.items[o].name_id == eng.items[id].name_id && chance(r, 0.5)) { chosen.insert(o); break; }
    }
    p.items.assign(chosen.begin(), chosen.end());
    for (size_t i = 0; i < eng.items.size(); i++) if (!chosen.count(int(i))) ask.ban.insert(int(i));
    int most = maxima ? 1 : 2;
    for (int i : p.items) {
        Item& it = eng.items[i];
        it.sockets = std::min(it.sockets, chance(r, 0.15) ? most + 1 : most);
        std::vector<int> few; bool atl_ok = std::find(it.valid.begin(), it.valid.end(), eng.atlantean) != it.valid.end();
        std::shuffle(it.valid.begin(), it.valid.end(), r);
        for (int v : it.valid) if (int(few.size()) < 1 + pick(r, 3) && !(maxima && v == eng.gilded)) few.push_back(v);
        if (atl_ok && ask.atlantean() && chance(r, 0.7) && std::find(few.begin(), few.end(), eng.atlantean) == few.end()) few.push_back(eng.atlantean);
        it.valid = few;
    }
    // One in four: the items share their modifiers, so that exchanging those between two pieces is often possible
    if (Rng c(seed ^ 0x5bd1e995); chance(c, 0.25)) {
        std::vector<int> both; for (int i : p.items) for (int v : eng.items[i].valid) if (int(both.size()) < 3 && std::find(both.begin(), both.end(), v) == both.end()) both.push_back(v);
        const Engine whole(blob, level);
        for (int i : p.items) { auto& own = whole.items[i].valid; std::vector<int> few; for (int v : both) if (std::find(own.begin(), own.end(), v) != own.end()) few.push_back(v); eng.items[i].valid = few; }
    }
    std::shuffle(eng.enchants.begin(), eng.enchants.end(), r); 
    if (piles) std::stable_partition(eng.enchants.begin(), eng.enchants.end(), [](const Enchant& e) { return e.warding > 0; });
    eng.enchants.resize(size_t(piles + pick(r, 4)));
    std::shuffle(eng.gems.begin(), eng.gems.end(), r); eng.gems.resize(size_t(1 + pick(r, maxima ? 2 : 3)));
    ask.tier = maxima ? pick(r, 2) : ask.atlantean() && level < 50 ? pick(r, 2) : 5;
    if (!maxima && ask.tier == 5 && chance(r, 0.3)) ask.tier = 3;
    if (ask.tier > 1) for (auto& t : {0}) (void)t;
    if (ask.class_gear) {
        auto some = [&](size_t n, int most_) { std::vector<int> v; for (int k = 0, c = pick(r, most_ + 1); k < c; k++) { int x = pick(r, std::min<int>(int(n), 4)); if (std::find(v.begin(), v.end(), x) == v.end()) v.push_back(x); } return v; };
        if (chance(r, 0.3)) ask.magics = some(eng.magics.size(), 1);
        if (chance(r, 0.3)) ask.styles = some(eng.styles.size(), 1);
        if (chance(z, 0.25) && level >= 20) {               // two of one kind: no room for one of the other. No class can have two at level 5
            const bool which = chance(z, 0.5); const int one = pick(z, 4);
            (which ? ask.magics : ask.styles) = std::vector<int>{one, (one + 1 + pick(z, 3)) % 4}; (which ? ask.styles : ask.magics).reset();
        }
    }
    if (chance(r, 0.15)) { int id = p.items[size_t(pick(r, int(p.items.size())))]; std::set<int> s; for (int i : p.items) if (eng.items[i].name_id == eng.items[id].name_id) s.insert(i); ask.force.push_back(s); }
    int zero = -1;                                          // the stat that can be brought to 0
    if (zeros) {
        const Engine whole(blob, level); std::vector<int> can_;
        for (int i = 0; i < int(whole.items.size()); i++) {
            const Item& it = whole.items[i]; if (it.min_level > level || (it.type != NORMAL && !chance(z, 0.3)) || !it.sockets || std::find(it.valid.begin(), it.valid.end(), whole.atlantean) == it.valid.end()) continue;
            Bag b = whole.item_stats(it, whole.item_levels(it)[0]); for (int s : whole.missing) if (b.get(s) < 0) { can_.push_back(i); break; }
        }
        std::shuffle(can_.begin(), can_.end(), z);
        if (p.items.size() > 2) p.items.resize(2);
        std::vector<std::array<int, 3>> triples;
        for (int n = 0; n < 1 + pick(z, 2) && n < int(can_.size()); n++) {
            const int i = can_[size_t(n)]; const Item& it = whole.items[i]; Bag b = whole.item_stats(it, whole.item_levels(it)[0]);
            if (std::find(p.items.begin(), p.items.end(), i) == p.items.end()) p.items.push_back(i);
            eng.items[i].sockets = std::min(it.sockets, 2); eng.items[i].valid = {eng.atlantean}; if (chance(z, 0.3)) eng.items[i].valid.push_back(it.valid[size_t(pick(z, int(it.valid.size())))]);
            for (int s : whole.missing) if (b.get(s) < 0) for (int g = 0; g < int(whole.gems.size()); g++) for (int h = g; h < int(whole.gems.size()); h++) for (int t = 0; t < 6; t++) for (int u = 0; u < 6; u++) {
                const double x = whole.jewel({g, t, h, u}).get(s); if (!(x > 0)) continue;
                for (int k = 0; k < int(whole.gems.size()); k++) {                       // with a second jewel, so that Atlantean does give this stat
                    Worn w; w.item = i; w.level = whole.item_levels(it)[0]; w.modifier = whole.atlantean; w.jewels = {{g, t, h, u}, {k, 5, k, 5}};
                    if (b.get(s) + x + whole.jewel(w.jewels[1]).get(s) == 0 && whole.slot_total(w).get(s) > 0) { triples.push_back({g, h, k}); zero = s; }
                }
            }
            if (it.type != NORMAL) ask.class_gear = true;
        }
        ask.ban.clear(); for (size_t i = 0; i < eng.items.size(); i++) if (std::find(p.items.begin(), p.items.end(), int(i)) == p.items.end()) ask.ban.insert(int(i));
        ask.insanity = std::max(ask.insanity, 1 + pick(z, 3)); ask.magics.reset(); ask.styles.reset();
        if (!triples.empty()) { auto some = triples[size_t(pick(z, int(triples.size())))]; std::set<int> few(some.begin(), some.end()); eng.gems.clear(); for (int g : few) eng.gems.push_back(whole.gems[size_t(g)]); }
        if (!maxima) ask.tier = 5;
        if (eng.enchants.size() > 1) eng.enchants.resize(1);
    }
    static const int goals[] = {POW, POW, DEF, DEX, SIZ, RNG, HAS, EP, EP, REG, RES, PIE};
    ask.goal = {{goals[pick(r, 12)], {1, 1}}};
    if (piles && chance(q, 0.6)) ask.goal = {{EP, {1, 1}}};
    if (chance(r, 0.3)) { int s = goals[pick(r, 12)]; if (s != ask.goal[0].first) ask.goal.push_back({s, {chance(r, maxima ? 0.4 : 0) ? -1 - pick(r, 3) : 1 + pick(r, 20), i64(1) << pick(r, 4)}}); }
    if (zero >= 0 && chance(z, 0.5)) { ask.goal[0] = {zero, {1, 1}}; if (ask.goal.size() > 1 && ask.goal[1].first == zero) ask.goal.pop_back(); }
    return p;
}

/// Rules close to what a random build has, so that some are tight
static void add_rules(Problem& p, uint64_t seed) {
    Rng r(seed ^ 0x9e3779b97f4a7c15ull); const Engine& eng = *p.eng; Ask& ask = p.ask;
    Slots b; int acc = 0; bool maxima = ask.tier < 2;
    std::vector<int> order = p.items; std::shuffle(order.begin(), order.end(), r);
    for (int i : order) {
        const Item& it = eng.items[i]; int at = it.kind == ACC ? (acc < 3 ? acc++ : -1) : it.kind + 2;
        if (at < 0) continue;
        Worn& w = b[size_t(at)]; w.item = i; w.level = eng.item_levels(it)[0];
        if (!eng.enchants.empty() && it.kind != SHIELD) w.enchant = pick(r, int(eng.enchants.size()));
        for (int v : it.valid) { if (v >= 100) w.faction = v - 100; else if (v != eng.atlantean || ask.atlantean()) w.modifier = v; if (chance(r, 0.6)) break; }
        if (w.modifier >= 0 && w.modifier != eng.atlantean) w.faction = -1;
        for (int k = 0; k < it.sockets; k++) w.jewels.push_back({pick(r, int(eng.gems.size())), ask.tier, pick(r, int(eng.gems.size())), ask.tier});
    }
    Totals t = eng.total(b, {});
    int n = pick(r, 4);
    for (int k = 0; k < n; k++) {
        int s = pick(r, 10); if (s == 9) s = EP; double v = s == EP ? t.ep : t.tenths[s] / 10.0;
        if (v <= 0) continue;
        v = std::floor(v * (0.6 + 0.5 * double(pick(r, 1000)) / 1000) * (chance(r, 0.5) ? 10 : 1)) / 1; if (v > (s == EP ? t.ep : t.tenths[s] / 10.0) * 2) v /= 10;
        if (v > 0) ask.low.set(s, v);
    }
    if (maxima) for (int k = 0; k < 1 + pick(r, 2); k++) {
        int s = pick(r, 10); if (s == 9) s = EP; double v = s == EP ? t.ep : t.tenths[s] / 10.0;
        if (v > 0 && !ask.low.find(s)) ask.high.set(s, std::floor(v * (0.5 + 0.6 * double(pick(r, 1000)) / 1000) * 10) / 10);
    }
}

/// Drops items, enchants and gems while the search and the reference still disagree, then shows both builds.
static void shrink(Problem p, bool real) {
    auto differ = [&](Problem& q) {
        if (real) {
            Reference ref(*q.eng, q.ask, true); ref.prepare(q.items); auto want = ref.solve(q.items); auto got = ceiling(*q.eng, q.ask, 1, 30);
            return got.has_value() != want.has_value() || (want && std::fabs(*got * ref.g.per - want->first) > 2e-5 + std::fabs(want->first) * 1e-6);
        }
        Reference ref(*q.eng, q.ask, false); ref.prepare(q.items); auto want = ref.solve(q.items);
        Answer a = best_build(*q.eng, q.ask, 30, 1, [](const std::string&) {});
        if (a.found != want.has_value()) return true;
        if (!want) return false;
        Totals t = q.eng->total(a.build, kit_for(*q.eng, q.ask, a.build).points);
        return std::fabs(double(in_units(ref.g, t)) - want->first) > 1e-6 || std::fabs(double(in_units(ref.ep, t)) - want->second) > 1e-6;
    };
    auto copy = [&] { Problem q; q.eng = std::make_unique<Engine>(*p.eng); q.ask = p.ask; q.items = p.items; return q; };
    for (bool again = true; again;) {
        again = false;
        for (size_t k = 0; k < p.items.size(); k++) { Problem q = copy(); q.ask.ban.insert(q.items[k]); q.items.erase(q.items.begin() + long(k)); if (!q.items.empty() && differ(q)) { Problem old = std::move(p); p = std::move(q); again = true; break; } }
        for (size_t k = 0; k < p.eng->enchants.size(); k++) { Problem q = copy(); q.eng->enchants.erase(q.eng->enchants.begin() + long(k)); if (differ(q)) { Problem old = std::move(p); p = std::move(q); again = true; break; } }
        for (size_t k = 0; k < p.eng->gems.size(); k++) { Problem q = copy(); q.eng->gems.erase(q.eng->gems.begin() + long(k)); if (!q.eng->gems.empty() && differ(q)) { Problem old = std::move(p); p = std::move(q); again = true; break; } }
        const auto all_items = p.items; for (int i : all_items) for (size_t k = 0; k < p.eng->items[i].valid.size(); k++) { Problem q = copy(); auto& v = q.eng->items[i].valid; v.erase(v.begin() + long(k)); if (differ(q)) { Problem old = std::move(p); p = std::move(q); again = true; break; } }
        for (int side = 0; side < 2; side++) for (size_t k = 0; k < (side ? p.ask.high : p.ask.low).v.size(); k++) { Problem q = copy(); auto& v = (side ? q.ask.high : q.ask.low).v; v.erase(v.begin() + long(k)); if (differ(q)) { Problem old = std::move(p); p = std::move(q); again = true; break; } }
    }
    std::printf("SMALLEST: %s\n", say(p).c_str());
    const Engine& eng = *p.eng;
    for (int i : p.items) for (int lv : eng.item_levels(eng.items[i])) {
        std::printf("   %s L%d sockets %d:", eng.items[i].name.c_str(), lv, eng.items[i].sockets);
        Bag b = eng.item_stats(eng.items[i], lv); for (int s = 0; s < NS; s++) if (b.get(s) != 0) std::printf(" %s %.3f", STATS[s], b.get(s));
        for (int v : eng.items[i].valid) std::printf(" [%s]", v >= 100 ? eng.factions[v - 100].name.c_str() : eng.mods[v].name.c_str());
        std::puts("");
    }
    if (real) { Reference ref(eng, p.ask, true); ref.prepare(p.items); auto want = ref.solve(p.items); auto got = ceiling(eng, p.ask, 1, 30); std::printf("   ceiling %.7f should be %.7f\n", got.value_or(NAN), want ? want->first / ref.g.per : NAN); return; }
    Reference ref(eng, p.ask, false); ref.prepare(p.items); auto want = ref.solve(p.items);
    Answer a = best_build(eng, p.ask, 30, 1, [](const std::string&) {});
    if (want) std::printf("   should be %.4f EP %.4f\n", want->first / ref.g.per, want->second / ref.ep.per); else std::puts("   should be impossible");
    if (!a.found) std::puts("   found none");
    for (auto& w : a.build) if (w) {
        std::printf("   got %s L%d ench %d mod %d fac %d:", eng.items[w.item].name.c_str(), w.level, w.enchant, w.modifier, w.faction);
        for (auto& j : w.jewels) std::printf(" (%d t%d + %d t%d)", j.gem, j.tier, j.fused, j.fused_tier);
        Bag b = eng.slot_total(w); for (int s = 0; s < NS; s++) if (b.get(s) != 0) std::printf(" %s %.1f", STATS[s], b.get(s)); std::puts("");
    }
}

int main(int argc, char** argv) {
    if (argc < 2) { std::puts("fuzz DATA [SEED] [COUNT] [threads] [level] [seconds]"); return 2; }
    argv++; argc--;
    uint64_t seed = argc > 1 ? strtoull(argv[1], nullptr, 10) : 1; int count = argc > 2 ? atoi(argv[2]) : 1000000, threads = argc > 3 ? atoi(argv[3]) : int(std::thread::hardware_concurrency()), level = argc > 4 ? atoi(argv[4]) : 0;
    double limit = argc > 5 ? atof(argv[5]) : 50;
    std::string blob = read_file(argv[0]);
    Search::Hunt::wait = 0;
    const bool tiny = std::getenv("TINY");                  // reaches the parts of the search that are meant for large problems. Then it may give up without a proof
    if (tiny) { Rng r(seed); Search::wide_limit = size_t(pick(r, 40)); Search::first_look = size_t(1 + pick(r, 4)); Search::most_listed = 1 + pick(r, 6); Search::most_ways = 1 + (chance(r, 0.5) ? pick(r, 12) : pick(r, 300)); Search::most_steps[0] = 1 + pick(r, 60); Search::most_steps[1] = Search::most_steps[0] + pick(r, 600); }
    if (const char* only = std::getenv("ONLY")) { count = atoi(only) + 1; threads = 1; }
    std::atomic<int> next{std::getenv("ONLY") ? atoi(std::getenv("ONLY")) : 0}, same{0}, impossible{0}, big{0}, wrong{0}, picky{0}, maxi{0}, late{0}; std::mutex out; auto t0 = Clock::now();
    auto work = [&] {
        for (int k; (k = next++) < count && std::chrono::duration<double>(Clock::now() - t0).count() < limit;) {
            uint64_t at = seed * 1000003 + uint64_t(k);
            Problem p = make(blob, at, level); add_rules(p, at);
            const Engine& eng = *p.eng;
            try {
                for (int real = 0; real < 2; real++) {
                    Reference ref(eng, p.ask, real); ref.prepare(p.items); auto want = ref.solve(p.items);
                    std::string bad; char b[300]; bool slow = false;       // slow: out of time, so no proof, but what it does claim must hold
                    if (!real) {
                        const auto began = Clock::now();
                        Answer a = best_build(eng, p.ask, 30, k % 2 ? 1 : 3, [](const std::string&) {});
                        slow = !(a.proven && (a.tie_proven || !want)) && (tiny || Clock::now() - began > std::chrono::seconds(30));
                        if (slow) {
                            if (want && a.bound * ref.g.per < want->first - 1e-6) bad = "bound too low";
                            else if (a.found && (!want || !check(eng, p.ask, a.build).empty())) bad = "breaks a rule";
                        } else if (a.found != want.has_value()) bad = want ? "missed every build" : "found a build where there is none";
                        else if (!a.proven || (want && !a.tie_proven)) { bad = "not proven"; char q[200]; std::snprintf(q, sizeof q, " (goal %d tie %d, value %.4f bound %.4f, best %.4f)", a.proven, a.tie_proven, a.goal, a.bound, want ? want->first / ref.g.per : NAN); bad += q; }
                        else if (want) {
                            Kit kit = kit_for(eng, p.ask, a.build); Totals t = eng.total(a.build, kit.points);
                            double got = double(in_units(ref.g, t)), e = double(in_units(ref.ep, t));
                            if (!check(eng, p.ask, a.build).empty()) bad = "breaks a rule: " + check(eng, p.ask, a.build)[0];
                            else if (std::fabs(got - want->first) > 1e-6 || std::fabs(e - want->second) > 1e-6) { std::snprintf(b, sizeof b, "goal %.4f EP %.4f, should be %.4f EP %.4f", got / ref.g.per, e / ref.ep.per, want->first / ref.g.per, want->second / ref.ep.per); bad = b; }
                        }
                        if (want && !slow && bad.empty()) {                              // the same when the goal goes up in the middle of a set of pieces, as another thread can make it do
                            const auto end = Clock::now() + std::chrono::seconds(30);
                            Search::Row same; same.b = i64(std::llround(want->first)); std::copy(ref.g.k, ref.g.k + NS, same.a);
                            for (int tie = 0; tie < 2 && bad.empty(); tie++) {
                                const double best = tie ? want->second : want->first;
                                Search s(eng, p.ask, false, 1, end, tie ? ref.ep : ref.g, tie ? std::vector<Search::Row>{same} : std::vector<Search::Row>{}); s.rival = best; s.solve();
                                if (s.proven() ? !s.found || std::fabs(s.value - best) > 1e-6 : !tiny && Clock::now() < end) { std::snprintf(b, sizeof b, "with a rival: %s %.1f, should be %.1f", tie ? "EP" : "goal", s.found ? s.value : NAN, best); bad = b; }
                            }
                        }
                        if (!want) impossible++;
                        if (p.ask.atlantean()) picky++;
                        if (!p.ask.high.v.empty()) maxi++;
                    } else {
                        auto got = ceiling(eng, p.ask, 1, 30, &slow);
                        if (slow) { if (want && *got * ref.g.per < want->first - 2e-5 - std::fabs(want->first) * 1e-6) bad = "ceiling too low"; }
                        else if (got.has_value() != want.has_value()) bad = want ? "ceiling says impossible" : "ceiling where there is none";
                        else if (want && std::fabs(*got * ref.g.per - want->first) > 2e-5 + std::fabs(want->first) * 1e-6) { std::snprintf(b, sizeof b, "ceiling %.7f, should be %.7f", *got, want->first / ref.g.per); bad = b; }
                    }
                    if (bad.empty()) (slow ? late : same)++;
                    else { wrong++; std::lock_guard l(out); std::printf("%" PRIu64 " #%d %s: %s\n     %s\n", seed, k, real ? "CEILING" : "BUILD", bad.c_str(), say(p).c_str()); if (std::getenv("ONLY")) { Problem q; q.eng = std::make_unique<Engine>(*p.eng); q.ask = p.ask; q.items = p.items; shrink(std::move(q), real); } std::fflush(stdout); }
                }
            } catch (Too_big&) { big++; }
        }
    };
    std::vector<std::thread> pool; for (int t = 1; t < threads; t++) pool.emplace_back(work);
    work(); for (auto& t : pool) t.join();
    std::printf("%d of %d tried; %d answers right, %d WRONG; %d impossible, %d too big to check; %d with Atlantean, %d with a maximum, %d out of time; %.0f s; unsure %ld refused %ld\n", std::min(next.load(), count), count, same.load(), wrong.load(), impossible.load(), big.load(), picky.load(), maxi.load(),
                late.load(), std::chrono::duration<double>(Clock::now() - t0).count(), stats.unsure.load(), stats.refused.load());
    return wrong > 0;
}
