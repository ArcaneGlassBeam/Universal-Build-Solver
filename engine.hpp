// The site's data file and stat formulas, ported from Engine in ao_bounty_solver.py.
// Every sum is done in the same order as there, so the floating point noise is the same too.
// Build with -ffp-contract=off: fused multiply-add would change that noise.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <string_view>
#include <vector>
#include <zlib.h>

using i64 = long long;
using u64 = uint64_t;

constexpr int NS = 12;
enum Stat { POW, DEF, DEX, SIZ, RNG, HAS, RES, REG, PIE, WAR, INS, DRA };
inline const char* const STATS[NS] = {"Power", "Defense", "Dexterity", "Size", "Range", "Haste",
                                      "Resistance", "Regeneration", "Pierce", "Warding", "Insanity", "Drawback"};
constexpr bool is_flat(int s) { return s >= WAR; }          // these don't grow with level or tier

[[noreturn]] inline void die(const char* fmt, ...) {
    va_list ap; va_start(ap, fmt);
    std::fflush(stdout);
    std::vfprintf(stderr, fmt, ap); std::fputc('\n', stderr);
    va_end(ap);
    std::exit(1);
}

inline int stat_id(std::string_view s) {
    for (int k = 0; k < NS; k++) if (s == STATS[k]) return k;
    return -1;
}

inline double floor1(double x) { return std::floor(x * 10) / 10; }

// ------------------------------------------------------------------ JSON, just enough of it
struct JsonField;
struct Json {
    enum Type { Null, Bool, Num, Str, Arr, Obj } type = Null;
    double num = 0;
    std::string str;                                        // text; for a number, as it was written
    std::vector<Json> arr;
    std::vector<JsonField> obj;                             // keeps the file's order, which matters

    inline const Json* find(std::string_view key) const;
    const Json& operator[](std::string_view key) const {
        if (auto* p = find(key)) return *p;
        die("The site changed its data format, so this solver needs an update. (missing: %.*s)", int(key.size()), key.data());
    }
    inline bool truthy() const;
};
struct JsonField { std::string name; Json value; };

inline const Json* Json::find(std::string_view key) const {
    for (auto& [k, v] : obj) if (k == key) return &v;
    return nullptr;
}
inline bool Json::truthy() const {
    return type == Bool || type == Num ? num != 0 : type == Str ? !str.empty() : type == Arr ? !arr.empty() : !obj.empty();
}

struct JsonReader {
    const char *p, *end;
    explicit JsonReader(std::string_view s) : p(s.data()), end(s.data() + s.size()) {}
    void space() { while (p < end && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t')) p++; }
    [[noreturn]] void bad() { die("Could not read the JSON data."); }
    char peek() { space(); if (p >= end) bad(); return *p; }
    void expect(char c) { if (peek() != c) bad(); p++; }

    std::string text() {
        expect('"');
        std::string out;
        while (p < end && *p != '"') {
            if (*p != '\\') { out += *p++; continue; }
            if (++p >= end) bad();
            char c = *p++;
            if (c == 'u') {
                if (end - p < 4) bad();
                unsigned v = unsigned(std::strtoul(std::string(p, 4).c_str(), nullptr, 16)); p += 4;
                if (v < 0x80) out += char(v);
                else if (v < 0x800) { out += char(0xC0 | v >> 6); out += char(0x80 | (v & 63)); }
                else { out += char(0xE0 | v >> 12); out += char(0x80 | (v >> 6 & 63)); out += char(0x80 | (v & 63)); }
            } else out += c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'b' ? '\b' : c == 'f' ? '\f' : c;
        }
        if (p >= end) bad();
        p++;
        return out;
    }
    Json value() {
        Json v;
        char c = peek();
        if (c == '{') {
            v.type = Json::Obj; p++;
            if (peek() == '}') { p++; return v; }
            for (;;) {
                space(); std::string key = text(); expect(':');
                v.obj.emplace_back(std::move(key), value());
                if (peek() == ',') { p++; continue; }
                expect('}'); return v;
            }
        }
        if (c == '[') {
            v.type = Json::Arr; p++;
            if (peek() == ']') { p++; return v; }
            for (;;) {
                v.arr.push_back(value());
                if (peek() == ',') { p++; continue; }
                expect(']'); return v;
            }
        }
        if (c == '"') { v.type = Json::Str; v.str = text(); return v; }
        auto word = [&](const char* w, Json::Type t, double n) {
            size_t len = std::strlen(w);
            if (size_t(end - p) < len || std::memcmp(p, w, len)) bad();
            p += len; v.type = t; v.num = n;
        };
        if (c == 't') word("true", Json::Bool, 1);
        else if (c == 'f') word("false", Json::Bool, 0);
        else if (c == 'n') word("null", Json::Null, 0);
        else {
            const char* q = p;
            while (p < end && *p && std::strchr("+-0123456789.eE", *p)) p++;
            if (p == q) bad();
            v.type = Json::Num; v.str.assign(q, p); v.num = std::strtod(v.str.c_str(), nullptr);
        }
        return v;
    }
};

// ------------------------------------------------------------------ exact fractions, for goal weights
struct Frac {
    i64 n = 0, d = 1;
    static Frac make(__int128 a, __int128 b) {
        if (b < 0) a = -a, b = -b;
        __int128 x = a < 0 ? -a : a, y = b;
        while (y) { __int128 t = x % y; x = y; y = t; }
        if (x > 1) a /= x, b /= x;
        return {i64(a), i64(b)};
    }
    Frac operator*(Frac o) const { return make(__int128(n) * o.n, __int128(d) * o.d); }
    Frac operator+(Frac o) const { return make(__int128(n) * o.d + __int128(o.n) * d, __int128(d) * o.d); }
    Frac operator-() const { return {-n, d}; }
    Frac inverse() const { return make(d, n); }
    double value() const { return double(n) / double(d); }

    /// Reads "2", "-0.125", "1e-2" or "1/3".
    static bool parse(std::string_view s, Frac& out) {
        auto one = [](std::string_view t, Frac& f) {
            size_t i = 0; bool neg = false, any = false;
            if (i < t.size() && (t[i] == '+' || t[i] == '-')) neg = t[i++] == '-';
            __int128 n = 0; int scale = 0; bool dot = false;
            for (; i < t.size(); i++) {
                if (t[i] == '.' && !dot) { dot = true; continue; }
                if (t[i] < '0' || t[i] > '9') break;
                n = n * 10 + (t[i] - '0'); any = true; scale += dot;
                if (n > __int128(1) << 60) return false;
            }
            if (!any) return false;
            if (i < t.size() && (t[i] == 'e' || t[i] == 'E')) {
                std::string rest(t.substr(i + 1)); char* stop;
                if (rest.empty()) return false;
                long e = std::strtol(rest.c_str(), &stop, 10);
                if (*stop || e < -12 || e > 12) return false;
                scale -= int(e); i = t.size();
            }
            if (i != t.size() || scale > 15 || scale < -15) return false;
            __int128 d = 1;
            for (; scale > 0; scale--) d *= 10;
            for (; scale < 0; scale++) n *= 10;
            f = make(neg ? -n : n, d);
            return true;
        };
        size_t cut = s.find('/');
        if (cut == s.npos) return one(s, out);
        Frac a, b;
        if (!one(s.substr(0, cut), a) || !one(s.substr(cut + 1), b) || a.d != 1 || b.d != 1 || !b.n) return false;
        out = make(a.n, b.n);
        return true;
    }
};

// ------------------------------------------------------------------ stats, in the order they were added
struct Bag {
    double v[NS] = {};
    uint8_t order[NS] = {};
    int n = 0;
    uint16_t has = 0;
    double get(int s) const { return v[s]; }
    void set(int s, double x) {
        if (!(has >> s & 1)) { has |= uint16_t(1 << s); order[n++] = uint8_t(s); }
        v[s] = x;
    }
    void add(int s, double x) { set(s, v[s] + x); }
    void add(const Bag& o) { for (int i = 0; i < o.n; i++) add(o.order[i], o.v[o.order[i]]); }
};

using StatList = std::vector<std::pair<int, double>>;
enum Kind { ACC, CHEST, LEGS, SHIELD };
enum StatType { NORMAL, ARCANIUM, STRENGTH, SPIRIT };
enum Sub { NO_SUB, AMULET, HELMET };

struct Item {
    std::string name, base, sub_name;                       // base: baseName if there is one, else the name
    bool has_base = false, tmpl = false, imbue = false, bonus = false;
    int share = 0, type = NORMAL, kind = ACC, sub = NO_SUB, sockets = 0;
    double min_level = 0, max_level = 0;
    std::vector<int> valid;                                 // modifiers 0.., factions 100..
    StatList stats, flat, imbue_weights;
    double imbue_slot = 0, bonus_weight = 0, bonus_mult = 0;
    int bonus_stat = 0, magic = -1, style = -1;
    int name_id = 0;                                        // the same for items that count as duplicates
};
struct Enchant { std::string name; int share = 0; StatList stats; double warding = 0; bool removes_atlantean = false; };
struct Modifier { std::string name; int share = 0; StatList gives; double cap = 1e9; };      // cap: item level where it stops growing
struct Gem { std::string name; int share = 0; StatList parts; double drawback = 0; };   // parts: value at size 1, tier factor 1
struct Named { std::string id; int share = 0; };
struct Awakening { std::string name; bool second_magic, second_style, no_magic, no_melee; };

struct Socketed { int gem = 0, tier = 5, fused = -1, fused_tier = 5; };
struct Worn {
    int item = -1, level = 0, enchant = -1, modifier = -1, faction = -1;
    std::vector<Socketed> jewels;
    explicit operator bool() const { return item >= 0; }
};
using Slots = std::array<Worn, 6>;                          // 3 accessories, chest, legs, shield
using Points = std::array<int, 4>;                          // Magic, Strength, Weapons, Spirit

struct Totals { int tenths[NS] = {}; bool has[NS] = {}; double ep = 0; };              // tenths: what the site shows, x 10

class Engine {
public:
    int level, max_level, points_per_level;
    std::string version;
    std::vector<Item> items;
    std::vector<Enchant> enchants;
    std::vector<Modifier> mods, factions;
    std::vector<Gem> gems;
    std::vector<Named> magics, styles;
    std::vector<Awakening> awakenings;
    std::vector<std::string> tiers;
    std::vector<int> missing;                               // the order Atlantean looks for a missing stat
    int atlantean = -1, imbued = -1, gilded = -1;
    int cap_warding, cap_insanity;
    Frac ep_exact[NS];
    double ep_weight[NS];

    Engine(const std::string& blob, int player_level) : level(player_level) { load(blob); }

    // ---- item stats
    std::vector<int> item_levels(const Item& it) const {
        int lowest = int(it.min_level);
        if (lowest > level) return {};
        int own = level >= 10 ? level / 10 * 10 : 1;
        int cap = int(std::min(it.max_level ? it.max_level : double(level), double(own)));
        std::set<int> out{lowest};
        for (int v = (lowest + 9) / 10 * 10; v <= cap; v += 10) out.insert(v);
        return {out.rbegin(), out.rend()};
    }
    Bag item_stats(const Item& it, double lv, double spirit = 1.0) const {
        Bag o;
        for (auto [s, v] : it.stats) o.set(s, scale[s] * v * lv);
        if (it.bonus) o.set(it.bonus_stat, scale[it.bonus_stat] * it.bonus_weight * it.bonus_mult * lv + o.get(it.bonus_stat));
        if (it.imbue)
            for (auto [s, w] : it.imbue_weights) {
                double f = s == POW ? imb_power : s == DEF ? imb_defense : imb_sub;
                o.set(s, o.get(s) + w * lv * scale[s] * imb_mult * f * it.imbue_slot);
            }
        if ((o.has >> POW & 1) && it.tmpl) o.v[POW] *= unattuned;
        for (auto [s, v] : it.flat) o.set(s, o.get(s) + v);
        if (it.type == SPIRIT) for (int i = 0; i < o.n; i++) o.v[o.order[i]] *= spirit;
        return o;
    }
    Bag enchant_stats(int e, double lv) const {
        Bag o;
        for (auto [s, v] : enchants[e].stats) o.set(s, v * lv);
        if (enchants[e].warding) o.set(WAR, enchants[e].warding);
        return o;
    }
    Bag modifier_stats(int mod, const Bag& base, double lv) const {
        if (mod != imbued) return given(mods[mod].gives, std::min(lv, mods[mod].cap));
        Bag o; int n = 0;
        for (int s : imbued_order) n += base.get(s) > 0;
        double boost = std::min(n, imb_cap) * imb_slope + imb_start;
        for (int s : imbued_order) {
            if (!(base.get(s) > 0)) continue;
            double kind = s == POW ? 1 : s == DEF ? imb_def_mult : sub_mult;
            double v = gscale[s] * (standard * lv / n * boost) * kind;
            if (v) o.set(s, v);
        }
        return o;
    }
    Bag faction_stats(int f, double lv) const { return given(factions[f].gives, std::min(lv, factions[f].cap)); }
    double essence(int s, double lv) const {
        double v = atl_factor * gscale[s] * std::min(lv, mods[atlantean].cap);
        return s == DEF ? v * atl_def1 * atl_def2 : s == POW ? v : v * atl_sub;
    }

    // ---- jewels. Fusing takes the better of 60% of a gem, or (gem + bonus) / 2, for each half.
    Bag jewel(const Socketed& j) const {
        double size = (level > 1 ? level : max_level) / jewel_level;
        auto part = [&](int g, int t) {
            Bag o; double f = (t + 1) / jewel_tier;
            for (auto [s, v] : gems[g].parts) o.set(s, v * size * f);
            return o;
        };
        Bag own = part(j.gem, j.tier), out;
        double draw = gems[j.gem].drawback;                 // drawback ignores tier
        if (j.fused < 0) {
            for (int i = 0; i < own.n; i++) out.set(own.order[i], floor1(own.v[own.order[i]]));
        } else {
            Bag other = part(j.fused, j.fused_tier);
            draw = (draw + gems[j.fused].drawback) * fuse_drawback;
            for (const Bag* half : {&own, &other})
                for (int i = 0; i < half->n; i++) {
                    int s = half->order[i]; double v = half->v[s];
                    double bonus = s == POW ? fuse_power : s == DEF ? fuse_defense : fuse_sub;
                    double main = v * fuse_main;
                    out.add(s, v + bonus > main * 2 ? (v + bonus) * 0.5 : main);
                }
            for (int i = 0; i < out.n; i++) out.v[out.order[i]] = floor1(out.v[out.order[i]]);
        }
        if (draw) out.set(DRA, std::round(draw * 10) / 10);
        return out;
    }

    // ---- one slot, rounded down to 0.1 exactly like the site does
    Bag slot_total(const Worn& p, double spirit = 1.0) const {
        const Item& it = items[p.item];
        double lv = p.level;
        Bag base = item_stats(it, lv, spirit), total = base;
        if (p.modifier >= 0 && p.modifier == imbued) total.add(modifier_stats(imbued, base, lv));
        for (auto& j : p.jewels) total.add(jewel(j));
        Bag ench;
        if (p.enchant >= 0) ench = enchant_stats(p.enchant, lv);
        int gives = -1;
        if (p.modifier >= 0 && p.modifier == atlantean && !(p.enchant >= 0 && enchants[p.enchant].removes_atlantean)) {
            gives = POW;
            for (int s : missing) if (total.get(s) + ench.get(s) == 0) { gives = s; break; }
        }
        total.add(ench);
        if (gives >= 0) {
            total.add(gives, essence(gives, lv)); total.add(INS, 1);
        } else if (p.modifier >= 0 && p.modifier != imbued && p.modifier != atlantean)
            total.add(modifier_stats(p.modifier, base, lv));
        if (p.faction >= 0) total.add(faction_stats(p.faction, lv));
        for (int i = 0; i < total.n; i++) total.v[total.order[i]] = floor1(total.v[total.order[i]]);
        return total;
    }
    Totals total(const Slots& pieces, const Points& points = {}) const {
        Bag sum; double spirit = spirit_scale(points);
        for (auto& p : pieces) if (p) sum.add(slot_total(p, spirit));
        Totals t;
        double acc = 0, err = 0;                            // Python's sum() keeps track of the rounding error, so do the same
        for (int i = 0; i < sum.n; i++) {
            int s = sum.order[i];
            char text[64]; std::snprintf(text, sizeof text, "%.8f", sum.v[s] * 10);
            int k = int(std::floor(std::strtod(text, nullptr)));
            if (s == WAR) k = std::min(k, 10 * cap_warding);
            if (s == INS) k = std::min(k, 10 * cap_insanity);
            t.tenths[s] = k; t.has[s] = true;
            double x = k / 10.0 * ep_weight[s], next = acc + x;
            err += std::fabs(acc) >= std::fabs(x) ? (acc - next) + x : (x - next) + acc;
            acc = next;
        }
        t.ep = std::floor((acc + err) * 100 + 0.5) / 100;
        return t;
    }

    // ---- class rules. Shares are of the points SPENT.
    std::string class_of(const Points& pts) const {
        int spent = pts[0] + pts[1] + pts[2] + pts[3];
        if (!spent) return "No build";
        double mag = double(pts[0]) / spent, stg = double(pts[1]) / spent, wpn = double(pts[2]) / spent, spi = double(pts[3]) / spent;
        auto mid = [&](double x) { return savant_lo <= x && x < savant_hi; };
        if (mid(mag) && mid(stg) && mid(wpn) && mid(spi)) return "Savant";
        struct Two { double a, b; const char* name; };
        const Two both[] = {{spi, mag, "Paladin"}, {spi, stg, "Juggernaut"}, {spi, wpn, "Knight"},
                            {mag, stg, "Warlock"}, {mag, wpn, "Conjurer"}, {stg, wpn, "Warlord"}};
        for (auto& x : both) if (x.a >= hybrid && x.b >= hybrid) return x.name;
        const Two most[] = {{spi, wpn, "Oracle"}, {mag, wpn, "Mage"}, {stg, wpn, "Berserker"}, {wpn, spi, "Warrior"}};
        for (auto& x : most) if (x.a >= pure) return x.name;
        for (auto& x : most) if (x.a >= dominant && x.b < sub_ratio) return x.name;
        return "Savant";
    }
    /// (magics, fighting styles) the class may pick.
    std::pair<int, int> ability_slots(const std::string& cls) const {
        for (auto& a : awakenings)
            if (a.name == cls)
                return a.second_magic ? std::pair{2, 0} : a.second_style ? std::pair{0, 2} : std::pair{int(!a.no_magic), int(!a.no_melee)};
        return {1, 1};
    }
    /// Share of ALL points the level allows, not of the points spent.
    double spirit_scale(const Points& pts) const {
        int most = level * points_per_level;
        return std::min(std::max((most ? double(pts[3]) / most : 0) * spirit_ratio, spirit_min), spirit_max);
    }
    /// Stat points that give full Spirit strength and room for this many magics and styles.
    Points points_for(int n_mag, int n_sty, bool spirit_gear) const {
        if (!n_mag && !n_sty && !spirit_gear) return {};
        int most = level * points_per_level, spirit = int(std::ceil(most * spirit_max / spirit_ratio));
        int rest = most - spirit, half = rest / 2, quarter = (rest - half) / 2;
        const std::pair<int, int> splits[] = {{half, quarter}, {rest, 0}, {0, rest}};
        for (auto [mag, stg] : splits) {
            Points p{mag, stg, rest - mag - stg, spirit};
            auto [m, s] = ability_slots(class_of(p));
            if (m >= n_mag && s >= n_sty && spirit_scale(p) >= spirit_max) return p;
        }
        die("no stat points at level %d allow %d magics and %d styles", level, n_mag, n_sty);
    }

    // ---- share link, every field except reagents, Dragonblood and Blood Disease
    std::string link(const Slots& slots, const Points& points, const std::vector<int>& mag, const std::vector<int>& sty) const {
        std::string bits;
        auto put = [&](int v, int n) { for (int k = n - 1; k >= 0; k--) bits += char('0' + (v >> k & 1)); };
        auto [n_mag, n_sty] = ability_slots(class_of(points));
        int ids[4] = {};
        for (int k = 0; k < 2; k++) {
            if (k < int(mag.size()) && k < n_mag && mag[k] >= 0) ids[k] = magics[mag[k]].share;
            if (k < int(sty.size()) && k < n_sty && sty[k] >= 0) ids[2 + k] = styles[sty[k]].share;
        }
        int spent = 0, mask = 0;
        for (int p : points) spent += p != 0;
        for (int k = 0; k < 4; k++) if (ids[k]) mask += 2 << k;
        put(7, 8); put(level, 8); put((spent > 0) + mask, 7);
        if (spent) {
            put(spent, 3);
            for (int k = 0; k < 4; k++) if (points[k]) { put(k, 2); put(points[k], 9); }
        }
        for (int v : ids) if (v) put(v, 24);
        int count = 6;
        while (count && !slots[count - 1]) count--;
        put(count, 3);
        for (int i = 0; i < count; i++) {
            const Worn& p = slots[i];
            put(bool(p), 1);
            if (!p) continue;
            int share[3] = {p.enchant >= 0 ? enchants[p.enchant].share : 0, p.modifier >= 0 ? mods[p.modifier].share : 0,
                            p.faction >= 0 ? factions[p.faction].share : 0};
            put(items[p.item].share, 16);
            put((p.level != level) | 2 * (share[0] != 0) | 4 * (share[1] != 0) | 8 * !p.jewels.empty() | 16 * (share[2] != 0), 5);
            if (p.level != level) put(p.level, 8);
            for (int v : share) if (v) put(v, 16);
            if (!p.jewels.empty()) put(int(p.jewels.size()), 3);
            for (auto& j : p.jewels) {
                bool f = j.fused >= 0;
                put(1 | 2 * (j.tier != 5) | 16 * f | 32 * (f && j.fused_tier != 5), 8);
                put(gems[j.gem].share, 16);
                if (j.tier != 5) put(j.tier, 3);
                if (f) put(gems[j.fused].share, 16);
                if (f && j.fused_tier != 5) put(j.fused_tier, 3);
            }
        }
        while (bits.size() % 8) bits += '0';
        std::string raw;
        for (size_t i = 0; i < bits.size(); i += 8) {
            int v = 0;
            for (int k = 0; k < 8; k++) v = v * 2 + (bits[i + k] - '0');
            raw += char(v);
        }
        z_stream z{};
        if (deflateInit2(&z, 6, Z_DEFLATED, -11, 4, Z_DEFAULT_STRATEGY) != Z_OK) die("zlib failed");
        std::string packed(deflateBound(&z, uLong(raw.size())) + 16, '\0');
        z.next_in = reinterpret_cast<Bytef*>(raw.data()); z.avail_in = uInt(raw.size());
        z.next_out = reinterpret_cast<Bytef*>(packed.data()); z.avail_out = uInt(packed.size());
        deflate(&z, Z_FINISH);
        packed.resize(z.total_out); deflateEnd(&z);
        packed.insert(packed.begin(), char(0xC7));
        const std::string& best = raw.size() <= packed.size() ? raw : packed;
        static const char* abc = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        std::string out;
        for (size_t i = 0; i < best.size(); i += 3) {
            unsigned v = 0; int have = int(std::min<size_t>(3, best.size() - i));
            for (int k = 0; k < 3; k++) v = v << 8 | (k < have ? uint8_t(best[i + k]) : 0);
            for (int k = 0; k <= have; k++) out += abc[v >> (18 - 6 * k) & 63];
        }
        return out;
    }

    // ---- what the site refuses to equip: the reasons it lists, in its order
    std::vector<std::vector<std::string>> problems(const Slots& slots, const std::vector<int>& mag, const std::vector<int>& sty) const {
        std::vector<std::vector<std::string>> out;
        auto in = [](const std::vector<int>& v, int x) { return std::find(v.begin(), v.end(), x) != v.end(); };
        for (int k = 0; k < 6; k++) {
            std::vector<std::string> why;
            if (slots[k]) {
                const Item& i = items[slots[k].item];
                if (i.min_level > level) why.push_back("Level");
                if (i.tmpl && i.type == ARCANIUM && !mag.empty()) why.push_back("Magic");
                if (i.magic >= 0 && !in(mag, i.magic)) why.push_back("Magic");
                if (i.tmpl && i.type == STRENGTH && !sty.empty()) why.push_back("Style");
                if (i.style >= 0 && !in(sty, i.style)) why.push_back("Style");
                if (k < 3) {
                    bool dup = false, twin = false;
                    for (int j = 0; j < 3; j++) {
                        if (j == k || !slots[j]) continue;
                        const Item& o = items[slots[j].item];
                        dup |= o.base == i.base; twin |= i.sub != NO_SUB && o.sub == i.sub;
                    }
                    if (dup) why.push_back("Duplicate");
                    if (twin) why.push_back(i.sub == AMULET ? "Amulet" : "Helmet");
                }
            }
            out.push_back(why);
        }
        return out;
    }

private:
    double scale[NS] = {}, gscale[NS] = {};
    double imb_mult, imb_power, imb_defense, imb_sub, unattuned;
    double standard, def_mult, sub_mult, atl_factor, atl_sub, atl_def1, atl_def2, imb_def_mult, imb_slope, imb_start;
    int imb_cap;
    std::vector<int> imbued_order;
    double jewel_level, jewel_tier, fuse_main, fuse_drawback, fuse_power, fuse_defense, fuse_sub;
    double savant_lo, savant_hi, hybrid, pure, dominant, sub_ratio, spirit_ratio, spirit_min, spirit_max;

    Bag given(const StatList& gives, double lv) const {
        Bag o;
        for (auto [s, v] : gives) {
            double kind = s == POW ? 1 : s == DEF ? def_mult : sub_mult;
            o.set(s, standard * gscale[s] * v * lv * kind);
        }
        return o;
    }

    struct Reader {
        std::string_view buf; size_t pos = 0;
        template <class T> T take() {
            if (pos + sizeof(T) > buf.size()) die("The equipment file is cut short.");
            T v; std::memcpy(&v, buf.data() + pos, sizeof(T)); pos += sizeof(T);
            return v;
        }
    };
    static std::vector<std::string> text_table(std::string_view buf) {
        Reader r{buf};
        uint32_t count = r.take<uint32_t>();
        if (size_t(count) * 2 > buf.size()) die("The equipment file is damaged.");
        std::vector<uint16_t> size(count);
        for (auto& s : size) s = r.take<uint16_t>();
        std::vector<std::string> out;
        for (auto s : size) {
            if (r.pos + s > buf.size()) die("The equipment file is cut short.");
            out.emplace_back(buf.substr(r.pos, s)); r.pos += s;
        }
        return out;
    }

    void load(const std::string& blob);
};

inline void Engine::load(const std::string& blob) {
    Reader head{blob};
    uint32_t count = head.take<uint32_t>(), start = head.take<uint32_t>();
    std::vector<std::string> names = {"words", "shareIds", "statTypes", "names", "descriptions", "imageRefs", "imageHashes",
                                      "imageLiterals", "strings", "stats", "extras", "tables", "metadata"};
    if ((start - 4) / 8 == 12) names.erase(names.begin() + 7);
    if ((start - 4) / 8 != names.size()) die("The site changed its data format, so this solver needs an update.");
    std::map<std::string, std::string_view> part;
    head.pos = 4;
    for (auto& n : names) {
        uint32_t off = head.take<uint32_t>(), size = head.take<uint32_t>();
        if (size_t(off) + size > blob.size()) die("The equipment file is cut short.");
        part[n] = std::string_view(blob).substr(off, size);
    }
    auto strings = text_table(part["strings"]);
    auto text = [&](Reader& r) -> const std::string& {
        uint16_t k = r.take<uint16_t>();
        if (k >= strings.size()) die("The equipment file is damaged.");
        return strings[k];
    };
    auto stat_of = [&](const std::string& s) {
        int k = stat_id(s);
        if (k < 0) die("The site added a stat called %s, so this solver needs an update.", s.c_str());
        return k;
    };
    auto stat_map = [&](Reader& r) {
        StatList out;
        for (int n = r.take<uint8_t>(); n > 0; n--) { int s = stat_of(text(r)); double v = r.take<double>(); out.emplace_back(s, v); }
        return out;
    };
    auto read_level = [](Reader& r) { uint8_t v = r.take<uint8_t>(); return v == 255 ? r.take<double>() : double(v); };

    Reader t{part["tables"]};
    auto text_list = [&] { std::vector<std::string> o; for (int n = t.take<uint8_t>(); n > 0; n--) o.push_back(text(t)); return o; };
    auto level_list = [&] { std::vector<double> o; for (int n = t.take<uint8_t>(); n > 0; n--) o.push_back(read_level(t)); return o; };
    text_list();                                            // rarity
    auto equip = text_list();
    auto min_levels = level_list();
    auto max_levels = level_list();
    std::vector<std::vector<std::string>> valid_sets;
    for (int n = t.take<uint8_t>(); n > 0; n--) {
        auto& set = valid_sets.emplace_back();
        for (uint32_t k = t.take<uint32_t>(); k > 0; k--) set.push_back(text(t));
    }
    auto stat_types = text_list();

    Reader sr{part["stats"]};
    std::vector<StatList> stat_sets(sr.take<uint16_t>());
    for (auto& s : stat_sets) s = stat_map(sr);

    JsonReader jr(part["metadata"]);
    Json m = jr.value();
    const Json &c = m["constants"], &rule = m["calculationRules"];
    version = m["meta"]["gameVersion"].str;
    max_level = int(c["maxLevel"].num); points_per_level = int(c["statPointsPerLevel"].num);
    for (auto& [k, v] : m["scaling"]["itemStatScales"].obj) scale[stat_of(k)] = v.num;
    for (auto& [k, v] : c["globalScaling"].obj) gscale[stat_of(k)] = v.num;
    cap_warding = int(c["caps"]["warding"].num); cap_insanity = int(c["caps"]["insanity"].num);
    auto& bc = c["buildClassification"];
    savant_lo = bc["savantMinRatio"].num; savant_hi = bc["savantMaxRatio"].num; hybrid = bc["hybridRatio"].num;
    pure = bc["pureRatio"].num; dominant = bc["dominantRatio"].num; sub_ratio = bc["subRatio"].num;
    auto& sa = c["spiritArmor"];
    spirit_ratio = sa["ratioMultiplier"].num; spirit_min = sa["minScale"].num; spirit_max = sa["maxScale"].num;
    auto& im = c["imbue"];
    imb_mult = im["multiplier"].num; imb_power = im["powerFactor"].num; imb_defense = im["defenseFactor"].num; imb_sub = im["substatFactor"].num;
    unattuned = rule["armor"]["unattunedPowerMultiplier"].num;
    auto& mb = c["modifierBase"];
    standard = mb["standardFactor"].num; def_mult = mb["defenseMultiplier"].num; sub_mult = mb["secondaryMultiplier"].num;
    atl_factor = mb["atlanteanFactor"].num; atl_sub = mb["atlanteanSecondaryMultiplier"].num; imb_def_mult = mb["imbuedDefenseMultiplier"].num;
    atl_def1 = rule["atlantean"]["defenseFirstFactor"].num; atl_def2 = rule["atlantean"]["defenseSecondFactor"].num;
    auto& ri = rule["imbued"];
    imb_cap = int(ri["countCap"].num); imb_slope = ri["countSlope"].num; imb_start = ri["countIntercept"].num;
    for (auto& s : ri["statOrder"].arr) imbued_order.push_back(stat_of(s.str));
    auto& cj = c["jewel"];
    jewel_level = cj["levelDivisor"].num; jewel_tier = cj["tierDivisor"].num; fuse_main = cj["fusionPrimaryMultiplier"].num;
    fuse_drawback = cj["fusionDrawbackMultiplier"].num;
    fuse_power = cj["fusionBonus"]["Power"].num; fuse_defense = cj["fusionBonus"]["Defense"].num; fuse_sub = cj["fusionBonus"]["Substat"].num;

    auto& e = rule["ep"];
    int step = level / int(e["tertiaryLevelStep"].num);
    auto frac = [&](const char* key) { Frac f; if (!Frac::parse(e[key].str, f)) die("Could not read the EP weights."); return f; };
    for (int s = 0; s < NS; s++) { ep_exact[s] = {1, 1}; ep_weight[s] = 1.0; }
    ep_exact[POW] = frac("powerDivisor").inverse(); ep_weight[POW] = 1 / e["powerDivisor"].num;
    ep_exact[DEF] = frac("defenseDivisor").inverse(); ep_weight[DEF] = 1 / e["defenseDivisor"].num;
    ep_exact[WAR] = frac("wardingWeight") * Frac{step, 1}; ep_weight[WAR] = e["wardingWeight"].num * step;
    ep_exact[INS] = -(frac("insanityWeight") * Frac{step, 1}); ep_weight[INS] = -e["insanityWeight"].num * step;
    ep_exact[DRA] = -(frac("drawbackWeight") * Frac{step, 1}); ep_weight[DRA] = -e["drawbackWeight"].num * step;

    auto stat_list = [&](const Json* j) { StatList o; if (j) for (auto& [k, v] : j->obj) o.emplace_back(stat_of(k), v.num); return o; };
    for (auto& x : m["enchantments"].arr) {
        Enchant en{x["name"].str, int(x["shareId"].num), stat_list(x.find("stats")), 0, false};
        if (auto* sp = x.find("special")) if (auto* w = sp->find("warding")) en.warding = w->num;
        en.removes_atlantean = en.name == "Virtuous";
        enchants.push_back(en);
    }
    auto cap = [](const auto& x) { auto* c = x.find("capLevel"); return c && c->truthy() ? c->num : 1e9; };
    for (auto& x : m["modifiers"].arr) {
        if (x["name"].str == "Atlantean") {
            atlantean = int(mods.size());
            for (auto& s : x["special"]["bonusStatOrder"].arr) missing.push_back(stat_of(s.str));
        }
        if (x["name"].str == "Imbued") imbued = int(mods.size());
        if (x["name"].str == "Gilded") gilded = int(mods.size());
        mods.push_back({x["name"].str, int(x["shareId"].num), stat_list(x.find("givenStats")), cap(x)});
    }
    if (atlantean < 0 || imbued < 0 || gilded < 0 || missing.size() > 6) die("The site changed its modifiers, so this solver needs an update.");
    for (auto& x : m["factionModifiers"].arr) factions.push_back({x["name"].str, int(x["shareId"].num), stat_list(x.find("givenStats")), cap(x)});
    for (auto& x : m["gems"]["tiers"].arr) tiers.push_back(x.str);
    for (const char* group : {"rare", "mystic"})
        for (auto& x : m["gems"][group].arr) {
            Gem g{x["name"].str, int(x["shareId"].num), {}, 0};
            if (auto* s = x.find("stat"); s && s->truthy()) {
                int k = stat_of(s->str);
                g.parts.emplace_back(k, m["gems"]["rareBaseValues"][k == DEF ? "defense" : k == POW ? "power" : "substat"].num);
            }
            if (auto* s = x.find("stats"))
                for (auto& [k, v] : s->obj)
                    g.parts.emplace_back(stat_of(k), v.type == Json::Str ? m["gems"]["mysticBaseValues"][v.str].num : v.num);
            if (auto* s = x.find("special")) if (auto* d = s->find("drawback")) g.drawback = d->num;
            gems.push_back(g);
        }
    for (auto& x : m["magics"].arr) magics.push_back({x["id"].str, int(x["shareId"].num)});
    for (auto& x : m["fightingStyles"].arr) styles.push_back({x["id"].str, int(x["shareId"].num)});
    for (auto& [k, a] : m["awakenings"].obj)
        awakenings.push_back({k, a["secondMagic"].truthy(), a["secondFightingStyle"].truthy(), a["forgetMagic"].truthy(), a["forgetMelee"].truthy()});

    auto id_in = [&](const std::vector<Named>& list, const std::string& id) {
        for (size_t k = 0; k < list.size(); k++) if (list[k].id == id) return int(k);
        die("The site added an ability called %s, so this solver needs an update.", id.c_str());
    };
    auto item_names = text_table(part["names"]);
    Reader words{part["words"]}, shares{part["shareIds"]};
    if (item_names.size() < count || part["statTypes"].size() * 4 < count) die("The equipment file is cut short.");
    for (uint32_t i = 0; i < count; i++) {
        uint32_t w = words.take<uint32_t>();
        auto bits = [&](int at, int size) { return w >> at & ((1u << size) - 1); };
        Item it;
        it.name = it.base = item_names[i]; it.share = shares.take<uint16_t>();
        const std::string& type = stat_types.at(uint8_t(part["statTypes"][i >> 2]) >> (i & 3) * 2 & 3);
        it.type = type == "Arcanium" ? ARCANIUM : type == "Strength" ? STRENGTH : type == "Spirit" ? SPIRIT : NORMAL;
        const std::string& eq = equip.at(bits(2, 4));
        it.kind = eq == "Chestpiece" ? CHEST : eq == "Leggings" || eq == "Legging" || eq == "Boots" ? LEGS : eq == "Shield" ? SHIELD : ACC;
        it.sockets = it.kind == SHIELD ? 0 : int(bits(6, 3));    // a jewel in a shield only changes its color, though the data gives it a socket
        it.min_level = min_levels.at(bits(9, 4)); it.max_level = max_levels.at(bits(13, 5));
        for (auto& v : valid_sets.at(bits(18, 3))) {
            for (size_t k = 0; k < mods.size(); k++) if (mods[k].name == v) it.valid.push_back(int(k));
            for (size_t k = 0; k < factions.size(); k++) if (factions[k].name == v) it.valid.push_back(100 + int(k));
        }
        it.stats = stat_sets.at(bits(21, 9)); it.tmpl = bits(30, 2) != 0;
        items.push_back(std::move(it));
    }
    Reader x{part["extras"]};
    while (x.pos < x.buf.size()) {
        int who = x.take<uint16_t>(), mask = x.take<uint16_t>();
        Item& it = items.at(who);
        if (mask & 1) { it.sub_name = text(x); it.sub = it.sub_name == "Amulet" ? AMULET : it.sub_name == "Helmet" ? HELMET : NO_SUB; }
        if (mask & 2) { it.base = text(x); it.has_base = true; if (it.base.empty()) it.base = it.name; }
        if (mask & 4) it.magic = id_in(magics, text(x));
        if (mask & 8) it.style = id_in(styles, text(x));
        if (mask & 16) text(x);                             // weapon type
        if (mask & 32) x.take<double>();                    // blocking power
        if (mask & 64) x.take<double>();                    // weight
        if (mask & 128) it.flat = stat_map(x);
        if (mask & 256) { it.imbue = true; it.imbue_slot = x.take<double>(); it.imbue_weights = stat_map(x); }
        if (mask & 512) { it.bonus = true; it.bonus_stat = stat_of(text(x)); it.bonus_weight = x.take<double>(); it.bonus_mult = x.take<double>(); }
    }
    std::map<std::string, int> name_ids;
    for (auto& it : items) it.name_id = name_ids.emplace(it.base, int(name_ids.size())).first->second;
}
