// Checks the stat formulas against builds scored by the site itself (site_test_builds.json).
// The same checks as verify_engine.py.
#pragma once
#include "engine.hpp"
#include <memory>

inline std::string read_file(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) die("Can't open %s", path.c_str());
    return {std::istreambuf_iterator<char>(f), {}};
}

inline bool verify(const std::string& blob, const std::string& path) {
    std::string text = read_file(path);
    Json tests = JsonReader(text).value();
    std::map<int, std::unique_ptr<Engine>> engines;
    auto engine = [&](int level) -> const Engine& {
        auto& e = engines[level];
        if (!e) e = std::make_unique<Engine>(blob, level);
        return *e;
    };
    const Engine& eng = engine(175);
    std::map<int, int> item, ench, mod, fac, gem;
    for (size_t k = 0; k < eng.items.size(); k++) item[eng.items[k].share] = int(k);
    for (size_t k = 0; k < eng.enchants.size(); k++) ench[eng.enchants[k].share] = int(k);
    for (size_t k = 0; k < eng.mods.size(); k++) mod[eng.mods[k].share] = int(k);
    for (size_t k = 0; k < eng.factions.size(); k++) fac[eng.factions[k].share] = int(k);
    for (size_t k = 0; k < eng.gems.size(); k++) gem[eng.gems[k].share] = int(k);
    auto look = [](const std::map<int, int>& m, const Json& j) {
        auto it = j.type == Json::Num ? m.find(int(j.num)) : m.end();
        return it == m.end() ? -1 : it->second;
    };

    bool fine = true;
    for (const char* group : {"current", "full"}) {
        if (!tests.find(group)) continue;
        bool full = group[0] == 'f';
        int n = 0, totals = 0, classes = 0, links = 0, linked = 0, refusals = 0;
        for (const Json& t : tests[group].arr) {
            n++;
            const Engine& e = engine(full ? int(t["level"].num) : 175);
            Slots build; Points points{};
            for (size_t k = 0; k < t["slots"].arr.size() && k < 6; k++) {
                const Json& r = t["slots"].arr[k];
                if (!r.truthy()) continue;
                Worn& p = build[k];
                p.item = look(item, r.arr[0]); p.level = int(r.arr[1].num);
                p.enchant = look(ench, r.arr[2]); p.modifier = look(mod, r.arr[3]); p.faction = look(fac, r.arr[4]);
                for (const Json& j : r.arr[5].arr) {
                    Socketed s;
                    s.gem = look(gem, j.arr[0]);
                    if (!full) s.fused = j.arr.size() > 1 ? look(gem, j.arr[1]) : -1;
                    else {
                        s.tier = int(j.arr[1].num);
                        if (j.arr.size() > 2) { s.fused = look(gem, j.arr[2]); s.fused_tier = int(j.arr[3].num); }
                    }
                    p.jewels.push_back(s);
                }
            }
            std::vector<int> mag, sty;
            if (full) {
                for (int k = 0; k < 4; k++) points[k] = int(t["points"].arr[k].num);
                auto ids = [](const Json& list, const std::vector<Named>& known) {
                    std::vector<int> out;
                    for (const Json& x : list.arr) {
                        int hit = -1;
                        for (size_t k = 0; k < known.size(); k++) if (known[k].id == x.str) hit = int(k);
                        out.push_back(hit);
                    }
                    return out;
                };
                mag = ids(t["magics"], e.magics); sty = ids(t["styles"], e.styles);
            }
            Totals got = e.total(build, points);
            bool same = std::fabs(got.ep - t["ep"].num) < 1e-9;
            double want[NS] = {};
            for (auto& [k, v] : t["totals"].obj) if (int s = stat_id(k); s >= 0) want[s] = v.num;
            for (int s = 0; s < NS; s++) same &= std::fabs(got.tenths[s] / 10.0 - want[s]) < 1e-9;
            totals += same;
            if (auto* l = t.find("link")) { linked++; links += e.link(build, points, mag, sty) == l->str; }
            if (!full) continue;
            classes += e.class_of(points) == t["class"].str;
            auto known = [](std::vector<int> v) { std::erase(v, -1); return v; };
            auto why = e.problems(build, known(mag), known(sty));
            const auto& theirs = t["invalid"].arr;
            bool agree = true;
            for (size_t k = 0; k < std::max(why.size(), theirs.size()); k++) {
                std::vector<std::string> a = k < why.size() ? why[k] : std::vector<std::string>{}, b;
                if (k < theirs.size()) for (const Json& w : theirs[k].arr) if (w.str != "Gem slots") b.push_back(w.str);
                agree &= a == b;
            }
            refusals += agree;
        }
        if (full) std::printf("full: %d/%d totals, %d/%d classes, %d/%d links, %d/%d refusals\n", totals, n, classes, n, links, linked, refusals, n);
        else std::printf("current: %d/%d totals, %d/%d links\n", totals, n, links, linked);
        fine &= totals == n && links == linked && (!full || (classes == n && refusals == n));
    }
    return fine;
}
