// How many builds are there? The numbers in the README's section on proof come from here.
// count DATA
#include "../search.hpp"
#include "../verify.hpp"
#include <cmath>
#include <map>

using Big = long double;
/// Ways to put any of `kinds` jewels, or none, in each socket, whatever the order
static Big fillings(Big kinds, int sockets) { Big n = 1; for (int k = 1; k <= sockets; k++) n = n * (kinds + Big(k)) / k; return n; }

struct Rules { const char* name; bool shields, class_gear, insanity; };

/// all: every item level and jewel tier. Otherwise only the highest level and Perfect jewels
static Big count(const Engine& eng, const Rules& rules, bool all, Big& pieces) {
    const Big gems = Big(std::count_if(eng.gems.begin(), eng.gems.end(), [](const Gem& g) { return !g.drawback; })), tiers = all ? Big(eng.tiers.size()) : 1;
    const Big halves = gems * tiers, kinds = halves + halves * (halves + 1) / 2;          // plain, and any two halves fused
    Big slot[4] = {1, 1, 1, 1}; pieces = 0;                 // chest, legs and shield: 1 for leaving it empty
    std::map<int, std::pair<int, Big>> accessories;         // by name: which kind of slot it blocks, and in how many ways it can be worn
    for (const Item& it : eng.items) {
        const auto levels = eng.item_levels(it);
        if (levels.empty() || (it.kind == SHIELD && !rules.shields) || (it.type != NORMAL && !rules.class_gear)) continue;
        const Bag top = eng.item_stats(it, levels[0]);
        if (top.get(DRA) > 0 || (top.get(INS) > 0 && !rules.insanity)) continue;
        Big worn = 0, bare = 0; int factions = 0; bool atlantean = false;
        auto add = [&](Big n, int sockets) { bare += n; worn += n * fillings(kinds, sockets); };
        add(1, it.sockets);                                 // no modifier
        for (int v : it.valid) {
            if (v >= 100) { factions++; add(1, it.sockets); }
            else if (v == eng.atlantean) atlantean = rules.insanity;
            else add(1, it.sockets + (v == eng.gilded));
        }
        if (atlantean) add(1 + factions, it.sockets);
        const Big times = (all ? Big(levels.size()) : 1) * (it.kind == SHIELD ? 1 : Big(eng.enchants.size() + 1));  // enchants do nothing on shields
        pieces += bare * times;
        if (it.kind == ACC) { auto& a = accessories[it.name_id]; a.first = it.sub; a.second += worn * times; }
        else slot[it.kind] += worn * times;
    }
    // Up to three accessories with different names, at most one helmet and one amulet
    std::map<std::array<int, 3>, Big> sets{{{0, 0, 0}, 1}};
    for (auto& [name, a] : accessories) {
        auto next = sets;
        for (auto& [k, n] : sets) {
            if (k[0] == 3 || (a.first && k[size_t(a.first)])) continue;
            auto to = k; to[0]++; if (a.first) to[size_t(a.first)] = 1;
            next[to] += n * a.second;
        }
        sets = std::move(next);
    }
    Big trios = 0; for (auto& [k, n] : sets) trios += n;
    return trios * slot[CHEST] * slot[LEGS] * slot[SHIELD];
}

int main(int argc, char** argv) {
    if (argc < 2) { std::puts("count DATA"); return 2; }
    const Engine eng(read_file(argv[1]), 175);
    std::printf("%zu items, %zu enchants, %zu gems, %zu tiers\n", eng.items.size(), eng.enchants.size(), eng.gems.size(), eng.tiers.size());
    for (const Rules& r : {Rules{"default", false, false, false}, Rules{"the long example", true, true, true}})
        for (bool all : {true, false}) {
            Big pieces, n = count(eng, r, all, pieces);
            std::printf("%-17s %-34s %8.0Lf pieces before jewels, %.2Le builds, %.2Le years at a billion a second\n", r.name, all ? "all levels and tiers" : "highest level, Perfect jewels only", pieces, n, n / 1e9L / 31557600);
        }
}
