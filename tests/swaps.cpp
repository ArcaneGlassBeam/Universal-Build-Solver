// Checks the swap rule of the search with the site's own arithmetic, for every set of jewels it could meet.
// swaps DATA [SEED] [SECONDS] [threads]
// The search leaves out a pair of pieces if exchanging their enchants or modifiers is at least as good (Search::outdone). This takes
// random pairs that it leaves out, puts all jewels in play on both versions, and compares what the site would show.
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <deque>
#include <functional>
#include <map>
#include <mutex>
#include <optional>
#include <random>
#include <set>
#include <thread>
#include <unordered_map>
#include "../verify.hpp"
#define private public
#include "../search.hpp"
#undef private

using Rng = std::mt19937_64;

static std::vector<Ask> asks(const Engine& eng, Rng& r) {
    std::vector<Ask> out;
    auto base = [&](int goal) { Ask a; a.low.v.clear(); a.goal = {{goal, {1, 1}}}; return a; };
    Ask a = base(POW); for (auto [s, v] : {std::pair(DEF, 800.), {SIZ, 150.}, {HAS, 100.}, {DEX, 150.}, {RNG, 100.}, {REG, 100.}, {PIE, 50.}}) a.low.set(s, v * eng.level / 175);
    a.insanity = 2; a.class_gear = a.shields = true; out.push_back(a);
    a = base(POW); a.low.set(DEF, 900. * eng.level / 175); a.low.set(EP, 700. * eng.level / 175); a.warded = true; a.insanity = 4; out.push_back(a);
    a = base(EP); a.insanity = 7; a.warded = true; a.class_gear = true; a.high.set(SIZ, 60); a.high.set(DEF, 700); out.push_back(a);
    a = base(PIE); a.high.set(POW, 40); a.low.set(DEX, 100. * eng.level / 175); a.shields = true; a.insanity = 1; out.push_back(a);
    a = base(REG); a.high.set(HAS, 21); a.low.set(PIE, 4); a.shields = true; out.push_back(a);
    a = base(int(r() % 9)); for (int k = 0; k < 3; k++) if (int s = int(r() % 9); s != a.goal[0].first) { if (r() % 3) a.low.set(s, double(r() % 80)); else a.high.set(s, double(20 + r() % 80)); }
    a.insanity = int(r() % 4); a.warded = r() % 2; out.push_back(a);
    return out;
}

int main(int argc, char** argv) {
    if (argc < 2) { std::puts("swaps DATA [SEED] [SECONDS] [threads]"); return 2; }
    const u64 seed = argc > 2 ? strtoull(argv[2], nullptr, 10) : 1; const double limit = argc > 3 ? atof(argv[3]) : 30; const int threads = argc > 4 ? atoi(argv[4]) : int(std::thread::hardware_concurrency());
    const std::string blob = read_file(argv[1]);
    const auto t0 = Clock::now(); auto left = [&] { return limit - std::chrono::duration<double>(Clock::now() - t0).count(); };
    std::atomic<long> pairs{0}, checked{0}, wrong{0}, sets{0}, noisy{0}, tried{0}; std::atomic<u64> next{0}; std::mutex out;
    auto work = [&] {
        while (left() > 0) {
            const u64 job = next++; Rng r(seed * 1000003 + job);
            static const int levels[] = {175, 175, 160, 125, 73, 40};
            const Engine eng(blob, levels[r() % 6]); auto list = asks(eng, r); const Ask ask = list[job % list.size()];
            Search s(eng, ask, false, 1, Clock::now() + std::chrono::seconds(60), goal_units(eng, ask));
            if (s.impossible || !s.ceiling()) continue;
            s.shortlist(s.bound - std::fabs(s.bound) * 0.01 * double(1 + r() % 8));
            const int n = int(s.cands.size()); if (n < 2) continue;
            auto worn = [&](int i) { const auto& c = s.cands[size_t(i)]; const auto& v = s.variants[size_t(c.variant)]; Worn w; w.item = v.item; w.level = v.level; w.modifier = v.mod; w.faction = v.faction; w.enchant = c.enchant; return w; };
            auto gives = [&](const Worn& w) {               // which stat Atlantean adds, -1 for other modifiers
                if (w.modifier != eng.atlantean || (w.enchant >= 0 && eng.enchants[size_t(w.enchant)].removes_atlantean)) return -1;
                Bag x = eng.item_stats(eng.items[size_t(w.item)], w.level), e = w.enchant >= 0 ? eng.enchant_stats(w.enchant, w.level) : Bag{};
                for (auto& j : w.jewels) x.add(eng.jewel(j));
                for (int k : eng.missing) if (x.get(k) + e.get(k) == 0) return k;
                return int(POW);
            };
            // per row: the least that p shows more than q with the same jewels, over all jewels that q can have
            auto least = [&](int p, int q, std::vector<double>& low) {
                const auto& c = s.cands[size_t(q)]; Worn a = worn(p), b = worn(q);
                std::vector<int> js = c.picky ? s.jall : s.jpool; std::shuffle(js.begin(), js.end(), r);
                const size_t most = c.sockets < 2 ? 500 : c.sockets == 2 ? 60 : 14; if (js.size() > most) js.resize(most);          // more would take too long
                std::fill(low.begin(), low.end(), INFINITY);
                auto go = [&](auto&& self, int count, unsigned mask) -> void {
                    if ((!c.picky || (!(c.need & ~mask) && (c.bars == 6 || !(mask >> c.bars & 1)))) && gives(b) == s.variants[size_t(c.variant)].gives) {     // otherwise another piece stands for it
                        sets++;
                        Bag x = eng.slot_total(a), y = eng.slot_total(b); double d[NS];
                        for (int k = 0; k < NS; k++) d[k] = double(std::llround(x.get(k) * 10) - std::llround(y.get(k) * 10));
                        for (int row = 0; row <= s.m; row++) { double t = 0; for (int k = 0; k < NS; k++) t += double(row ? s.rows[size_t(row - 1)].a[k] : s.goal.k[k]) * d[k]; low[size_t(row)] = std::min(low[size_t(row)], t); }
                    }
                    if (count == c.sockets) return;
                    for (int j : js) { a.jewels.push_back(s.jewels[size_t(j)].def); b.jewels.push_back(s.jewels[size_t(j)].def); self(self, count + 1, mask | s.jewels[size_t(j)].mask); a.jewels.pop_back(); b.jewels.pop_back(); }
                };
                go(go, 0, 0);
            };
            const auto until = Clock::now() + std::chrono::seconds(3);
            for (int hits = 0; hits < 300 && left() > 0 && Clock::now() < until;) {
                const int a = int(r() % u64(n)), b = int(r() % u64(n)); if (a == b || (s.cands[size_t(a)].block == s.cands[size_t(b)].block && s.cands[size_t(a)].block != Search::B_REST)) continue;
                tried++;
                if (!s.outdone(a, b)) continue;
                hits++; pairs++;
                const auto& M = s.mirrors; const auto &x = M.of[size_t(a)], &y = M.of[size_t(b)]; bool any = false;
                for (int how = 1; how < 4; how++) {
                    const int c = M.at(x.item, how & 2 ? y.extra : x.extra, how & 1 ? y.enchant : x.enchant), d = M.at(y.item, how & 2 ? x.extra : y.extra, how & 1 ? x.enchant : y.enchant);
                    if (c >= int(s.cands.size()) || d >= int(s.cands.size()) || M.of[size_t(c)].rank + M.of[size_t(d)].rank <= x.rank + y.rank) continue;
                    for (auto [p, q] : {std::pair(a, b), std::pair(b, a)}) {
                        if (!s.replaces(c, d, p, q)) continue;
                        any = true; checked++;
                        std::vector<double> one(size_t(s.m) + 1), two(size_t(s.m) + 1); least(c, p, one); least(d, q, two);
                        bool good = true; for (size_t k = 0; k < one.size(); k++) good &= one[k] + two[k] > -1e-6;
                        if (!good && getenv("SHOW")) { std::lock_guard l(out); for (int z : {c, d, p, q}) { const auto& e = s.cands[size_t(z)]; const auto& v = s.variants[size_t(e.variant)]; std::printf("  %d: %s L%d s%d mod %d fac %d gives %d plain %d ench %s picky %d need %d bars %d made", z, eng.items[v.item].name.c_str(), v.level, e.sockets, v.mod, v.faction, v.gives, v.plain, e.enchant < 0 ? "-" : eng.enchants[e.enchant].name.c_str(), e.picky, e.need, e.bars); for (int k = 0; k < NS; k++) std::printf(" %.2f", e.part[0][k] + e.part[1][k] + e.part[2][k] + e.part[3][k]); std::puts(""); } }
                        if (!good) { if (wrong++ < 5) { std::lock_guard l(out); std::printf("WRONG: job %llu, level %d, pieces %d %d for %d %d, exchange %d:", (unsigned long long)job, eng.level, c, d, p, q, how); for (size_t k = 0; k < one.size(); k++) std::printf(" %g", one[k] + two[k]); std::puts(""); } }
                    }
                }
                if (!any) { wrong++; std::lock_guard l(out); std::puts("WRONG: left out without a reason"); }
            }
        }
    };
    std::vector<std::thread> pool; for (int t = 1; t < threads; t++) pool.emplace_back(work);
    work(); for (auto& t : pool) t.join();
    std::printf("%ld pairs left out, of %ld tried; %ld exchanges checked with %ld sets of jewels; %ld WRONG\n", pairs.load(), tried.load(), checked.load(), sets.load(), wrong.load());
    return wrong > 0;
}
