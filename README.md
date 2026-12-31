# Universal Build Solver

Finds the best possible gear build for the Roblox game Arcane Odyssey under any rules the user sets, and proves that nothing beats it. It currently uses the item data and stat formulas of the gear builder at [ao-gear.pages.dev](https://ao-gear.pages.dev), and every answer comes with a link that opens the build there.

```
$ ./ao_solver --goal Power --min Defense=1000 Dexterity=200 Size=200 EP=1100
```

Most searches take well under a second.

## Setting it up

### What it was made for

The solver was written, tuned and timed on one laptop:

| | |
|---|---|
| Processor | Intel Core i5-1135G7 (Tiger Lake, 11th gen): 4 cores, 8 threads, up to 4.2 GHz, **AVX-512** |
| Cache | 48 KB L1 and 1.25 MB L2 per core, 8 MB L3 |
| Memory | 16 GB |
| System | Arch Linux, 64-bit, kernel 7.3 (zen), glibc 2.44 |
| Compiler | g++ 16.2.1 |
| Power | Plugged in, performance profile |

For other computers, this means the following:

- **Any 64-bit Intel or AMD PC with Linux** gives the same answers. The memory layout and the block sizes were chosen for the processor above, so the speed will differ.
- **Without AVX-512** (Intel Core since the 12th generation, AMD before Zen 4) the same code runs on AVX2 and takes about 1.5 times as long.
- **More cores help** on hard searches. All threads are used unless `--threads N` says otherwise.
- **Windows, macOS and ARM are untested.** The program starts `curl` and finds its own folder the Linux way. WSL 2 on Windows should work, but no tests have been run.

### Install

Needs `g++` 14 or newer (or a recent `clang++`), `make`, zlib and `curl`. Python 3 is only for the tests.

```bash
sudo pacman -S --needed base-devel zlib curl              # Arch
sudo apt install build-essential zlib1g-dev curl          # Debian 13, Ubuntu 24.10 or newer
```

```bash
git clone https://github.com/ArcaneGlassBeam/Universal-Build-Solver
cd Universal-Build-Solver
make
./ao_solver
```

The first run downloads the site's public item data and saves it next to the program. If the download fails, the `equipment.*.bin` file that the site loads can be saved from a browser and passed with `--data FILE`. After a site update, one run with `--refresh` fetches the new data.

`make` builds for the processor it runs on. A program that also runs on other PCs is built with `make CXXFLAGS="-O3 -march=x86-64-v3"`. That needs AVX2, which nearly every PC since 2015 has.

### What can be asked

| Option | What it does |
|---|---|
| `--goal Defense`, `--goal EP`, `--goal Power=2 Defense=0.1` | What to maximize: a stat, EP, or a weighted mix |
| `--min Power=100 Haste=100` | Minimums |
| `--max Size=250` | Maximums |
| `--level 100` | Player level (default 175) |
| `--shields`, `--class-gear` | Allow shields; allow Arcanium, fighting style and Spirit gear |
| `--magic fire`, `--style boxing` | The player's magics and styles. If left out, the best ones are chosen |
| `--insanity 2`, `--drawback 10`, `--warded` | Allow some insanity or drawback; let warding cancel insanity |
| `--force NAME`, `--ban NAME` | Items that must or must not be used |
| `--tier Grand` | Best jewel tier |
| `--time 900` | Seconds to spend in all, on the search, the ceilings and the certificate, before settling for the best build so far (default 600) |
| `--curve` | How the goal's ceiling falls as the EP rule gets stricter |
| `--certificate FILE` | Also write a proof of the answer, for [the checker in Lean](#a-proof-checked-in-lean) |

`./ao_solver --help` lists everything. Without options it solves the bounty it was first written for.

An example with a lot of rules at once is aledeph's bounty, put forward in the Vetex Games Discord server. It is about as hard as it gets:
150 Power 800 Defense 150 Size 100 Haste 150 Dexterity 100 Range 100 Regen 50 Pierce with 2 Insanity, Class Items and Shields allowed

```
$ ./ao_solver --goal Power --min Defense=800 Size=150 Haste=100 Dexterity=150 Range=100 Regeneration=100 Pierce=50 --insanity 2 --class-gear --shields

BEST BUILD (proven, nothing beats it)
  Lost Envoy Pauldrons (L170) | Charged | Gilded | Empowered Agate, Malachite-Variscite, Malachite-Variscite
  Kraken Band (L170) | Brisk | Atlantean | Candelaria-Larimar, Morenci-Lapis Lazuli
  Powder Fist Balteus (L170) | Charged | Atlantean + Jaw Pirate | Agate-Variscite, Agate-Variscite
  Lost Envoy Robes (L170) | Charged | Gilded | Agate-Variscite, Agate-Variscite, Empowered Variscite
  Lost Envoy Pants (L170) | Brisk | Gilded | Agate-Variscite, Agate-Variscite, Larimar-Aventurine
  Dragonscale Greatshield (L100) | no enchant | no modifier | no jewels
  Class: Savant, with Magic 116, Strength 58, Weapons 59, Spirit 117; uses powder-fist
  Power 144.6, Defense 803.6, Dexterity 151.4, Size 150.1, Range 100.4, Haste 103.6, Regeneration 107.2, Pierce 51, Insanity 2, EP 1311.57
```

The answer to aledeph's question is therefore negative. Under the other eight rules no build reaches 150 Power, and 144.6 is the maximum. The Python version, which works with other software, confirms the first part: its ceiling for this search is 148.0.

## How it works

Trying every build is out of the question. In the default search there are about 580,000 combinations of item, level, modifier and enchant, a build takes five of those, and then come the jewels. The solver is instead a branch-and-bound search with bounds from Lagrangian relaxation [[1](#references), [2](#references)], which rules out whole groups of builds at once. In short:

1. **Ceiling.** Put a price on every rule, and the best build splits into independent choices: the best chest, the best legs, the best accessories, the best jewels. For any prices, the total is a ceiling on the goal. A small linear program finds the prices with the lowest ceiling.
2. **Sieve.** At those prices, every piece has a known cost. Pieces that would push the ceiling below the target cannot be in the answer, and neither can pieces that are never better than others.
3. **Branch.** Fix the chest, find new prices, sieve again, then do the same for legs, shield and accessories. Accessories are compared at 16 sets of prices, up to 512 pieces at a time. One set of prices that rules a choice out is enough.
4. **Jewels.** For each set of pieces that is left, count which jewels could meet the rules, then place them slot by slot with the site's own rounding.
5. **Hunt.** If that takes longer than a quarter of a second, half the threads start looking for good builds by simulated annealing. That proves nothing, but it yields an answer within seconds and gives the proof a value to beat.

The rest of this section describes each step in detail. Links on function names lead to the exact lines, in [`search.hpp`](search.hpp) unless stated otherwise. A table at the end lists the counterparts in [the Python version](python/ao_bounty_solver.py).

### The model

**Units.** The site shows stats with one decimal, so every displayed stat is a whole number of tenths. The weights of the goal are brought to a common denominator, after which the goal of every build is a whole number as well ([`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L81-L88)). Goals are compared exactly, and a better build is better by at least one unit.

**Rules.** Each rule has the form $r_i(x) \ge b_i$, where $r_i$ is linear in the displayed stats of the build $x$. A maximum is a rule with the signs reversed. Limits on EP, drawback and insanity take the same form ([`prepare`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L534-L570)).

**Pieces.** A piece is an item together with its level, modifier and enchant. The default search has 582,274 of them, and aledeph's bounty has 2,030,865. Each piece is stored as a vector: what it adds to the goal, what it adds to each rule, and its number of sockets ([`vector_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L862-L869)). Jewels are vectors of the same kind. Stats grow with the level, so lower levels are dropped at the start unless some rule rewards less of a stat or the item lowers one ([`make_variants`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L634-L698)). That leaves 87,495 pieces in the default search and about 904,000 in aledeph's bounty, where every outcome of Atlantean counts separately (see below).

Not everything in the game adds up linearly. Each exception below is either computed exactly or replaced by something at least as favorable to the build, so that a ceiling in the model is also a ceiling on the site:

- **Rounding.** The site rounds each slot down to 0.1 ([`slot_total` in `engine.hpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/engine.hpp#L338-L359)). Jewel stats are whole tenths, so the loss depends on the piece alone and is taken off [in advance](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1126-L1127).
- **Float noise.** The site adds in floating point, where 11.2 + 11.2 + 11.2 = 33.599999999999994, which is shown as 33.5. Showing a tenth less can only help a build where less is better, as with a maximum. Pieces that sit exactly on a tenth are marked, and the ceiling allows them that tenth ([`noise`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L993-L997)).
- **Caps.** The site counts warding up to 6 and insanity up to 5. In a ceiling, $\min(x, c)$ is replaced by $x$ where its weight is positive, and by $x \cdot c / X$ where it is negative, $X$ being the largest total possible ([`scale_rows`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L788-L803)). Once all pieces are fixed, the exact value takes its place ([`apply_caps`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L858-L861)).
- **Atlantean.** This modifier adds the first stat that the piece still lacks after its enchant and jewels, so its effect depends on them. Every outcome is treated as a piece of its own, together with the stats that its enchant or jewels then have to bring. A negative stat does not count as lacking, unless the enchant and the jewels bring it to exactly 0. Those outcomes are pieces of their own as well, and because only certain amounts fit exactly, weaker jewels stay in play for them ([`find_odd`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L757-L779)). The best jewels are found by dynamic programming over subsets of the six stats concerned ([`Fills`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L872-L986)).
- **Combinations.** At most three accessories, one amulet, one helmet and no item twice: the ceiling respects these limits ([`Top`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1072-L1096)). The limit on magics and fighting styles is left out of the ceiling and enforced in the branching ([`compatible`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1595-L1604)).

### Step 1: the ceiling

Let $g$ be the goal, and let every rule $i$ have a price $\lambda_i \ge 0$. At these prices a piece $p$ with $s(p)$ sockets is worth

$$v(p) = g(p) + \sum_i \lambda_i r_i(p) + s(p) \cdot \mu, \qquad (1)$$

where $\mu$ is the worth of the best jewel at the same prices, or 0 if no jewel is worth anything. The sum of the best worths over the slots, minus $\sum_i \lambda_i b_i$, is the ceiling $U(\lambda)$. [The next section](#what-it-does-instead) proves that no build which meets the rules exceeds it.

The prices with the lowest ceiling solve the dual of a linear program, in which a slot may hold a weighted average of pieces. That program has at most 48 rows, namely one per rule, one for the sockets and one per slot or group of slots, but it has a column for every piece. Its columns are therefore generated on demand ([`find_prices`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1004-L1069)). A revised simplex method solves the program for the few columns known so far ([`Simplex`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L297-L359)), its dual solution serves as prices, one pass over all pieces finds the best piece in each slot at these prices ([`scan`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1100-L1134)), and those pieces enter as new columns. The loop ends when no piece improves the program. Columns that earlier cases ended up with are [tried first](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1705-L1714), since neighboring cases differ in one piece only.

Many of these programs have several optimal price vectors, and the choice among them matters for the cases that follow. Inside the simplex method every need is therefore [lowered by a millionth](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L307), which selects the prices that are also best for slightly easier rules. The ceiling itself is computed with the true needs.

After every pass $U(\lambda)$ is [computed from the prices alone](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1047-L1049). The linear program only suggests prices, so a numerical error in it can make a ceiling higher than necessary but never too low.

### Step 2: the sieve

Forcing the piece $p$ into its slot lowers the ceiling by the cost

$$c(p) = \max_q v(q) - v(p), \qquad (2)$$

where $q$ runs over all pieces for that slot. For an accessory, the maximum is taken over sets of three, and $c(p)$ is what the best set loses when it has to contain $p$. (The first sieve uses a lower bound on this, which takes less time and removes slightly fewer pieces.) If $U(\lambda) - c(p)$ is below the target, $p$ is removed ([`shortlist`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1188-L1322)). Jewels are sieved in the same way. In integer programming this step is called reduced-cost fixing.

What remains is thinned by dominance ([`thin_pieces`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1453-L1507), [`covers`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1420-L1432)). A piece goes if another one matches or beats it in the goal, in every rule and in sockets, provided that the swap [cannot violate a limit](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1474-L1476) on amulets, helmets, magics or styles. An accessory goes only if three others with different names do so. Pieces are examined [in order of worth](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1460) and compared only with pieces that stay, so two equal pieces cannot eliminate each other. With more than 12,000 pieces, only those of the same item are compared, because more would take longer than it saves.

| Pieces left | All | Target = ceiling | Target = one step above the answer |
|---|---|---|---|
| Default search | 582,274 | 67 (at 101.7 Power) | 114 (at 101.4) |
| aledeph's bounty | 2,030,865 | 19 (at 156.3 Power) | 67,118 (at 144.7) |

The table also shows why aledeph's bounty is hard. Its answer lies 11.7 Power below the first ceiling, against 0.4 in the default search, so far more pieces stay within reach of the target.

### Step 3: branching

A node of the search tree is a build with some slots decided. For the other slots, step 1 is repeated with the needs reduced by what the decided pieces bring ([`node_bound`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1625-L1728)). The node is closed if its ceiling is below the target. Otherwise the pieces are sieved again, the slot with the fewest pieces left is split, and each piece becomes a child, the cheapest first ([`process`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1730-L1811)). Costs in different slots add up, so a child inherits only the pieces whose cost [fits in what its parent has left](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1795-L1796). The stored prices described next remove some children before they are examined ([`sift`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1920-L1942)). Each thread works depth first, and hands children to a shared queue when another thread is idle.

Two pieces of a build can exchange their enchants, or their modifiers and factions, or both. Where the exchanged pair is at least as good as the original one in the goal, in every rule and in sockets, with every set of jewels and with the rounding of both slots, the original pair is left out ([`drop_outdone`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1361-L1388), [`replaces`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1398-L1416)). As soon as a piece is fixed, this removes its inferior partners from the other slots. On aledeph's bounty it saves about a quarter of the work.

The accessories come last. They are not worth a linear program each, because any prices give a valid ceiling and good ones are already at hand. The solver keeps 16 price vectors, called lanes ([`Lanes`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1881-L1891)): the prices of the current node, and 15 older ones. When new prices come in, they replace the lane that has not ruled anything out for the longest time ([`set_lane`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1892-L1906)). A set of accessories is ruled out as soon as its worth is too low in one lane ([`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1966-L2140)).

Most of this work is finding a last accessory for the ones already chosen ([`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2059-L2092)). In every lane, 64 thresholds divide the range of worths, and for each threshold a bitmap marks the accessories that reach it ([`row_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2035-L2047)). What the build still lacks in a lane is rounded down to the next threshold. The accessories that reach it in all 16 lanes are the bitwise AND of 16 bitmaps, computed for 512 accessories at a time, with the lanes that rule out the most first. Only the accessories left after that are compared by number, in 32-bit floats. Conversion to 32 bits rounds the worths up and the thresholds down ([`float_above` and `floats_below`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L251-L258)), so neither test ever rejects a piece that the exact one would keep. Pieces that pass are tested again in double precision ([`passes`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1943-L1947)).

### Step 4: the jewels

With all pieces fixed, only the jewels are open ([`leaf`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2164-L2219)). A set of pieces is skipped if an earlier set with the same totals has already failed ([`sum_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1513-L1539)). For the others, the jewels are first counted and only then placed.

**Counting.** A fused jewel consists of two halves, and apart from rounding each half adds the same whatever it is fused with. For $S$ sockets the solver therefore goes through multisets of $2S$ halves, of which there are few kinds: 14 in aledeph's bounty ([`make_halves`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2274-L2300)). The search is depth-first. It turns back when a lane or a single rule can no longer be satisfied ([`count_once`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2349-L2490)). Complete multisets are then paired up into real jewels, with the loss from rounding ([`pair_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2391-L2419)).

**Steps.** Jewels cannot supply arbitrary amounts. The totals they can add to a rule form a discrete set, up to scaling a numerical semigroup ([table](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1243-L1251)). If a rule still lacks $d$, the jewels bring at least the smallest attainable $d' \ge d$. The excess is of no use, and the ceiling drops by $\lambda_i (d' - d)$ ([`waste_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2152-L2158)).

**Placing.** The surviving counts are distributed over the slots ([`fill_slots`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2633-L2643)). Each slot is evaluated with the site's own arithmetic, in every order of its jewels that shows something different ([`ways_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2542-L2626), [`fill_from_list`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2646-L2712)). A completed build is scored once more by the full engine and checked against all rules before it is accepted ([`finish`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2789-L2809)). If counting takes too many steps, the set [counts as possible](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2321) and the placing decides.

### Step 5: the hunt

When the rules are tight, builds that meet them are rare, and the descent from the ceiling takes long to reach the first one. After 0.25 seconds half the threads therefore switch to simulated annealing ([`Hunt`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2932-L2994), [`anneal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2834-L2892)). A state is a complete set of pieces. Its score is how far its lowest ceiling over the 16 lanes lies above the target, after the deduction for jewel steps. A move swaps one piece, a worse state is accepted with probability $\exp(\Delta / t)$, and the temperature $t$ falls from 0.3 to 0.03 over 300,000 moves, in units of one jewel. Every new state with a positive score goes to step 4, with a limit on the number of attempts. Once no better build has turned up for a while, these threads return to the proof. A build found this way raises the target of the proof and has no other influence on it.

### The outer loop

The target starts at the ceiling and drops, in growing steps, until some build reaches it ([`solve`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2996-L3014)). A round that finds nothing at the target $T$ lowers the ceiling to $T - 1$. A build with goal $v$ raises the target to $v + 1$ for all threads [at once](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2806), so the round that finds a build ends only when nothing better is left. A second search then looks for the most EP among the builds that tie ([`best_build`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L3023-L3049)).

### Where to find it in the code

| Step | C++: `search.hpp` | Python: `ao_bounty_solver.py` |
|---|---|---|
| Model | [`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L81-L88), [`prepare`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L534-L570), [`make_variants`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L634-L698) | [`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L507-L513), [`columns`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L607-L698) |
| Ceiling | [`find_prices`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1004-L1069), [`Simplex`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L297-L359), [`scan`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1100-L1134) | [`pooled`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L732-L878), with [HiGHS](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L842-L843) for the prices and [SCIP](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L881-L898) for whole numbers |
| Sieve | [`shortlist`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1188-L1322), [`thin_pieces`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1453-L1507) | [reduced costs](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L848), [shortlist](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L959-L961), [`outclassed`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L706-L728) |
| Branching | [`process`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1730-L1811), [`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1966-L2140) | [`exact`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L949-L1166), a model for the CP-SAT solver |
| Jewels and rounding | [`count_once`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2349-L2490), [`ways_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2542-L2626) | [`exact`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L949-L1166), [`Noise`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L910-L946) |
| Hunt | [`anneal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2834-L2892) | none |
| Outer loop | [`solve`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2996-L3014) | [`best_build`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L1217-L1296) |
| Final check | [`check`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L126-L158) | [`check`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L1187-L1205) |

## What "proof" means here

"Proven, nothing beats it" stands for this claim:

> Among all builds that the site's data allows, this one meets every rule, and no build that meets every rule has a higher goal.

The first half needs only a witness, and the link opens it. The second half is a statement about every build. There are finitely many, so in principle a proof by exhaustion settles it.

### Plain exhaustion

The naive approach to this combinatorics problem would simply be a proof by exhaustion, but the numbers make it hopeless. Count two builds as different when an item, its level, its modifier, its enchant or one of its jewels differs, and ignore the order of accessories and of jewels within an item. Then the number of builds, before any rule on stats, is:

| | All levels and jewel tiers | Highest level and Perfect jewels only |
|---|---|---|
| Default search | $2.6 \times 10^{81}$ | $1.2 \times 10^{51}$ |
| aledeph's bounty | $2.6 \times 10^{85}$ | $1.3 \times 10^{55}$ |

The observable universe has roughly $10^{80}$ atoms. At a billion builds a second, the default search would take $8 \times 10^{64}$ years, and the universe is $1.4 \times 10^{10}$ years old. Even the smallest number in the table would take $4 \times 10^{34}$ years. ([`tests/count.cpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/tests/count.cpp#L15-L52) does the counting, and a separate count in Python agrees. For aledeph's bounty it ignores that some class gear cannot be worn together, so that count is slightly too high.)

### What it does instead

It is still a proof by cases. A case, however, is an enormous set of builds, and one inequality closes it without looking at any build in it.

**The ceiling.** Let $g(x)$ be the goal of a build $x$, and let the rules be $r_i(x) \ge b_i$. Pick any prices $\lambda_i \ge 0$. For every build that meets the rules, each $r_i(x) - b_i$ is at least 0, so

$$g(x) \le g(x) + \sum_i \lambda_i \bigl(r_i(x) - b_i\bigr). \qquad (3)$$

Stats add up over the pieces, so the right side splits into one term per piece and a constant. With every socket holding the best jewel at these prices, the term of a piece $p$ is at most its worth $v(p)$ from equation (1). Hence

$$g(x) \le U(\lambda) = \max_{\text{chest}} v + \max_{\text{legs}} v + \max_{\text{3 accessories}} v - \sum_i \lambda_i b_i, \qquad (4)$$

with one more maximum if shields are allowed. Working out $U(\lambda)$ takes one pass over the pieces, not over their combinations. This is weak duality, and the method is known as Lagrangian relaxation. A linear program looks for the prices that make $U(\lambda)$ small, but the proof does not depend on it. The solver computes $U(\lambda)$ from the prices itself, and inequality (4) holds for all $\lambda \ge 0$. Bad prices give a useless ceiling, never a false one.

**A numerical example.** The default search asks for the most Power with Defense ≥ 1000, Dexterity ≥ 200, Size ≥ 200 and EP > 1100. Let a point of Defense be worth 0.0993 Power, Dexterity and Size 0.303 each, and EP 0.0346. At these prices, jewels included,

- no chest piece is worth more than 81.81, and no leg piece more than 69.41,
- the best amulet is worth 70.60, and no other accessory more than 69.41.

The player can wear one amulet, so a build is worth at most 81.81 + 69.41 + 70.60 + 69.41 + 69.41 = 360.64. The rules cost 0.0993 · 1000 + 0.303 · 200 + 0.303 · 200 + 0.0346 · 1100 = 258.56. So every build that meets the rules has Power ≤ 102.08. That is one pass over 582,274 pieces, and a statement about all $10^{81}$ builds. The best one turns out to have 101.3.

**The sieve.** If a build must contain the piece $p$, replace the maximum for its slot by $v(p)$. The ceiling drops by exactly the cost $c(p)$ from equation (2). If it drops below the target, no build with $p$ reaches the target, and $p$ is out for good. At the prices above and a target of 101.3, that leaves 120 of the 582,274 pieces.

**Exchange.** If $p$ is at least as good as $q$ in the goal, in every rule and in sockets, then swapping $q$ for $p$ never makes a build worse, so $q$ can go. For accessories it takes three such pieces, since two of them may be in the build already. The same argument applies to a pair of pieces that exchange enchants or modifiers. An exchange is made only if it raises a [fixed rank](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L512) of the two pieces. A build can therefore not return to an earlier state, and since there are finitely many builds, a sequence of exchanges ends at a build that is at least as good and has no such pair.

**The cases.** What is left is split by the piece in one slot. Every case gets its own prices, its own ceiling and its own sieve, and is split again by the next slot. The cases cover everything, because each build has exactly one chest piece or none, and so on. A case is closed when its ceiling is below the target. Where all pieces are fixed, only the jewels are open, and those few combinations are gone through directly, with the same kind of ceiling cutting the search short.

So this is exhaustion after all, but over about 220,000 cases for aledeph's bounty instead of $10^{85}$ builds. Every one of them has prices of its own, and many end in a quick run through the last accessories at the prices in the lanes. The proof of the four color theorem has the same shape: general arguments reduce the claim to finitely many cases, and a computer checks those.

### What it rests on

- **The site's numbers.** The claim is about the site's data and formulas. If the game behaves differently, the proof says nothing about the game. One such difference is known. The data gives the shields of level 100 a jewel socket, although jewels in shields and weapons only change a color in the game. The solver followed the data until a socketed shield was noticed in one of its answers, and it now gives shields no jewels ([`engine.hpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/engine.hpp#L704), [`ao_bounty_solver.py`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/python/ao_bounty_solver.py#L177)).
- **Rounding.** The site rounds each item's stats down to 0.1. The solver applies the same rounding to every piece, and where less is better, such as with a maximum, the ceiling allows for the further 0.1 that float noise can take off. The solver itself calculates in double precision. Goals are whole numbers, and a case is closed only if its ceiling is at least a thousandth of a unit below the target ([`slip`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L814), [`bar_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1963)). The rounding error of a ceiling, a sum of fewer than 128 products, grows with the prices. Where a bound on it exceeds half of that margin, the excess is added to the ceiling ([`noise_at`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L456-L461)). This is an error analysis by hand, not formal interval arithmetic.
- **A fingerprint.** Sets of pieces with equal totals are recognized by a random linear combination of the totals modulo $2^{128}$ ([`sum_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1513-L1539)). Two different totals could in principle share one. For a million sets, and with the generator's output taken as random, the probability of that is below $10^{-14}$.
- **The program.** The search has not been checked by a proof assistant, so without a [certificate](#a-proof-checked-in-lean) the code, the compiler and the processor have to be trusted. The reasons to trust them are in the tests: on thousands of small random problems, where plain exhaustion is possible, both give the same answer. On the full item list, so does Gambit's Iteration, which uses other solvers. That matters, because the brute-force test has caught versions that said "proven" and were wrong, among them [published ones](#checks).

In a mathematician's terms: the lemmas above are proved, and the case analysis is computer-assisted. It is unverified for an ordinary search, and formally verified for one with an accepted certificate. If the time runs out before every case is closed, or if a single slot has more than a million candidate fillings ([`most_ways`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L407)), the solver says "best found, not proven" and prints the ceiling it has so far.

### A proof checked in Lean

With `--certificate FILE` the solver also writes down a proof of its answer. A separate program reads that file and either confirms it or refuses it. This program is written in [Lean 4](https://lean-lang.org), a proof assistant, and Lean has checked a proof that it is right:

```lean
theorem accept_sound (h : accept d a claim c = true) : claim.True d a
```

Here `d` is the site's data, `a` the question, `claim` the answer and `c` the certificate. There are three kinds of answers ([`Claim`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Rules.lean#L123-L129), [`accept_sound`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Answer.lean#L131)):

- **This build is the best one.** It is allowed and meets every rule ([`Legal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Rules.lean#L100-L116)), and no other such build has a higher goal.
- **No build has a goal above this number.** `--curve` gives such ceilings, and its file holds one certificate for each.
- **No build meets these rules.**

Nothing is assumed about the certificate or about the C++ code that wrote it. A mistake in the search can lead to a refused certificate, but not to an accepted false one.

```bash
make proof                                   # needs elan, the installer of Lean
./ao_solver --certificate best.txt
proof/.lake/build/bin/check_proof ao_gear_equipment.bin best.txt
```

```
VERIFIED: the build is allowed, and no allowed build has a goal above 101.3
```

**What a certificate says.** Nearly all of it is inequality (4). The goal is treated as one more rule, namely that it has to be higher than that of the build, and the claim is then that no build meets all rules. A certificate starts with prices for a first pass over all pieces, which the checker lists itself from the site's data ([`scan`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Pieces.lean#L370)). Jewels that are too weak at these prices are left out as well ([`chances`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Check.lean#L77)). The rest is split into cases, in which a piece is either worn or left out ([`Tree`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Cases.lean#L560), [`check_sound`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Closed.lean#L1578)). Each case starts with what is known from the one before it, namely by how much every open piece falls short of the best one at up to four sets of prices. That alone rules out many pieces, so new prices are needed less often. The last slot is filled in all ways at once: its pieces are divided into smaller and smaller groups, and a combination of groups is dropped as soon as one set of prices shows that it is too weak ([`takeAll`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Cases.lean#L528)). This leaves builds in which only the jewels are open. The certificate shows that no jewels complete them ([`checkGems`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Cases.lean#L666)). Such a proof also covers every other build with at most as many sockets whose pieces bring no more of anything, so it is written down once and then referred to.

**Where prices are not enough.** The ceilings count the stats of a slot before the site rounds them down, so a build that falls short of a rule by less than that rounding stays open. For such a case the checker goes through all ways to put jewels in one piece after another, in every order, with the site's own rounding ([`fillExactly`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Fills.lean#L185)). Before that it tries the same with the ceilings alone for the Atlantean pieces, because their jewels decide which stat Atlantean gives. Rules in which warding or insanity counts against a build, such as an EP maximum, are split in two at the point where the site stops counting them ([`ruleSets`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Asks.lean#L118)).

**Arithmetic.** The checker computes in whole numbers, so its own ceilings have no rounding error. The site's arithmetic is modelled as it is, with every sum and product rounded to a double ([`rnd`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Float.lean#L24)) and every slot rounded down to 0.1, and the bounds for it are part of the proof ([`slot_bounds`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Bounds.lean#L290)). Exchanges and fingerprints do not occur.

**What it covers.** All 19 test searches and aledeph's bounty have a certificate that the checker accepts. The times are from a cloud machine with 4 cores at 2.3 GHz, not from the laptop above:

| Search | Best goal | Cases | Size | Solving and writing | Checking |
|---|---|---|---|---|---|
| (no options) | 101.3 | 365 | 33 KB | 0.5 s | 0.9 s |
| `--level 100` | 167.1 | 1 | 1 KB | 0.2 s | 0.5 s |
| `--goal Power` | 290 | 1 | 1 KB | 0.3 s | 0.7 s |
| `--goal Power=2 Defense=0.1` | 569.04 | 1 | 1 KB | 0.3 s | 0.7 s |
| `--bounty --max Size=250` | 101.3 | 369 | 33 KB | 0.6 s | 1.0 s |
| `--tier Grand` | 53.1 | 421 | 38 KB | 0.5 s | 1.8 s |
| `--goal Defense --min Power=100 Haste=100` | 1798.9 | 113 | 18 KB | 0.5 s | 0.7 s |
| `--shields` | 142 | 385 | 32 KB | 0.6 s | 6.3 s |
| `--class-gear` | 116 | 207 | 20 KB | 1.1 s | 4.0 s |
| `--warded` | 121.7 | 388 | 49 KB | 1.0 s | 8.0 s |
| `--drawback` | 180.1 | 738 | 120 KB | 0.7 s | 0.9 s |
| `--insanity 1` | 111.2 | 2,021 | 179 KB | 0.7 s | 6.9 s |
| `--insanity 3` | 130.1 | 2,162 | 227 KB | 0.7 s | 6.0 s |
| `--insanity 5` | 130.1 | 3,004 | 337 KB | 0.7 s | 1.0 s |
| `--shields --class-gear --drawback --warded` | 213.4 | 692 | 64 KB | 2.0 s | 2.7 s |
| `--shields --class-gear --drawback --insanity 5` | 261.1 | 2,361 | 176 KB | 1.2 s | 1.5 s |
| `--goal EP` | 1261.37 | 167 | 5 KB | 0.4 s | 5.0 s |
| `--goal EP --max Dexterity=150 Size=150 Range=150 Haste=150 Resistance=150 Regeneration=150 Pierce=150` | 1261.37 | 30,799 | 621 KB | 0.9 s | 13 s |
| `--curve` | 20 ceilings | 13,583 | 1.3 MB | 3.6 s | 18 s |
| [aledeph's bounty](#what-can-be-asked) | 144.6 | 107,042 | 16 MB | 75 s | 213 s |

Beyond these, 118 random questions mixed goals, minimums, maximums, levels, jewel tiers, class gear, shields, drawback, insanity and warding, with 40 seconds each and four at a time on that machine. The solver wrote 110 certificates. The checker accepted 109 of them and was stopped on the last after 100 seconds. For the other eight there was no certificate: twice the time ran out, and six times there were too many ways to fill the sockets.

**What is not covered.** A certificate covers the goal, not the choice by EP among builds that tie. With class gear, Spirit gear is taken to have its full strength, as in the search. Writing a certificate can take much longer than finding the answer, and it has to finish within what the search leaves of the time given with `--time`. The solver also stops if every piece of a build can be filled in more than 200,000 ways that the prices allow, because the checker would take too long. This happens mostly where Defense matters and many builds fall short only because of the site's rounding, as with `--goal Defense --min Power=49 --insanity 2 --class-gear --shields`. If there is no certificate, the solver says so, and the answer is as proven as before, but only by the C++ code.

**What is still taken for granted.** The rules in [`Rules.lean`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Rules.lean), and the site's formulas and arithmetic in [`Site.lean`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Site.lean) and [`Float.lean`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Float.lean), have to say what is meant. No proof can show that. The programs that read the site's file and the certificate are not proved either ([`Read.lean`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/Read.lean), [`File.lean`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/proof/BuildProof/File.lean)), which is why the checker prints the question and the answer as it understood them. Beyond that, the claim rests on Lean: its kernel for the proof, and its compiler and runtime for running the checker. The proof uses only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). Three tests support the parts that cannot be proved:

| Check | Result |
|---|---|
| Stats and EP of 1,300 builds scored by the site, against the formulas in Lean | Identical |
| 24,000 random builds, about 41% of them allowed, with class gear and forced items among them, judged by the rules in Lean and by the solver's [`check`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L126-L158) | Same verdict for all |
| 43 altered copies of the certificates of two searches: another claim, looser rules, lower prices, cases that are left out or closed without a reason, jewels that are left out ([`tests/certificates.py`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/03e476076440/tests/certificates.py#L30-L74)) | All refused |

An earlier round of the second test showed two differences. The solver's `check`, a last look at a finished build, does not object to an item in the wrong slot, or to a faction together with a modifier other than Atlantean. The rules in Lean do, and the search never makes such builds. The 24,000 builds contain neither.

## Versions

| Version | What it is | 19 test searches | aledeph's bounty |
|---|---|---|---|
| First Contact Iteration | Python, not universal: one bounty, the most Power under four rules. In `python/` | cannot do most of them; 17 s for the first | cannot do it |
| Gambit's Iteration | Python: any goal and any rules. In `python/` | 44 min | 12 min: 63.6 Power, no proof |
| Glass' Iteration | C++: a rewrite with its own search instead of general solvers | 2.3 s | 1 min 43 s |
| Glass' Segmented Iteration | C++, checked against the compiler's assembly | 1.9 s | about 40 s |
| Syme's Iteration | C++ with a faster search and four mistakes corrected: the current and final version | 1.8 s | about 16 s |

**First Contact Iteration.** It handed the whole problem to general solvers: HiGHS for the ceiling and for the shortlist of pieces, CP-SAT for the build. The target started at the ceiling and dropped until CP-SAT found a build that reached it. That was enough to prove a best build for one bounty in 17 seconds. [`python/first_contact.py`](python/first_contact.py) contains the original code, with only a note and the file name in its description changed. It predates the correction for shields, so its ceiling for "shields allowed", 150.02 Power instead of 142.16, still counts a jewel socket in the shield.

**Gambit's Iteration.** Eight features made it work for any rules: player levels, EP as a goal, class gear and shields, insanity, maximums, forced and banned items, weighted goals and lower jewel tiers. HiGHS finds the prices, SCIP the ceiling in whole numbers, and CP-SAT the build. It remains in the repository because it searches with other software than the C++ versions, which makes it a good check.

**Glass' Iteration.** Nearly all of Python's time went to the general solvers, so a plain translation would have gained little. This version has its own search, which knows what a build looks like. It is the one described above, without what the two later versions changed.

**Glass' Segmented Iteration.** The [first session](#finding-the-time) of optimization brought no new ideas about builds, only about processors, and took aledeph's bounty from 1 min 43 s to about 40 s.

**Syme's Iteration.** The [second session](#second-session) changed the search as well. Bitmaps find the last accessory, mirrored pairs of pieces are left out, and the choice among equally good prices is fixed. The time for aledeph's bounty went from about 40 s to about 16 s. The checks of that session also found [four mistakes](#checks) in the C++ version before it, which are corrected in this one.

Times are for the laptop above, with nothing else running. With Syme's Iteration, aledeph's bounty takes 12 to 17 seconds, depending on how warm the laptop is. Python stops searching after 10 minutes unless told otherwise. The answers are those under the corrected [rule for shields](#what-it-rests-on), and the C++ versions, aledeph's bounty and all searches with `--shields` were timed after that correction.

| Search | Gambit's Iteration (Python) | Syme's Iteration (C++) |
|---|---|---|
| (no options) | 28 s | 50 ms |
| `--warded` | 20 s | 51 ms |
| `--insanity 1` | 406 s | 100 ms |
| `--class-gear` | 42 s | 87 ms |
| `--shields` | 36 s | 62 ms |
| `--drawback` | 115 s | 99 ms |
| `--goal EP` | 12 s | 16 ms |
| `--goal EP --max Dexterity=150 Size=150 Range=150 Haste=150 Resistance=150 Regeneration=150 Pierce=150` | 99 s | 554 ms |
| `--goal Defense --min Power=100 Haste=100` | 14 s | 25 ms |
| `--goal Power` | 11 s | 10 ms |
| `--level 100` | 10 s | 9 ms |
| `--goal Power=2 Defense=0.1` | 11 s | 10 ms |
| `--bounty --max Size=250` | 72 s | 172 ms |
| `--tier Grand` | 21 s | 46 ms |
| `--curve` | 115 s | 95 ms |
| `--insanity 3` | 125 s | 80 ms |
| `--insanity 5` | 614 s, no proof | 90 ms |
| `--shields --class-gear --drawback --insanity 5` | 602 s, no build found | 109 ms |
| `--shields --class-gear --drawback --warded` | 281 s | 116 ms |
| **All 19** | **44 min** | **1.8 s** |

## Optimization sessions

Gambit's Iteration had gotten all builds correct, as far as was known then, but took an extremely long time to search for builds that had lots of parameters, such as aledeph's bounty above. The goal then was to make the solver as fast as possible, up to and including assembly.

### Rewriting

Going from general solvers to a search built for this one problem is the step from minutes to milliseconds. The stat math was ported first and checked against 1,300 builds scored by the site itself. Then came the ceilings, the sieve, the 16 sets of prices, the jewel counting and the hunt.

The gain comes from structure that a general solver has no way to know. The program for the prices has at most 48 rows, however many pieces there are. Prices found for one case give valid ceilings in every other case, so they can be reused instead of recomputed. Sets of pieces with equal totals are interchangeable, so only one of them has to be examined.

### Finding the time

This section and the next three describe the first session, which led to Glass' Segmented Iteration, and their links lead to the code of that time. The binary then had about 139,000 instructions. To see which of them the time goes to, a sampling profiler recorded the program counter after every millisecond of CPU time. For aledeph's bounty this gives 136,788 samples:

| Function | Task | Share of CPU time |
|---|---|---|
| [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658) | looks for a last accessory | 23.0% |
| [`find_prices`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L833-L888) | finds the prices of a case | 22.2% |
| [`anneal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2374-L2432) | the hunt | 16.1% |
| [`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1569-L1700) | the rest of the accessory search | 8.1% |
| [`process`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1368-L1442) | branching | 6.3% |
| [`Fills`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L702-L816) | the best jewels for Atlantean pieces | 4.8% |
| All others | | 19.5% |

### Assembly

The samples were then laid over the disassembled binary. The compiler's assembly for [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658), then the hottest function, is in [`docs/assembly/find.s`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s), with every group of instructions under the C++ line it was made for. [`docs/assembly/listing.py`](docs/assembly/listing.py) produces that file. This is its innermost loop, which goes through the accessories 16 at a time ([C++](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1645-L1647), [assembly](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s#L100-L120)):

```asm
.L2:
    vmovaps (%rbx,%rcx,4),%zmm0         # the best worth among these 16 pieces, in each of the 16 lanes
    mov %ecx,%r9d
    vcmplt_oqps %zmm2,%zmm0,%k0         # is it below what is needed? One bit per lane
    kortestw %k0,%k0
    je .L6                              # in no lane: look at the 16 pieces themselves
    kmovb %k0,%edi
    and $0x1,%edi
    jne .L4                             # in lane 0, by which the pieces are sorted: nothing further on is better
    lea 0x10(%rcx),%r9d
.L3:
    add $0x10,%rcx                      # the next 16 pieces
    mov $0xffff,%r12d
    cmp %eax,%r9d
    jl .L2
```

Reading such listings led to four changes. The instructions themselves were already close to minimal. The time went to loading data, to comparisons that one stored maximum could replace, and to calls.

- **Memory layout.** Values that are used together now sit together. Glass' Iteration stored the 16 lanes of the first 16 pieces, then the 16 lanes of the next 16, so a scan through one lane touched only every 16th cache line. Each lane is now contiguous (`V16` in [`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1569-L1700)), and the scan reads consecutive lines. The fields that the inner loops need of a piece moved from a record of 528 bytes ([`Cand`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L404-L410)) to one of 16 bytes ([`Brief`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L438)).
- **One comparison for 16 pieces.** For every 16 pieces the best worth in each lane is stored as well ([`tops`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1612-L1616)). If that is too low in any lane, all 16 are ruled out. This is the loop above: 13 instructions and one cache line for 16 pieces in 16 lanes. Only when no lane rules the 16 out are they compared one by one, a lane at a time, starting with the lane that succeeded last ([assembly](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s#L145-L164) for one lane; the compiler unrolled all [16](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s#L145-L463)).
- **A table in one cache line.** What an Atlantean piece can gain from its jewels is needed for every piece and lane. For up to three missing stats, the answers for all numbers of sockets now fit in 64 bytes ([`Few`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L753)).
- **Rounding.** Conversion to 32 bits has to round in a safe direction. The original code called `nextafterf` from the math library for each number. AVX-512 can round up or down as part of the conversion, so a single `vcvtpd2ps` with the suffix `{rd-sae}` or `{ru-sae}` now does this for eight numbers ([C++](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L222-L235), [assembly](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s#L72-L74)).

Together with smaller changes, such as loading pieces into the cache shortly before they are needed, they took the hardest part of aledeph's bounty from 10.2 to 4.5 seconds on one thread, and the whole search from 1 minute 43 seconds to about 40 seconds. Both versions were timed with the corrected rule for shields.

**One list for all threads.** Some sets of pieces take millions of steps before it is clear that no jewels complete them. The search keeps a list of these, but each thread used to have its own, so several threads could repeat the same expensive case. In one search (`--set Haste=60 --max Haste=60 --shields --class-gear --drawback 10`) more threads therefore made the proof slower. It took 26 to 27 seconds with two threads, and more than 90 with eight. Now all threads [share one list](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/241bcd93ec1a/search.hpp#L1267-L1274), and eight threads need 10 to 11 seconds (three runs each, without the check of ties on EP). The time of aledeph's bounty did not change.

### Assembly by hand

Whether hand-written assembly beats the compiler was tested on both loops of [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658) ([`docs/assembly/by_hand.patch`](docs/assembly/by_hand.patch)). The listing does leave something to improve. For every lane the compiler computes the same `andn` twice, and it moves each mask from a mask register to a general one. The hand-written version narrows the set of 16 pieces inside the mask register with a masked `vcmpps`. It needs 9 instructions instead of 13 for 16 pieces in the first loop, and 10 instead of 12 per lane in the second.

All variants were timed on one pinned thread, on the hardest part of aledeph's bounty (12,146 branches), four times each. All of them examined exactly the same cases.

| Variant | Mean time | Against the compiler |
|---|---|---|
| Compiled C++ | 4.50 s | |
| First loop in assembly | 4.42 s | 1.8% faster |
| Second loop with the masked compare, as a compiler intrinsic | 4.45 s | 1.2% faster |
| Both loops in assembly | 4.46 s | 0.9% faster |

The order was the same in all four rounds, and the times of one variant differed by about 1% between rounds. The gain is therefore probably real, but it is less than a second on the whole search, which itself varies by several seconds from run to run. The solver keeps the C++ version. The assembly runs on AVX-512 processors only, so there would be two versions of the most delicate loop to test. That up to 31% fewer instructions save so little suggests that the loop is limited by the data it reads and not by the number of instructions.

### Attempts

| What | Effect |
|---|---|
| Both loops of [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658) in hand-written AVX-512 assembly | At most 1.8% faster, see above. Not used |
| The same for the loop before the changes to the memory layout | 1 to 2% slower than the compiler |
| That loop in unrolled intrinsics | No difference |
| `-mprefer-vector-width=512` | 1.6% faster, so it is on |
| Profile-guided optimization | 2.5% slower |
| `clang++` 23 instead of `g++` 16 | 8% slower on the hardest part, no difference on the 19 searches |
| `-O2` instead of `-O3` | 14% slower |
| A linear program for each accessory that takes long | Slower. It looked 25% faster at first, because of a bug that skipped builds |
| A second, coarser table over the accessories, and sorting similar ones together | No difference |
| Testing single accessories at all 16 prices up front | Slower: it removes only 1% of them |

These percentages were measured on aledeph's bounty before the rule for shields was corrected, except for the first. For the most part, then, the compiler wins. What helped was reading its output and giving it better data to work with.

### Second session

The profile above shows where the time went after the first session: to the last accessory, and to the prices of each case. The second session, which led to Syme's Iteration, tried about a dozen further ideas on both, most of them changes to the search and not to its instructions. These were kept:

| Change | Effect |
|---|---|
| Small changes, such as a cheap comparison before a sort, and values that are computed once instead of twice | 6.6% less time |
| Columns of earlier linear programs [tried first](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1705-L1714) | 6.3% less |
| Bitmaps for the last accessory ([`row_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2035-L2047), [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2059-L2092)) | 14.1% less |
| Worths of accessories as 32-bit floats throughout, recomputed only in lanes with new prices ([`lane_row`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1908-L1917)) | 13.0% less |
| Lanes that rule out the most are tested first | 9.2% less |
| Mirrored pairs of pieces are left out ([`drop_outdone`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L1361-L1388)) | 23.6% less |
| Jewels are priced eight at a time, from a table with one row per rule ([`Tall`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L476-L497)) | 8% fewer instructions |
| A deliberate choice [among equally good prices](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L307) | See below |
| `-fno-math-errno -fno-trapping-math` | 1.3% fewer instructions |
| All hunting threads return to the proof, where one used to go on | 3.5% less time on six long searches |

The first six rows give the time of the final round of aledeph's bounty on eight threads, each compared with the version before it. The others were measured on parts of several long searches.

**Equally good prices.** Late in the session the measurements contradicted each other: a faster way to price the jewels, which computes the same numbers, made the proof 12% longer. Many of the linear programs have several optimal solutions, and the last bit of a rounding error decided which of them came out. All of them give the same ceiling for the case itself, but they differ in how much they rule out further down. On the most expensive parts of the search, the amount of work varied by a factor of up to two. A comparison of two versions could therefore show a gain or a loss of 10% that had nothing to do with the change. Lowering every need by a millionth inside the simplex method removes the ambiguity. Any factor between $10^{-9}$ and $10^{-2}$ has the same effect, and raising the needs instead makes the proof longer. Together with the table for the jewels, this took the proof of aledeph's bounty from 312 to 257 billion instructions. It also made versions comparable again.

**The assembly of the new loop.** The compiler's output for the new [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2059-L2092) is in [`docs/assembly/find.s`](docs/assembly/find.s). Its innermost loop combines the bitmaps of the first eight lanes for 512 accessories:

```asm
.L12:
    vmovdqa64 (%rsi,%rax,1),%zmm0       # one bitmap row: 512 accessories, one bit each
    mov 0x80(%rsp),%rcx
    vmovdqa64 (%rdi,%rax,1),%zmm1
    vmovdqa64 (%r8,%rax,1),%zmm4
    vpternlogq $0x80,(%rcx,%rax,1),%zmm0,%zmm1      # AND of three rows
    mov 0x40(%rsp),%rcx
    vmovdqa64 (%r10,%rax,1),%zmm0
    vpternlogq $0x80,(%rcx,%rax,1),%zmm4,%zmm0      # AND of three more
    mov 0x130(%rsp),%rcx
    vpandq (%rcx,%rax,1),%zmm0,%zmm0                # the seventh
    mov 0x120(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm0,%zmm1      # the eighth, and both halves together
    lea 0x1(%rdx),%ecx
    vptestmq %zmm1,%zmm1,%k0
    kortestb %k0,%k0
    jne .L16                            # some accessory is good enough in all eight lanes: on to the other eight
    mov %ecx,%edx
    add $0x40,%rax                      # the next 512
    cmp %ecx,0x11c(%rsp)
    jne .L12
```

The C++ code has seven ordinary ANDs. The compiler merged six of them into three `vpternlogq`, which combine three rows each. The [loop of the first session](#assembly) needs 13 instructions to rule out 16 accessories, and this one 20 for 512 if the first eight lanes are enough. What is left to improve by hand is four loads of addresses that did not fit into registers, which matter little next to the loads of the rows. The loop was therefore not rewritten in assembly.

These ideas did not help, or not enough to be kept:

| What | Effect |
|---|---|
| Lists of the accessories that can still be worn with the ones chosen | No difference |
| Remembering which pairs of pieces may be left out | No difference. The test is about as fast as looking up its answer |
| Testing pairs only after the ceiling of a case is known | No difference |
| Eight pieces priced at once | 0.9% fewer instructions, no less time |
| Stopping a linear program once its prices are good enough | 0 to 2% more instructions. It looked 2.5% faster before the choice among equal prices was fixed |
| Trying the last prices on the next piece before a new linear program | 17 to 155% more instructions: fewer cases, but worse prices for those that stay open |
| Fewer hunting threads in the search for ties | Half as fast on one search |
| jemalloc or tcmalloc, separate cache lines for the threads | No difference |
| Large memory pages | Not tried: only 0.3% of the time goes to page table walks |
| `-O2` instead of `-O3` | 7 to 8% slower |

### Checks

A fast wrong answer is worthless, so every version went through brute force on thousands of small random problems ([`tests/fuzz.cpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/tests/fuzz.cpp#L19-L180)). That caught two mistakes that no ordinary search had shown. In the first, a rounding slip could let a slightly worse build win a tie on EP. The second was older and worse: the site stops counting warding at 6 and insanity at 5, and the sieve did not, so it could throw out the best build of a set with a lot of warding. The brute-force test now makes plenty of those. The code from before the correction gets 39 of about 840 wrong, the corrected one none.

Neither the brute force nor the Python version could have caught the jewels in shields, because all of them read the same data. That mistake was found by a person reading a build. After the correction, 14 of the 19 test searches have a different answer, namely those where shields are allowed or priced, and all checks were repeated. Brute force confirmed 4,581 answers and refuted none. Of 20 random searches on the full item list, Python and C++ agree completely on 14. In the other six Python's result is weaker, with a higher ceiling or no proof within its minute, and none contradicts the C++ version.

A longer run of three and a half hours then looked for false proofs in particular. It found none:

| Check | Result |
|---|---|
| Stats, EP and class of 3 million random builds, scored by the site's own code and by the solver | Identical |
| Brute force on small random problems | 30,242 answers right. Two searches hit the test's limit of 30 seconds and were right with more time |
| A separate program, not included here, that attacks proven answers on the full item list, among other things by climbing from random builds and by solving the problem in parts | 468 answers attacked, none refuted |
| 56 new random searches with both the C++ and the Python version | 42 agree completely. In the other 14 Python never found a better build |
| HiGHS, a general solver for integer programs, asked for anything better than the C++ answer | 38 answers confirmed, 18 undecided after 2 to 8 minutes, none refuted |

The run did reveal two gaps in the output, which are closed. First, neither version said so when the time ran out before all ties on EP were checked, or before a ceiling under "Drop one rule" was final. Second, with a minimum for EP above its maximum, the C++ version searched until its time ran out. It now reports at once that no build exists.

The tests were repeated after the threads began to share a list, with 14,280 further brute-force answers and none wrong. That round found a mistake in the Python version. Under a maximum on a stat, it could miss the build with the most EP among those with the same goal, without saying so. The goal itself and its proof were not affected. Of 41 searches designed to trigger the mistake, one did, by 63 EP. With the [correction](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/b4084bbdb205/python/ao_bounty_solver.py#L1191-L1195) none does.

The second session tightened these checks and found four mistakes in the C++ version published before it, Glass' Segmented Iteration. Three of them could make it call a build proven although a better one exists:

- **A goal that goes up in the meantime.** The ceiling for a set of pieces is rounded for the goal known at that moment, and the ways to fill its slots may waste what the ceiling leaves above that goal. If another thread found a build in between, the allowance was measured from the new goal, although the ceiling still contained the rounding for the old one. Good builds could then be dropped. `--insanity 4 --goal Power --level 160 --min Resistance=74 Range=78 Defense=354 --shields` gave 279.6 Power as proven in 7 of 60 runs, and 280.1 in the others. The allowance is now [measured from the goal that was used for rounding](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2639), and all of 320 runs give 280.1. The brute-force test had missed this because it depends on the timing of the threads. It now repeats every search with a goal that [goes up at the critical moment](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/tests/fuzz.cpp#L414), and with that finds the old mistake within half a minute.
- **The price of open sockets.** While slots are filled one by one, the solver checks whether the remaining ones can still make up for what is missing. The sockets of Atlantean pieces were priced by the best jewel that ordinary pieces can use. If the pieces are all Atlantean, there may be no such jewel in play, and the price was 0. They now have [a price of their own](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/search.hpp#L2748-L2749).
- **Negative stats of Atlantean pieces.** A negative stat counts as missing if the jewels bring it to exactly 0. Neither the C++ nor the Python version knew that. Of 1,424 random searches on the full item list that allow insanity, it changed the answer to four. All four better builds were entered on the site, which gives the same stats. The largest difference was 748.2 instead of 739.2 Dexterity, for `--insanity 4 --goal Dexterity --min Haste=74 Size=186 Regeneration=34 --class-gear --shields`.
- **Two magics or two styles.** With both named, as in `--magic ice light`, a ceiling under "Drop one rule" could assume gear for a third ability, or the search could end with an error. Proven builds were not affected.

The time limit had a flaw as well. If a better build turned up at the last moment, the older one could be printed. This never concerned a proven answer.

| Check on the corrected version | Result |
|---|---|
| Brute force on small random problems, each also with a goal that goes up when a set of pieces gets its jewels | 44,415 answers right, none wrong |
| The same with a goal that goes up at 12 random moments of each search | 22,637 answers right, none wrong |
| The same with very low limits, so that the parts for large problems are used ([`TINY`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/ac3b0e252174/tests/fuzz.cpp#L387)) | 3,098 answers right, none wrong |
| The same without AVX-512 | 3,198 answers right, none wrong |
| Mirrored pairs that the search leaves out, compared for every set of jewels with the site's arithmetic ([`tests/swaps.cpp`](tests/swaps.cpp)) | 122,551 exchanges, none wrong |
| Seven mistakes planted on purpose, three in the exchange rule and four in the handling of the limits | All found. Brute force alone found five, and only `tests/swaps.cpp` found the other two |
| Random searches on the full item list with the C++ and the Python version | 30 the same, none different. On 10 more Python ran out of time, with no better build than the C++ version |

## Files

| File | What it is |
|---|---|
| `engine.hpp` | The site's data file and stat formulas |
| `search.hpp` | The search and its proof |
| `ao_solver.cpp` | Options and output |
| `verify.hpp` | Checks the formulas against builds scored by the site itself |
| `certificate.hpp` | Writes the certificates for `--certificate` |
| `proof/` | The checker for certificates and the proof that it is right, in Lean 4. Starts with `BuildProof/Rules.lean` for what is claimed and `BuildProof/Answer.lean` for the result |
| `python/first_contact.py` | First Contact Iteration, kept for the record. Needs `pip install numpy scipy ortools` |
| `python/ao_bounty_solver.py` | Gambit's Iteration. Needs `pip install numpy scipy ortools` |
| `docs/assembly/` | The compiler's assembly for the hottest function, the script that prints it, and a hand-written version of its predecessor |
| `tests/` | See below. `tests/swaps.cpp` checks the rule for mirrored pairs. `tests/count.cpp` counts the builds for the section on proof |

## Tests

```bash
make test
```

This runs the 19 searches in `tests/searches.json` and checks the answers, then compares the search with a separate brute-force one on random small problems for half a minute, and checks the rule for mirrored pairs for ten seconds. An existing data file can be passed with `DATA=FILE`.

`tests/against_python.py` runs random searches on the full item list with both solvers, and has the Python solver's own rule checker accept every build.

`tests/certificates.py` has the checker confirm the certificates of the test searches and of five more questions, and refuse altered ones. It takes several minutes and needs `make proof` first.

`./ao_solver --verify FILE` checks the stat math against builds that the site scored. The file with those builds is not included, because it is the site's data.

## References

1. A. M. Geoffrion, "Lagrangean relaxation for integer programming", *Mathematical Programming Study* 2 (1974), 82–114. [doi:10.1007/BFb0120690](https://doi.org/10.1007/BFb0120690)
2. M. L. Fisher, "The Lagrangian relaxation method for solving integer programming problems", *Management Science* 27 (1981), 1–18. [doi:10.1287/mnsc.27.1.1](https://doi.org/10.1287/mnsc.27.1.1)

## DISCLAIMER

- The answers are only as right as the site's data and formulas. The site is not affiliated with this project, and its item data is not included here.
- Many builds tie, so two runs can show different items with the same numbers.
- "Best found, not proven" means that the time ran out. The line also says how much better a build could still be.
- A proof covers the goal. If the time runs out while builds that tie are compared on EP, a note says that one of them could still have more EP.
