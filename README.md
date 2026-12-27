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
| `--time 900` | Seconds to spend before settling for the best build so far (default 600) |
| `--curve` | How the goal's ceiling falls as the EP rule gets stricter |

`./ao_solver --help` lists everything. Without options it solves the bounty it was first written for.

An example with a lot of rules at once, put forward by aledeph in the Vetex Games Discord server, which is about as hard as it gets:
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

The answer to the original question is therefore negative. Under the other eight rules no build reaches 150 Power, and 144.6 is the maximum. The Python version, which works with other software, confirms the first part: its ceiling for this search is 148.0.

## How it works

Trying every build is out of the question. In the default search there are about 580,000 combinations of item, level, modifier and enchant, a build takes five of those, and then come the jewels. The solver is instead a branch-and-bound search with bounds from Lagrangian relaxation [[1](#references), [2](#references)], which rules out whole groups of builds at once. In short:

1. **Ceiling.** Put a price on every rule, and the best build splits into independent choices: the best chest, the best legs, the best accessories, the best jewels. For any prices, the total is a ceiling on the goal. A small linear program finds the prices with the lowest ceiling.
2. **Sieve.** At those prices, every piece has a known cost. Pieces that would push the ceiling below the target cannot be in the answer, and neither can pieces that are never better than others.
3. **Branch.** Fix the chest, find new prices, sieve again, then do the same for legs, shield and accessories. Accessories are compared at 16 sets of prices, 16 pieces at a time. One set of prices that rules a choice out is enough.
4. **Jewels.** For each set of pieces that is left, count which jewels could meet the rules, then place them slot by slot with the site's own rounding.
5. **Hunt.** If that takes longer than a quarter of a second, half the threads start looking for good builds by simulated annealing. That proves nothing, but it gives an answer within seconds and the proof something to beat.

The rest of this section describes each step in detail. Links on function names lead to the exact lines, in [`search.hpp`](search.hpp) unless stated otherwise. A table at the end lists the counterparts in [the Python version](python/ao_bounty_solver.py).

### The model

**Units.** The site shows stats with one decimal, so every displayed stat is a whole number of tenths. The weights of the goal are brought to a common denominator, after which the goal of every build is a whole number as well ([`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L81-L88)). Goals are compared exactly, and a better build is better by at least one unit.

**Rules.** Each rule has the form <i>r<sub>i</sub></i>(<i>x</i>) ≥ <i>b<sub>i</sub></i>, where <i>r<sub>i</sub></i> is linear in the displayed stats of the build <i>x</i>. A maximum is a rule with the signs reversed. Limits on EP, drawback and insanity take the same form ([`prepare`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L452-L487)).

**Pieces.** A piece is an item together with its level, modifier and enchant. The default search has 582,274 of them, and the long example has 2,030,865. Each piece is stored as a vector: what it adds to the goal, what it adds to each rule, and its number of sockets ([`vector_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L692-L699)). Jewels are vectors of the same kind. Stats grow with the level, so lower levels are dropped at the start unless some rule rewards less of a stat or the item lowers one ([`make_variants`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L549-L606)). That leaves 87,495 pieces in the default search and about 890,000 in the long example, where every outcome of Atlantean counts separately (see below).

Not everything in the game adds up linearly. Each exception below is either computed exactly or replaced by something at least as favorable to the build, so that a ceiling in the model is also a ceiling on the site:

- **Rounding.** The site rounds each slot down to 0.1 ([`slot_total` in `engine.hpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/engine.hpp#L338-L359)). Jewel stats are whole tenths, so the loss depends on the piece alone and is taken off [in advance](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L944-L945).
- **Float noise.** The site adds in floating point, where 11.2 + 11.2 + 11.2 = 33.599999999999994, which is shown as 33.5. Showing a tenth less can only help a build where less is better, as with a maximum. Pieces that sit exactly on a tenth are marked, and the ceiling allows them that tenth ([`noise`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L823-L827)).
- **Caps.** The site counts warding up to 6 and insanity up to 5. In a ceiling, min(<i>x</i>, <i>c</i>) is replaced by <i>x</i> where its weight is positive, and by <i>x</i> · <i>c</i> / <i>X</i> where it is negative, <i>X</i> being the largest total possible ([`scale_rows`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L631-L646)). Once all pieces are fixed, the exact value takes its place ([`apply_caps`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L688-L691)).
- **Atlantean.** This modifier adds the first stat that the piece still lacks after its enchant and jewels, so its effect depends on them. Every outcome is treated as a piece of its own, together with the stats that its enchant or jewels then have to bring. The best jewels for it are found by dynamic programming over subsets of the six stats concerned ([`Fills`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L702-L816)).
- **Combinations.** At most three accessories, one amulet, one helmet and no item twice: the ceiling respects these limits ([`Top`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L891-L915)). The limit on magics and fighting styles is left out of the ceiling and enforced in the branching ([`compatible`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1269-L1278)).

### Step 1: the ceiling

Let <i>g</i> be the goal, and let every rule <i>i</i> have a price λ<sub><i>i</i></sub> ≥ 0. At these prices a piece <i>p</i> with <i>s</i>(<i>p</i>) sockets is worth

> <i>v</i>(<i>p</i>) = <i>g</i>(<i>p</i>) + Σ<sub><i>i</i></sub> λ<sub><i>i</i></sub> <i>r<sub>i</sub></i>(<i>p</i>) + <i>s</i>(<i>p</i>) · μ,   (1)

where μ is the worth of the best jewel at the same prices, or 0 if no jewel is worth anything. The sum of the best worths over the slots, minus Σ<sub><i>i</i></sub> λ<sub><i>i</i></sub> <i>b<sub>i</sub></i>, is the ceiling <i>U</i>(λ). [The next section](#what-it-does-instead) proves that no build which meets the rules exceeds it.

The prices with the lowest ceiling solve the dual of a linear program, in which a slot may hold a weighted average of pieces. That program has at most 48 rows, namely one per rule, one for the sockets and one per slot or group of slots, but it has a column for every piece. Its columns are therefore generated on demand ([`find_prices`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L833-L888)). A revised simplex method solves the program for the few columns known so far ([`Simplex`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L275-L336)), its dual solution serves as prices, one pass over all pieces finds the best piece in each slot at these prices ([`scan`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L919-L952)), and those pieces enter as new columns. The loop ends when no piece improves the program.

After every pass <i>U</i>(λ) is [computed from the prices alone](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L866-L868). The linear program only suggests prices, so a numerical error in it can make a ceiling higher than necessary but never too low.

### Step 2: the sieve

Forcing the piece <i>p</i> into its slot lowers the ceiling by the cost

> <i>c</i>(<i>p</i>) = max<sub><i>q</i></sub> <i>v</i>(<i>q</i>) − <i>v</i>(<i>p</i>),   (2)

where <i>q</i> runs over all pieces for that slot. For an accessory, the maximum is taken over sets of three, and <i>c</i>(<i>p</i>) is what the best set loses when it has to contain <i>p</i>. (The first sieve uses a lower bound on this, which takes less time and removes slightly fewer pieces.) If <i>U</i>(λ) − <i>c</i>(<i>p</i>) is below the target, <i>p</i> is removed ([`shortlist`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1005-L1110)). Jewels are sieved in the same way. In integer programming this step is called reduced-cost fixing.

What remains is thinned by dominance ([`thin_pieces`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1147-L1200), [`covers`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1114-L1126)). A piece goes if another one matches or beats it in the goal, in every rule and in sockets, provided that the swap [cannot violate a limit](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1167-L1169) on amulets, helmets, magics or styles. An accessory goes only if three others with different names do so. Pieces are examined [in order of worth](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1154) and compared only with pieces that stay, so two equal pieces cannot eliminate each other. With more than 12,000 pieces, only those of the same item are compared, because more would take longer than it saves.

| Pieces left | All | Target = ceiling | Target = one step above the answer |
|---|---|---|---|
| Default search | 582,274 | 67 (at 101.7 Power) | 114 (at 101.4) |
| The long example | 2,030,865 | 19 (at 156.3 Power) | 68,985 (at 144.7) |

The table also shows why the long example is hard. Its answer lies 11.7 Power below the first ceiling, against 0.4 in the default search, so far more pieces stay within reach of the target.

### Step 3: branching

A node of the search tree is a build with some slots decided. For the other slots, step 1 is repeated with the needs reduced by what the decided pieces bring ([`node_bound`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1299-L1366)). The node is closed if its ceiling is below the target. Otherwise the pieces are sieved again, the slot with the fewest pieces left is split, and each piece becomes a child, the cheapest first ([`process`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1368-L1442)). Costs in different slots add up, so a child inherits only the pieces whose cost [fits in what its parent has left](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1427-L1428). The stored prices described next remove some children before they are examined ([`sift`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1523-L1545)). Each thread works depth first, and hands children to a shared queue when another thread is idle.

The accessories come last. They are not worth a linear program each, because any prices give a valid ceiling and good ones are already at hand. The solver keeps 16 price vectors, called lanes ([`Lanes`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1484-L1494)): the prices of the current node, and 15 older ones. When new prices come in, they replace the lane that has not ruled anything out for the longest time ([`set_lane`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1495-L1507)). A set of accessories is ruled out as soon as its worth is too low in one lane ([`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1569-L1700)).

Most of this work is finding a third accessory for a given pair ([`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658)). Worths are stored as 32-bit floats, 16 pieces to a vector, and sorted by the first lane. Conversion to 32 bits rounds the worths up and the thresholds down ([`floats_above` and `floats_below`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L222-L235)), so this test never rejects a piece that the exact one would keep. Pieces that pass are tested again in double precision ([`passes`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1546-L1550)).

### Step 4: the jewels

With all pieces fixed, only the jewels are open ([`leaf`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1723-L1772)). A set of pieces is skipped if an earlier set with the same totals has already failed ([`sum_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1206-L1231)). For the others, the jewels are first counted and only then placed.

**Counting.** A fused jewel consists of two halves, and apart from rounding each half adds the same whatever it is fused with. For <i>S</i> sockets the solver therefore goes through multisets of 2<i>S</i> halves, of which there are few kinds: 14 in the long example ([`make_halves`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1830-L1856)). The search is depth-first. It turns back when a lane or a single rule can no longer be satisfied ([`count_once`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1905-L2046)). Complete multisets are then paired up into real jewels, with the loss from rounding ([`pair_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1947-L1975)).

**Steps.** Jewels cannot supply arbitrary amounts. The totals they can add to a rule form a discrete set, up to scaling a numerical semigroup ([table](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1058-L1066)). If a rule still lacks <i>d</i>, the jewels bring at least the smallest attainable <i>d</i>′ ≥ <i>d</i>. The excess is of no use, and the ceiling drops by λ<sub><i>i</i></sub> (<i>d</i>′ − <i>d</i>) ([`waste_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1711-L1717)).

**Placing.** The surviving counts are distributed over the slots. Each slot is evaluated with the site's own arithmetic, in every order of its jewels that shows something different ([`ways_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2098-L2173), [`fill_from_list`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2191-L2257)). A completed build is scored once more by the full engine and checked against all rules before it is accepted ([`finish`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2329-L2349)). If counting takes too many steps, the set [counts as possible](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1877) and the placing decides.

### Step 5: the hunt

When the rules are tight, builds that meet them are rare, and the descent from the ceiling takes long to reach the first one. After 0.25 seconds half the threads therefore switch to simulated annealing ([`Hunt`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2470-L2532), [`anneal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2374-L2432)). A state is a complete set of pieces. Its score is how far its lowest ceiling over the 16 lanes lies above the target, after the deduction for jewel steps. A move swaps one piece, a worse state is accepted with probability exp(Δ / <i>t</i>), and the temperature <i>t</i> falls from 0.3 to 0.03 over 300,000 moves, in units of one jewel. Every new state with a positive score goes to step 4, with a limit on the number of attempts. Once no better build has turned up for a while, all but one of these threads return to the proof. A build found this way raises the target of the proof and has no other influence on it.

### The outer loop

The target starts at the ceiling and drops, in growing steps, until some build reaches it ([`solve`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2534-L2552)). A round that finds nothing at the target <i>T</i> lowers the ceiling to <i>T</i> − 1. A build with goal <i>v</i> raises the target to <i>v</i> + 1 for all threads [at once](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2346), so the round that finds a build ends only when nothing better is left. A second search then looks for the most EP among the builds that tie ([`best_build`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2561-L2585)).

### Where to find it in the code

| Step | C++: `search.hpp` | Python: `ao_bounty_solver.py` |
|---|---|---|
| Model | [`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L81-L88), [`prepare`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L452-L487), [`make_variants`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L549-L606) | [`goal_units`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L501-L507), [`columns`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L600-L660) |
| Ceiling | [`find_prices`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L833-L888), [`Simplex`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L275-L336), [`scan`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L919-L952) | [`pooled`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L694-L832), with [HiGHS](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L798-L799) for the prices and [SCIP](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L835-L852) for whole numbers |
| Sieve | [`shortlist`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1005-L1110), [`thin_pieces`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1147-L1200) | [reduced costs](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L804), [shortlist](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L905-L907), [`outclassed`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L668-L690) |
| Branching | [`process`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1368-L1442), [`accessories`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1569-L1700) | [`exact`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L895-L1076), a model for the CP-SAT solver |
| Jewels and rounding | [`count_once`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1905-L2046), [`ways_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2098-L2173) | [`exact`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L895-L1076), [`Noise`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L864-L892) |
| Hunt | [`anneal`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2374-L2432) | none |
| Outer loop | [`solve`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L2534-L2552) | [`best_build`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L1126-L1196) |
| Final check | [`check`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L126-L158) | [`check`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L1097-L1115) |

## What "proof" means here

"Proven, nothing beats it" stands for this claim:

> Among all builds that the site's data allows, this one meets every rule, and no build that meets every rule has a higher goal.

The first half needs only a witness, and the link opens it. The second half is a statement about every build. There are finitely many, so in principle a proof by exhaustion settles it.

### Plain exhaustion

The naive approach to this combinatorics problem would simply be a proof by exhaustion, but the numbers make it hopeless. Count two builds as different when an item, its level, its modifier, its enchant or one of its jewels differs, and ignore the order of accessories and of jewels within an item. Then the number of builds, before any rule on stats, is:

| | All levels and jewel tiers | Highest level and Perfect jewels only |
|---|---|---|
| Default search | 2.6 × 10<sup>81</sup> | 1.2 × 10<sup>51</sup> |
| The long example above | 2.6 × 10<sup>85</sup> | 1.3 × 10<sup>55</sup> |

The observable universe has roughly 10<sup>80</sup> atoms. At a billion builds a second, the default search would take 8 × 10<sup>64</sup> years, and the universe is 1.4 × 10<sup>10</sup> years old. Even the smallest number in the table takes 4 × 10<sup>34</sup> years. ([`tests/count.cpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/tests/count.cpp#L15-L52) does the counting, and a separate count in Python agrees. For the long example it ignores that some class gear cannot be worn together, so that count is slightly too high.)

### What it does instead

It is still a proof by cases. A case, however, is an enormous set of builds, and one inequality closes it without looking at any build in it.

**The ceiling.** Let <i>g</i>(<i>x</i>) be the goal of a build <i>x</i>, and let the rules be <i>r<sub>i</sub></i>(<i>x</i>) ≥ <i>b<sub>i</sub></i>. Pick any prices λ<sub><i>i</i></sub> ≥ 0. For every build that meets the rules, each <i>r<sub>i</sub></i>(<i>x</i>) − <i>b<sub>i</sub></i> is at least 0, so

> <i>g</i>(<i>x</i>) ≤ <i>g</i>(<i>x</i>) + Σ<sub><i>i</i></sub> λ<sub><i>i</i></sub> (<i>r<sub>i</sub></i>(<i>x</i>) − <i>b<sub>i</sub></i>).   (3)

Stats add up over the pieces, so the right side splits into one term per piece and a constant. With every socket holding the best jewel at these prices, the term of a piece <i>p</i> is at most its worth <i>v</i>(<i>p</i>) from equation (1). Hence

> <i>g</i>(<i>x</i>) ≤ <i>U</i>(λ) = max<sub>chest</sub> <i>v</i> + max<sub>legs</sub> <i>v</i> + max<sub>3 accessories</sub> <i>v</i> − Σ<sub><i>i</i></sub> λ<sub><i>i</i></sub> <i>b<sub>i</sub></i>,   (4)

with one more maximum if shields are allowed. Working out <i>U</i>(λ) takes one pass over the pieces, not over their combinations. This is weak duality, and the method is known as Lagrangian relaxation. A linear program looks for the prices that make <i>U</i>(λ) small, but the proof does not depend on it. The solver computes <i>U</i>(λ) from the prices itself, and inequality (4) holds for all λ ≥ 0. Bad prices give a useless ceiling, never a false one.

**A real one.** The default search asks for the most Power with Defense ≥ 1000, Dexterity ≥ 200, Size ≥ 200 and EP > 1100. Let a point of Defense be worth 0.0993 Power, Dexterity and Size 0.303 each, and EP 0.0346. At these prices, jewels included,

- no chest piece is worth more than 81.81, and no leg piece more than 69.41,
- the best amulet is worth 70.60, and no other accessory more than 69.41.

The player can wear one amulet, so a build is worth at most 81.81 + 69.41 + 70.60 + 69.41 + 69.41 = 360.64. The rules cost 0.0993 · 1000 + 0.303 · 200 + 0.303 · 200 + 0.0346 · 1100 = 258.56. So every build that meets the rules has Power ≤ 102.08. That is one pass over 582,274 pieces, and a statement about all 10<sup>81</sup> builds. The best one turns out to have 101.3.

**The sieve.** If a build must contain the piece <i>p</i>, replace the maximum for its slot by <i>v</i>(<i>p</i>). The ceiling drops by exactly the cost <i>c</i>(<i>p</i>) from equation (2). If it drops below the target, no build with <i>p</i> reaches the target, and <i>p</i> is out for good. At the prices above and a target of 101.3, that leaves 120 of the 582,274 pieces.

**Exchange.** If <i>p</i> is at least as good as <i>q</i> in the goal, in every rule and in sockets, then swapping <i>q</i> for <i>p</i> never makes a build worse, so <i>q</i> can go. For accessories it takes three such pieces, since two of them may be in the build already.

**The cases.** What is left is split by the piece in one slot. Every case gets its own prices, its own ceiling and its own sieve, and is split again by the next slot. The cases cover everything, because each build has exactly one chest piece or none, and so on. A case is closed when its ceiling is below the target. Where all pieces are fixed, only the jewels are open, and those few combinations are gone through directly, with the same kind of ceiling cutting the search short.

So this is exhaustion after all, but over about 290,000 cases for the long example instead of 10<sup>85</sup> builds. Every one of them has prices of its own, and many end in a quick run through the last accessories at the prices in the lanes. The proof of the four color theorem has the same shape: general arguments reduce the claim to finitely many cases, and a computer checks those.

### What it rests on

- **The site's numbers.** The claim is about the site's data and formulas. If the game behaves differently, the proof says nothing about the game. One such difference is known. The data gives the shields of level 100 a jewel socket, although jewels in shields and weapons only change a color in the game. The solver followed the data until a socketed shield was noticed in one of its answers, and it now gives shields no jewels ([`engine.hpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/engine.hpp#L703), [`ao_bounty_solver.py`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/python/ao_bounty_solver.py#L177)).
- **Rounding.** The site rounds each item's stats down to 0.1. The solver applies the same rounding to every piece, and where less is better, such as with a maximum, the ceiling allows for the further 0.1 that float noise can take off. The solver itself calculates in double precision. Goals are whole numbers, and a case is closed only if its ceiling is at least a thousandth of a unit below the target ([`slip`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L657), [`bar_of`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1566)). The rounding error of a ceiling, which is a sum of a few dozen products, is smaller by many orders of magnitude. This is an error margin, not formal interval arithmetic.
- **A fingerprint.** Sets of pieces with equal totals are recognized by a random linear combination of the totals modulo 2<sup>128</sup> ([`sum_up`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1206-L1231)). Two different totals could in principle share one. For a million sets, and with the generator's output taken as random, the probability of that is below 10<sup>−14</sup>.
- **The program.** It prints no certificate, and no proof assistant has checked it, so the code, the compiler and the processor have to be trusted. The reasons to trust them are in the tests: on thousands of small random problems, where plain exhaustion is possible, both give the same answer. On the full item list, so does Gambit's Iteration, which uses other solvers. That matters, because the brute-force test has caught versions that said "proven" and were wrong.

In a mathematician's terms: the lemmas above are proved, and the case analysis is computer-assisted and unverified. If the time runs out before every case is closed, or if a single slot has more than a million candidate fillings ([`MOST_WAYS`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1786)), the solver says "best found, not proven" and prints the ceiling it has so far.

## Versions

| Version | What it is | 19 test searches | The example above |
|---|---|---|---|
| First Contact Iteration | Python, not universal: one bounty, the most Power under four rules. In `python/` | cannot do most of them; 17 s for the first | cannot do it |
| Gambit's Iteration | Python: any goal and any rules. In `python/` | 44 min | 12 min: 63.6 Power, no proof |
| Glass' Iteration | C++: a rewrite with its own search instead of general solvers | 2.3 s | 1 min 43 s |
| Glass' Segmented Iteration | C++, checked against the compiler's assembly: the current version | 1.9 s | about 40 s |

**First Contact Iteration.** It handed the whole problem to general solvers: HiGHS for the ceiling and for the shortlist of pieces, CP-SAT for the build. The target started at the ceiling and dropped until CP-SAT found a build that reached it. That was enough to prove a best build for one bounty in 17 seconds. [`python/first_contact.py`](python/first_contact.py) contains the original code, with only a note and the file name in its description changed. It predates the correction for shields, so its ceiling for "shields allowed", 150.02 Power instead of 142.16, still counts a jewel socket in the shield.

**Gambit's Iteration.** Eight features made it work for any rules: player levels, EP as a goal, class gear and shields, insanity, maximums, forced and banned items, weighted goals and lower jewel tiers. HiGHS finds the prices, SCIP the ceiling in whole numbers, and CP-SAT the build. It remains in the repository because it searches with other software than the C++ versions, which makes it a good check.

**Glass' Iteration.** Nearly all of Python's time went to the general solvers, so a plain translation would have gained little. This version has its own search, the one described above, which knows what a build looks like.

**Glass' Segmented Iteration.** No new ideas about builds, only about processors. The next section has the details.

Times are for the laptop above, with nothing else running. The long example takes 39 to 45 seconds, depending on how warm the laptop is. Python stops searching after 10 minutes unless told otherwise. The answers are those under the corrected [rule for shields](#what-it-rests-on), and the C++ versions, the long example and all searches with `--shields` were timed after that correction.

| Search | Gambit's Iteration (Python) | Glass' Segmented Iteration (C++) |
|---|---|---|
| (no options) | 28 s | 63 ms |
| `--warded` | 20 s | 43 ms |
| `--insanity 1` | 406 s | 123 ms |
| `--class-gear` | 42 s | 104 ms |
| `--shields` | 36 s | 67 ms |
| `--drawback` | 115 s | 94 ms |
| `--goal EP` | 12 s | 17 ms |
| `--goal EP --max Dexterity=150 Size=150 Range=150 Haste=150 Resistance=150 Regeneration=150 Pierce=150` | 99 s | 511 ms |
| `--goal Defense --min Power=100 Haste=100` | 14 s | 22 ms |
| `--goal Power` | 11 s | 10 ms |
| `--level 100` | 10 s | 9 ms |
| `--goal Power=2 Defense=0.1` | 11 s | 10 ms |
| `--bounty --max Size=250` | 72 s | 177 ms |
| `--tier Grand` | 21 s | 54 ms |
| `--curve` | 115 s | 182 ms |
| `--insanity 3` | 125 s | 77 ms |
| `--insanity 5` | 614 s, no proof | 86 ms |
| `--shields --class-gear --drawback --insanity 5` | 602 s, no build found | 103 ms |
| `--shields --class-gear --drawback --warded` | 281 s | 133 ms |
| **All 19** | **44 min** | **1.9 s** |

## Optimization session

Gambit's Iteration had gotten all builds correct, but took an extremely long time to search for builds that had lots of parameters, such as aledeph's bounty above. The goal then was to make the solver as fast as possible, up to and including assembly.

### Rewriting

Going from general solvers to a search built for this one problem is the step from minutes to milliseconds. The stat math was ported first and checked against 1,300 builds scored by the site itself. Then came the ceilings, the sieve, the 16 sets of prices, the jewel counting and the hunt.

The gain comes from structure that a general solver has no way to know. The program for the prices has at most 48 rows, however many pieces there are. Prices found for one case give valid ceilings in every other case, so they can be reused instead of recomputed. Sets of pieces with equal totals are interchangeable, so only one of them has to be examined.

### Finding the time

The current binary has about 139,000 instructions. To see which of them the time goes to, a sampling profiler recorded the program counter after every millisecond of CPU time. The long example gives 136,788 samples:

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

The samples were then laid over the disassembled binary. The compiler's assembly for [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658), at present the hottest function, is in [`docs/assembly/find.s`](docs/assembly/find.s), with every group of instructions under the C++ line it was made for. [`docs/assembly/listing.py`](docs/assembly/listing.py) produces that file. This is its innermost loop, which goes through the accessories 16 at a time ([C++](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1645-L1647), [assembly](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/docs/assembly/find.s#L100-L120)):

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

Together with smaller changes, such as loading pieces into the cache shortly before they are needed, they took the hardest part of the long example from 10.2 to 4.5 seconds on one thread, and the whole example from 1 minute 43 seconds to about 40 seconds. Both versions were timed with the corrected rule for shields.

**One list for all threads.** Some sets of pieces take millions of steps before it is clear that no jewels complete them. The search keeps a list of these, but each thread used to have its own, so several threads could repeat the same expensive case. In one search (`--set Haste=60 --max Haste=60 --shields --class-gear --drawback 10`) more threads therefore made the proof slower. It took 26 to 27 seconds with two threads, and more than 90 with eight. Now all threads [share one list](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/241bcd93ec1a/search.hpp#L1267-L1274), and eight threads need 10 to 11 seconds (three runs each, without the check of ties on EP). The time of the long example did not change.

### Assembly by hand

Whether hand-written assembly beats the compiler was tested on both loops of [`find`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/search.hpp#L1637-L1658) ([`docs/assembly/by_hand.patch`](docs/assembly/by_hand.patch)). The listing does leave something to improve. For every lane the compiler computes the same `andn` twice, and it moves each mask from a mask register to a general one. The hand-written version narrows the set of 16 pieces inside the mask register with a masked `vcmpps`. It needs 9 instructions instead of 13 for 16 pieces in the first loop, and 10 instead of 12 per lane in the second.

All variants were timed on one pinned thread, on the hardest part of the long example (12,146 branches), four times each. All of them examined exactly the same cases.

| Variant | Mean time | Against the compiler |
|---|---|---|
| Compiled C++ | 4.50 s | |
| First loop in assembly | 4.42 s | 1.8% faster |
| Second loop with the masked compare, as a compiler intrinsic | 4.45 s | 1.2% faster |
| Both loops in assembly | 4.46 s | 0.9% faster |

The order was the same in all four rounds, and the times of one variant differed by about 1% between rounds. The gain is therefore probably real, but it is less than a second on the whole example, which itself varies by several seconds from run to run. The solver keeps the C++ version. The assembly runs on AVX-512 processors only, so there would be two versions of the most delicate loop to test. That up to 31% fewer instructions save so little suggests that the loop is limited by the data it reads and not by the number of instructions.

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

These percentages were measured on the long example before the rule for shields was corrected, except for the first. For the most part, then, the compiler wins. What helped was reading its output and giving it better data to work with.

### Checks

A fast wrong answer is worthless, so every version went through brute force on thousands of small random problems ([`tests/fuzz.cpp`](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/341dcd2f6df7/tests/fuzz.cpp#L19-L180)). That caught two mistakes that no ordinary search had shown. In the first, a rounding slip could let a slightly worse build win a tie on EP. The second was older and worse: the site stops counting warding at 6 and insanity at 5, and the sieve did not, so it could throw out the best build of a set with a lot of warding. The brute-force test now makes plenty of those. The old code gets 39 of about 840 wrong, the current one none.

Neither the brute force nor the Python version could have caught the jewels in shields, because all of them read the same data. That mistake was found by a person reading a build. After the correction, 14 of the 19 test searches have a different answer, namely those where shields are allowed or priced, and all checks were repeated. Brute force confirmed 4,581 answers and refuted none. Of 20 random searches on the full item list, Python and C++ agree completely on 14. In the other six Python's result is weaker, with a higher ceiling or no proof within its minute, and none contradicts the C++ version.

A longer run of three and a half hours then looked for false proofs in particular. It found none:

| Check | Result |
|---|---|
| Stats, EP and class of 3 million random builds, scored by the site's own code and by the solver | Identical |
| Brute force on small random problems | 30,242 answers right. Two searches hit the test's limit of 30 seconds and were right with more time |
| A separate program, not included here, that attacks proven answers on the full item list, among other things by climbing from random builds and by solving the problem in parts | 468 answers attacked, none refuted |
| 56 new random searches with both the C++ and the Python version | 42 agree completely. In the other 14 Python never found a better build |
| HiGHS, a general solver for integer programs, asked for anything better than the C++ answer | 38 answers confirmed, 18 undecided after 2 to 8 minutes, none refuted |

The run did reveal two gaps in the output, which are closed. Neither version said so when the time ran out before all ties on EP were checked, or before a ceiling under "Drop one rule" was final. And with a minimum for EP above its maximum, the C++ version searched until its time ran out, where it now reports at once that no build exists.

The tests were repeated after the threads began to share a list, with 14,280 further brute-force answers and none wrong. That round found a mistake in the Python version. Under a maximum on a stat, it could miss the build with the most EP among those with the same goal, without saying so. The goal itself and its proof were not affected. Of 41 searches designed to trigger the mistake, one did, by 63 EP. With the [correction](https://github.com/ArcaneGlassBeam/Universal-Build-Solver/blob/b4084bbdb205/python/ao_bounty_solver.py#L1191-L1195) none does.

## Files

| File | What it is |
|---|---|
| `engine.hpp` | The site's data file and stat formulas |
| `search.hpp` | The search and its proof |
| `ao_solver.cpp` | Options and output |
| `verify.hpp` | Checks the formulas against builds scored by the site itself |
| `python/first_contact.py` | First Contact Iteration, kept for the record. Needs `pip install numpy scipy ortools` |
| `python/ao_bounty_solver.py` | Gambit's Iteration. Needs `pip install numpy scipy ortools` |
| `docs/assembly/` | The compiler's assembly for the hottest function, the script that prints it, and the hand-written version it was compared with |
| `tests/` | See below. `tests/count.cpp` counts the builds for the section on proof |

## Tests

```bash
make test
```

This runs the 19 searches in `tests/searches.json` and checks the answers, then compares the search with a separate brute-force one on random small problems for half a minute. An existing data file can be passed with `DATA=FILE`.

`tests/against_python.py` runs random searches on the full item list with both solvers, and has the Python solver's own rule checker accept every build.

`./ao_solver --verify FILE` checks the stat math against builds that the site scored. The file with those builds is not included, because it is the site's data.

## References

1. A. M. Geoffrion, "Lagrangean relaxation for integer programming", *Mathematical Programming Study* 2 (1974), 82–114. [doi:10.1007/BFb0120690](https://doi.org/10.1007/BFb0120690)
2. M. L. Fisher, "The Lagrangian relaxation method for solving integer programming problems", *Management Science* 27 (1981), 1–18. [doi:10.1287/mnsc.27.1.1](https://doi.org/10.1287/mnsc.27.1.1)

## DISCLAIMER

- The answers are only as right as the site's data and formulas. The site is not affiliated with this project, and its item data is not included here.
- Many builds tie, so two runs can show different items with the same numbers.
- "Best found, not proven" means that the time ran out. The line also says how much better a build could still be.
- A proof covers the goal. If the time runs out while builds that tie are compared on EP, a note says that one of them could still have more EP.
