# Universal Build Solver

Finds the best possible gear build for the Roblox game Arcane Odyssey under any rules the user sets, and proves that nothing beats it. Currently uses the item data and stat formulas of the gear builder at [ao-gear.pages.dev](https://ao-gear.pages.dev), and every answer comes with a link that opens the build there.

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

What that means for other computers:

- **Any 64-bit Intel or AMD PC with Linux** gives the same answers. The memory layout and the block sizes were picked for the processor above, so the speed will differ.
- **Without AVX-512** (Intel Core since the 12th generation, AMD before Zen 4) the same code runs on AVX2 and takes about 1.5 times as long.
- **More cores help** on hard searches. It uses all threads unless said otherwise `--threads N`.
- **Windows, macOS and ARM are untested.** It starts `curl` and finds its own folder the Linux way. WSL 2 on Windows should do, but no tests have been run.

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

The first run downloads the site's public item data and saves it next to the program. If the download fails, open the site, save the `equipment.*.bin` file it loads, and pass it with `--data FILE`. After a site update, run once with `--refresh`.

`make` builds for the processor it runs on. For a program that also runs on other PCs, use `make CXXFLAGS="-O3 -march=x86-64-v3"`. That needs AVX2, which nearly every PC since 2015 has.

### What can be asked

| Option | What it does |
|---|---|
| `--goal Defense`, `--goal EP`, `--goal Power=2 Defense=0.1` | What to maximize: a stat, EP, or a weighted mix |
| `--min Power=100 Haste=100` | Minimums |
| `--max Size=250` | Maximums |
| `--level 100` | Player level (default 175) |
| `--shields`, `--class-gear` | Allow shields; allow Arcanium, fighting style and Spirit gear |
| `--magic fire`, `--style boxing` | Your own magics and styles. Left out, it picks the best |
| `--insanity 2`, `--drawback 10`, `--warded` | Allow some insanity or drawback; let warding cancel insanity |
| `--force NAME`, `--ban NAME` | Items that must or must not be used |
| `--tier Grand` | Best jewel tier |
| `--time 900` | Seconds to spend before settling for the best build so far (default 600) |
| `--curve` | How the goal's ceiling falls as the EP rule gets stricter |

`./ao_solver --help` lists everything. Without options it solves the bounty it was first written for.

An example with a lot of rules at once, put forward by aledeph in the Vetex Games discord server which is about as hard as it gets:
150 Power 800 Defense 150 Size 100 Haste 150 Dexterity 100 Range 100 Regen 50 Pierce with 2 Insanity, Class Items and Shields allowed

```
$ ./ao_solver --goal Power --min Defense=800 Size=150 Haste=100 Dexterity=150 Range=100 Regeneration=100 Pierce=50 --insanity 2 --class-gear --shields

BEST BUILD (proven, nothing beats it)
  Lost Envoy Pauldrons (L170) | Tracking | Gilded | Empowered Agate, Empowered Agate, Agate-Aventurine
  Obolus Bracelet (L170) | Tracking | Atlantean | Empowered Agate, Empowered Agate
  Acid Arcsphere (L170) | Charged | Atlantean + Swiftstriders | Empowered Agate, Candelaria-Lapis Lazuli
  Lost Envoy Robes (L170) | Tracking | Gilded | Empowered Malachite, Empowered Malachite, Empowered Malachite
  Lost Envoy Pants (L170) | Tracking | Gilded | Empowered Agate, Empowered Agate, Empowered Candelaria
  Dragonscale Greatshield (L100) | no enchant | no modifier | Empowered Candelaria
  Class: Savant, with Magic 116, Strength 58, Weapons 59, Spirit 117; uses acid
  Power 152.6, Defense 803.1, Dexterity 151.3, Size 150.7, Range 102, Haste 106.7, Regeneration 107.2, Pierce 51, Insanity 2, EP 1343.27
```

## How it works

Trying every build is out of the question. In the default search there are about 580,000 combinations of item, level, modifier and enchant, a build takes five of those, and then come the jewels. So the solver rules out whole groups of builds at once. In short:

1. **Ceiling.** Put a price on every rule and the best build splits into independent choices: the best chest, the best legs, the best accessories, the best jewels. For any prices, the total is a ceiling on the goal. A small linear program finds the prices with the lowest ceiling.
2. **Sieve.** With those prices, every piece has a known cost. Pieces that would push the ceiling below the target can't be in the answer, and neither can pieces that are never better than others. The default search is left with about 120 of them, the example above with about 70,000.
3. **Branch.** Fix the chest, find new prices, sieve again, then the same for legs, shield and accessories. Accessories are compared at 16 sets of prices, 16 pieces at a time. One set of prices that says no is enough.
4. **Jewels.** For each set of pieces that is left, count which jewels could meet the rules, then place them slot by slot with the site's own rounding.
5. **Hunt.** If that takes longer than a quarter of a second, half the threads start looking for good builds by simulated annealing. That proves nothing, but it gives an answer within seconds and the proof something to beat.

The target starts at the ceiling and drops until a build reaches it, so the first build found that way is the best one. The next section explains why that is a proof.

## What "proof" means here

"Proven, nothing beats it" stands for this claim:

> Among all builds that the site's data allows, this one meets every rule, and no build that meets every rule has a higher goal.

The first half needs only a witness, and the link opens it. The second half is a statement about every build. There are finitely many, so in principle a proof by exhaustion settles it.

### Plain exhaustion

The naive approach to this combinatorics problem would simply be a Proof by Exhaustion, but for reasons explained here, this is simply hopeless. Count two builds as different when an item, its level, its modifier, its enchant or one of its jewels differs, and ignore the order of accessories and of jewels within an item. Then the number of builds, before any rule on stats, is:

| | All levels and jewel tiers | Highest level and Perfect jewels only |
|---|---|---|
| Default search | $2.6 \times 10^{81}$ | $1.2 \times 10^{51}$ |
| The long example above | $1.5 \times 10^{89}$ | $2.2 \times 10^{57}$ |

The observable universe has roughly $10^{80}$ atoms. At a billion builds a second, the default search would take $8 \times 10^{64}$ years, and the universe is $1.4 \times 10^{10}$ years old. Even the smallest number in the table takes $4 \times 10^{34}$ years. (`tests/count.cpp` does the counting, and a separate count in Python agrees. For the long example it ignores that some class gear can't be worn together, so that count is slightly too high.)

### What it does instead

It is still a proof by cases. But a case is an enormous set of builds, and one inequality closes it, without looking at any build in it.

**The ceiling.** Let $g(x)$ be the goal of a build $x$, and let the rules be $r_i(x) \ge b_i$. Pick any prices $\lambda_i \ge 0$. For every build that meets the rules, each $r_i(x) - b_i$ is at least 0, so

$$g(x) \le g(x) + \sum_i \lambda_i \bigl(r_i(x) - b_i\bigr).$$

Stats add up over the pieces, so the right side splits into one term per piece. Write $v(p) = g(p) + \sum_i \lambda_i r_i(p)$ for what a piece $p$ is worth at these prices, with the best jewel in every socket. Then

$$g(x) \le U(\lambda) = \max_{\text{chest}} v + \max_{\text{legs}} v + \max_{\text{3 accessories}} v - \sum_i \lambda_i b_i .$$

Working out $U(\lambda)$ takes one pass over the pieces, not over their combinations. This is weak duality, also known as Lagrangian relaxation. A linear program looks for the prices that make $U(\lambda)$ small, but the proof doesn't depend on it. The solver computes $U(\lambda)$ from the prices itself, and the inequality holds for all $\lambda \ge 0$. Bad prices give a useless ceiling, never a false one.

**A real one.** The default search wants the most Power with Defense ≥ 1000, Dexterity ≥ 200, Size ≥ 200 and EP > 1100. Let a point of Defense be worth 0.0993 Power, Dexterity and Size 0.303 each, and EP 0.0346. At these prices, jewels included,

- no chest piece is worth more than 81.81, and no leg piece more than 69.41,
- the best amulet is worth 70.60, and no other accessory more than 69.41.

The player can wear one amulet, so a build is worth at most 81.81 + 69.41 + 70.60 + 69.41 + 69.41 = 360.64. The rules cost 0.0993 · 1000 + 0.303 · 200 + 0.303 · 200 + 0.0346 · 1100 = 258.56. So every build that meets the rules has Power ≤ 102.08. That is one pass over 582,274 pieces, and a statement about all $10^{81}$ builds. The best one turns out to have 101.3.

**The sieve.** If a build must contain the piece $p$, replace the maximum for its slot by $v(p)$. The ceiling drops by exactly the difference. If it drops below the target, no build with $p$ reaches the target, and $p$ is out for good. At the prices above and a target of 101.3, that leaves 120 of the 582,274 pieces.

**Exchange.** If $p$ is at least as good as $q$ in the goal and in every rule, then swapping $q$ for $p$ never makes a build worse, so $q$ can go. For accessories it takes three such pieces, since two of them may be in the build already.

**The cases.** What is left is split by chest piece. Every case gets its own prices, its own ceiling and its own sieve, and is split again by legs, shield and accessories. The cases cover everything, because each build has exactly one chest piece or none, and so on. A case is closed when its ceiling is below the target. Where all pieces are fixed, only the jewels are open, and those few combinations really are gone through one by one.

So this is exhaustion after all, but over about 220,000 cases with prices of their own for the long example (many of them end in a quick run through the last accessories at ready-made prices), instead of $10^{89}$ builds. The proof of the four color theorem has the same shape: general arguments reduce the claim to finitely many cases, and a computer checks those.

### What it rests on

- **The site's numbers.** The claim is about the site's data and formulas. If the game behaves differently, the proof says nothing about the game.
- **Rounding.** The site rounds each item's stats down to 0.1, so unrounded stats give a ceiling on what it shows. Where less is better, such as with a maximum, the ceiling allows for the 0.1 per item. The solver itself calculates in floating point, with margins far larger than the error that can build up, always in the safe direction. It is not formal interval arithmetic.
- **The program.** It prints no certificate, and no proof assistant has checked it, so you'll have to trust the code, the compiler and the processor. The reasons to trust it are in the tests: on thousands of small random problems, where plain exhaustion is possible, both give the same answer. So does the Python version, which uses other solvers. That matters, because the brute-force test has caught versions that said "proven" and were wrong.

In a mathematician's terms: the lemmas above are proved, and the case analysis is computer-assisted and unverified. If the time runs out before every case is closed, the solver says "best found, not proven" and prints the ceiling it has so far.

## Versions

| Version | What it is | 19 test searches | The example above |
|---|---|---|---|
| Python, first | Solved one bounty: the most Power under four fixed rules | can't do most of them | can't do it |
| Python, Gambit's Iteration | Any goal and any rules. In `python/` | 46 min | 10 min: 147.9 Power, no proof |
| C++, Glass' Iteration | A rewrite with its own search instead of general solvers | 2.5 s | 2 min |
| C++, current | The same search, tuned with the compiler's assembly at hand | 1.9 s | about 40 s |

**Python, first.** It handed the whole problem to general solvers: SCIP for the ceiling, CP-SAT for the build. That was enough to prove a best build for one bounty in about half a minute.

**Python, Gambit's Iteration.** Eight features made it work for any rules: player levels, EP as a goal, class gear and shields, insanity, maximums, forced and banned items, weighted goals and lower jewel tiers. It is still here, because it searches with other software than the C++ version, which makes it a good check.

**C++, Glass' Iteration.** Nearly all of Python's time went to the general solvers, so a plain translation would have gained little. This version has its own search, the one described above, which knows what a build looks like.

**C++, current.** No new ideas about builds, only about processors. The next section has the details.

Times on the laptop above, with nothing else running. The long example takes 34 to 44 seconds, depending on how warm the laptop is. Python had it to itself, and stops at 10 minutes unless told otherwise.

| Search | Python | C++ |
|---|---|---|
| (no options) | 28 s | 66 ms |
| `--warded` | 20 s | 43 ms |
| `--insanity 1` | 406 s | 121 ms |
| `--class-gear` | 42 s | 112 ms |
| `--shields` | 22 s | 46 ms |
| `--drawback` | 115 s | 92 ms |
| `--goal EP` | 12 s | 17 ms |
| `--goal EP --max Dexterity=150 Size=150 Range=150 Haste=150 Resistance=150 Regeneration=150 Pierce=150` | 99 s | 520 ms |
| `--goal Defense --min Power=100 Haste=100` | 14 s | 23 ms |
| `--goal Power` | 11 s | 10 ms |
| `--level 100` | 10 s | 9 ms |
| `--goal Power=2 Defense=0.1` | 11 s | 10 ms |
| `--bounty --max Size=250` | 72 s | 178 ms |
| `--tier Grand` | 21 s | 51 ms |
| `--curve` | 115 s | 182 ms |
| `--insanity 3` | 125 s | 76 ms |
| `--insanity 5` | 614 s, no proof | 86 ms |
| `--shields --class-gear --drawback --insanity 5` | 614 s, no proof | 79 ms |
| `--shields --class-gear --drawback --warded` | 418 s | 132 ms |
| **All 19** | **46 min** | **1.9 s** |

## Optimization session

Gambit's Iteration had gotten all builds correct, but took an extremely long time to search for builds that had lots of parameters such as aledeph's bounty above. The goal then was to make the solver as fast as possible, up to and including assembly.

**Rewriting.** Going from general solvers to a search built for this one problem is the step from minutes to milliseconds. The stat math was ported first and checked against 1,300 builds scored by the site itself. Then came the ceilings, the sieve, the 16 sets of prices, the jewel counting and the hunt.

**Assembly.** g++ turns the solver into about 130,000 instructions. A sampling profiler showed which of those the time goes to, and reading them showed why:

- Values that are used together now sit together. The accessory scan runs through one lane of prices at a time in memory order, and the fields it needs of a piece went from 528 bytes to 16.
- For every 16 pieces the best value at each price is stored, so one comparison often skips all 16.
- What an Atlantean piece can get from its jewels is looked up in a table that fits one cache line.
- Calls to the math library for "the next float up" became one vector instruction for eight numbers.

That took the hardest part of the example from 7.9 to 4.7 seconds on one thread, and the whole example from 2 minutes to about 40 seconds.

**Attempts.** The first two were timed before those changes, the rest on the final code:

| What | Effect |
|---|---|
| Hottest loop in hand-written AVX-512 assembly | 1 to 2% slower than what g++ makes of the C++ |
| The same loop in unrolled intrinsics | No difference |
| `-mprefer-vector-width=512` | 1.6% faster, so it is on |
| Profile-guided optimization | 2.5% slower |
| `clang++` 23 instead of `g++` 16 | 8% slower on the hardest part, no difference on the 19 searches |
| `-O2` instead of `-O3` | 14% slower |
| A linear program for each accessory that takes long | Slower. It looked 25% faster at first, because of a bug that skipped builds |
| A second, coarser table over the accessories, and sorting similar ones together | No difference |
| Testing single accessories at all 16 prices up front | Slower: it removes only 1% of them |

So no assembly: the compiler wins that one. What helped was reading its output and giving it better data to work with.

**Checks.** A fast wrong answer is worthless, so every version went through brute force on thousands of small random problems. That caught two mistakes that no ordinary search had shown. In the first, a rounding slip could let a slightly worse build win a tie on EP. The second was older and worse: the site stops counting warding at 6 and insanity at 5, and the sieve didn't, so it could throw out the best build of a set with a lot of warding. The brute-force test now makes plenty of those. The old code gets 39 of about 840 wrong, the current one none.

## Files

| File | What it is |
|---|---|
| `engine.hpp` | The site's data file and stat formulas |
| `search.hpp` | The search and its proof |
| `ao_solver.cpp` | Options and output |
| `verify.hpp` | Checks the formulas against builds scored by the site itself |
| `python/ao_bounty_solver.py` | The Python version. Needs `pip install numpy scipy ortools` |
| `tests/` | See below. `tests/count.cpp` counts the builds for the section on proof |

## Tests

```bash
make test
```

This runs the 19 searches in `tests/searches.json` and checks the answers, then compares the search with a separate brute-force one on random small problems for half a minute. To use a data file you already have, add `DATA=FILE`.

`tests/against_python.py` runs random searches on the full item list with both solvers, and has the Python solver's own rule checker accept every build.

`./ao_solver --verify FILE` checks the stat math against builds that the site scored. The file with those builds isn't included, because it is the site's data.

## DISCLAIMER

- The answers are only as right as the site's data and formulas. The site is not affiliated with this project, and its item data isn't included here.
- Many builds tie, so two runs can show different items with the same numbers.
- "Best found, not proven" means that the time ran out. The line also says how much better a build could still be.
