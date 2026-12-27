"""
Arcane Odyssey build solver, matched to https://ao-gear.pages.dev
=================================================================
Finds the best build for the goal and rules you give it, and proves nothing beats it.
Prints the build plus a link that opens it on the site.

    pip install numpy scipy ortools

    python ao_bounty_solver.py                      the bounty below, then what each rule costs you
    python ao_bounty_solver.py --set EP=1050 Size=220       the bounty with some rules changed

--goal, --min and --level start from a clean sheet (add --bounty to keep the bounty's rules):

    --goal Defense --min Power=100 Haste=100        any stat as the goal, any minimums
    --goal EP                                       EP as the goal
    --goal Power=2 Defense=0.1                      weighted goal
    --level 100                                     a lower player level

These add to whichever rules are in use:

    --max Size=250              maximums (EP, Drawback and Insanity work too)
    --shields --class-gear      allow shields; allow Arcanium, fighting style and Spirit gear
    --magic fire --style boxing your own magics and styles ("none" for none). Left out, it picks the best
    --drawback [N]              allow drawback, up to N if given
    --insanity N                allow up to N insanity
    --warded                    warding cancels insanity before that limit (which is then 0 if not given)
    --force NAME --ban NAME     items that must or must not be used; part of a name is enough
    --tier Grand                best jewel tier you can get
    --time 900                  seconds to spend before settling for the best build found so far
    --curve                     ceiling on the goal as the EP rule gets stricter
    --refresh                   re-download the site's data after an update

DATA: read straight from the site's own public data file, saved next to this script the
first time. If the download is blocked, open the site, save the equipment .bin file it
loads, and pass it with  --data equipment.bin

HOW IT WORKS
1. Pooled search. The site rounds every slot DOWN to 0.1, but jewels are whole tenths, so each
   item + modifier + enchant can be rounded up front. Any jewel can go in any socket, so then
   only count HOW MANY of each to use. This integer program gives a proven ceiling.
2. Shortlist. The same maths says how much of the goal each piece would cost you if forced in.
   Anything that would drop the build below the target is safely thrown away.
3. Exact search. With what is left, find the build. With Atlantean gear this models every slot
   separately, because what Atlantean adds depends on the jewels in that very piece.

The proof needs every legal build to be legal in step 1 too, with a goal at least as high as
the site would show. Any new rule has to go into pooled() AND exact().
"""
import argparse
import base64
import difflib
import itertools
import json
import math
import random
import re
import struct
import sys
import time
import urllib.error
import urllib.request
import zlib
from dataclasses import dataclass, field, replace
from fractions import Fraction
from pathlib import Path

import numpy as np
from ortools.linear_solver import pywraplp
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

SITE = "https://ao-gear.pages.dev"
CACHE = Path(__file__).with_name("ao_gear_equipment.bin")

# The bounty: what runs when no options are given
GOAL = "Power"                                                  # what to maximise
RULES = dict(Defense=1000, Dexterity=200, Size=200, EP=1100)    # EP must be ABOVE this
# Unless allowed: no shields, no class gear (Arcanium, Strength, Spirit), no drawback, no insanity

STATS = ["Power", "Defense", "Dexterity", "Size", "Range", "Haste",
         "Resistance", "Regeneration", "Pierce", "Warding", "Insanity", "Drawback"]
FLAT = ("Warding", "Insanity", "Drawback")                      # these don't grow with level or tier


# =================================================================== site data
def download(refresh):
    if CACHE.exists() and not refresh:
        return CACHE.read_bytes()

    def get(path):
        req = urllib.request.Request(f"{SITE}/{path.lstrip('/')}",
                                     headers={"User-Agent": "ao-bounty-solver/3.0"})
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.read()
    try:                                    # file names change on every site update, so look them up
        app = re.search(r"app\.[0-9a-f]+\.js", get("/").decode())[0]
        path = re.search(r"/data/equipment\.[0-9a-f]+\.bin", get(app).decode())[0]
        blob = get(path)
    except (urllib.error.URLError, TypeError, OSError) as err:
        sys.exit(f"Could not download the site's data ({err}).\n"
                 f"Open {SITE}, save the equipment .bin file it loads, then use --data FILE")
    CACHE.write_bytes(blob)
    return blob


class Reader:
    def __init__(self, buf):
        self.buf, self.pos = buf, 0

    def take(self, fmt):
        value = struct.unpack_from("<" + fmt, self.buf, self.pos)[0]
        self.pos += struct.calcsize("<" + fmt)
        return value


def text_table(buf):
    count = struct.unpack_from("<I", buf)[0]
    pos, out = 4 + 2 * count, []
    for size in struct.unpack_from(f"<{count}H", buf, 4):
        out.append(buf[pos:pos + size].decode()); pos += size
    return out


def load_site(blob):
    """Decodes the packed equipment file: one 32-bit word per item plus lookup tables."""
    count, start = struct.unpack_from("<II", blob)
    names = ["words", "shareIds", "statTypes", "names", "descriptions", "imageRefs", "imageHashes",
             "imageLiterals", "strings", "stats", "extras", "tables", "metadata"]
    if (start - 4) // 8 == 12:
        names.remove("imageLiterals")
    if (start - 4) // 8 != len(names):
        sys.exit("The site changed its data format, so this solver needs an update.")
    part = {}
    for k, name in enumerate(names):
        off, size = struct.unpack_from("<II", blob, 4 + 8 * k)
        part[name] = blob[off:off + size]

    strings = text_table(part["strings"])
    text = lambda r: strings[r.take("H")]
    stat_map = lambda r: {text(r): r.take("d") for _ in range(r.take("B"))}

    def level(r):
        v = r.take("B")
        return r.take("d") if v == 255 else v
    read = dict(
        text=text, stats=stat_map, level=level, number=lambda r: r.take("d"),
        texts=lambda r: [text(r) for _ in range(r.take("I"))],
        imbue=lambda r: dict(slot=r.take("d"), weights=stat_map(r)),
        bonus=lambda r: dict(stat=text(r), weight=r.take("d"), multiplier=r.take("d")))

    r = Reader(part["tables"])
    table = {key: [read[kind](r) for _ in range(r.take("B"))] for key, kind in
             [("rarity", "text"), ("equipType", "text"), ("minLevel", "level"),
              ("maxLevel", "level"), ("validModifiers", "texts"), ("statType", "text")]}
    r = Reader(part["stats"])
    stat_sets = [stat_map(r) for _ in range(r.take("H"))]

    fields = [("subType", "text"), ("baseName", "text"), ("magicId", "text"),
              ("fightingStyleId", "text"), ("weaponType", "text"), ("blockingPower", "number"),
              ("weight", "number"), ("flatStats", "stats"), ("armorImbue", "imbue"),
              ("variantBonus", "bonus")]
    r, extra = Reader(part["extras"]), {}
    while r.pos < len(r.buf):
        who, mask = r.take("H"), r.take("H")
        extra[who] = {f: read[kind](r) for k, (f, kind) in enumerate(fields) if mask >> k & 1}

    items, item_names = [], text_table(part["names"])
    for i in range(count):
        w = struct.unpack_from("<I", part["words"], 4 * i)[0]
        bits = lambda at, size: w >> at & (1 << size) - 1
        items.append(dict(
            name=item_names[i], shareId=struct.unpack_from("<H", part["shareIds"], 2 * i)[0],
            statType=table["statType"][part["statTypes"][i >> 2] >> (i & 3) * 2 & 3],
            equipType=table["equipType"][bits(2, 4)],
            # a jewel in a shield only changes its color, though the data gives it a socket
            jewelSlots=0 if table["equipType"][bits(2, 4)] == "Shield" else bits(6, 3),
            minLevel=table["minLevel"][bits(9, 4)], maxLevel=table["maxLevel"][bits(13, 5)],
            validModifiers=table["validModifiers"][bits(18, 3)], stats=stat_sets[bits(21, 9)],
            template=bool(bits(30, 2)), **extra.get(i, {})))
    return items, json.loads(part["metadata"])


# =================================================================== stat math
class Engine:
    """The site's formulas, written out. Variable names follow the in-game terms."""

    def __init__(self, blob, player_level=175):
        self.items, m = load_site(blob)
        self.level = player_level
        self.version = m["meta"]["gameVersion"]
        self.const, self.rule = m["constants"], m["calculationRules"]
        self.scale, self.gscale = m["scaling"]["itemStatScales"], self.const["globalScaling"]
        self.enchants = m["enchantments"]
        self.mods = {x["name"]: x for x in m["modifiers"]}
        self.factions = {x["name"]: x for x in m["factionModifiers"]}
        self.missing_order = self.mods["Atlantean"]["special"]["bonusStatOrder"]
        self.gem_base, self.awakenings = m["gems"], m["awakenings"]
        self.tiers = m["gems"]["tiers"]                         # Crude .. Perfect
        self.magics = {x["id"]: x["shareId"] for x in m["magics"]}
        self.styles = {x["id"]: x["shareId"] for x in m["fightingStyles"]}
        e, step = self.rule["ep"], player_level // self.rule["ep"]["tertiaryLevelStep"]
        exact = lambda x: Fraction(str(x))                      # EP weights kept exact for the search
        self.ep_exact = {s: Fraction(1) for s in STATS}
        self.ep_exact.update(Power=1 / exact(e["powerDivisor"]), Defense=1 / exact(e["defenseDivisor"]),
                             Warding=exact(e["wardingWeight"]) * step, Insanity=-exact(e["insanityWeight"]) * step,
                             Drawback=-exact(e["drawbackWeight"]) * step)
        self.ep_weight = {s: 1.0 for s in STATS}
        self.ep_weight.update(Power=1 / e["powerDivisor"], Defense=1 / e["defenseDivisor"],
                              Warding=e["wardingWeight"] * step, Insanity=-e["insanityWeight"] * step,
                              Drawback=-e["drawbackWeight"] * step)

    @staticmethod
    def slot(item):
        return {"Chestpiece": "chest", "Leggings": "legs", "Legging": "legs", "Boots": "legs",
                "Shield": "shield"}.get(item["equipType"], "accessory")

    def item_levels(self, item):
        """Levels the item can have for this player, highest first. Empty if it can't be worn."""
        lowest = int(item["minLevel"])
        if lowest > self.level:
            return []
        cap = int(min(item["maxLevel"] or self.level, self.level // 10 * 10 or 1))
        return sorted({lowest} | set(range(-(-lowest // 10) * 10, cap + 1, 10)), reverse=True)

    def item_stats(self, item, level, spirit_scale=1.0):
        out = {s: self.scale[s] * v * level for s, v in item["stats"].items()}
        if "variantBonus" in item:                              # dragon colours
            b = item["variantBonus"]
            out[b["stat"]] = self.scale[b["stat"]] * b["weight"] * b["multiplier"] * level + out.get(b["stat"], 0)
        if "armorImbue" in item:                                # Arcanium / fighting style gear
            c = self.const["imbue"]
            for s, w in item["armorImbue"]["weights"].items():
                factor = c["powerFactor" if s == "Power" else "defenseFactor" if s == "Defense" else "substatFactor"]
                out[s] = out.get(s, 0) + w * level * self.scale[s] * c["multiplier"] * factor * item["armorImbue"]["slot"]
        if "Power" in out and item["template"]:
            out["Power"] *= self.rule["armor"]["unattunedPowerMultiplier"]
        for s, v in item.get("flatStats", {}).items():
            out[s] = out.get(s, 0) + v
        if item["statType"] == "Spirit":
            out = {s: v * spirit_scale for s, v in out.items()}
        return out

    @staticmethod
    def enchant_stats(enchant, level):
        out = {s: v * level for s, v in enchant["stats"].items()}
        if enchant.get("special", {}).get("warding"):
            out["Warding"] = enchant["special"]["warding"]
        return out

    def modifier_stats(self, mod, base, level):
        """Everything except Gilded (adds a socket) and Atlantean (see essence)."""
        c = self.const["modifierBase"]
        if mod["name"] == "Imbued":
            r, have = self.rule["imbued"], [s for s in self.rule["imbued"]["statOrder"] if base.get(s, 0) > 0]
            n = len(have)
            boost = min(n, r["countCap"]) * r["countSlope"] + r["countIntercept"]
            kind = lambda s: 1 if s == "Power" else c["imbuedDefenseMultiplier"] if s == "Defense" else c["secondaryMultiplier"]
            out = {s: self.gscale[s] * (c["standardFactor"] * level / n * boost) * kind(s) for s in have}
            return {s: v for s, v in out.items() if v}
        kind = lambda s: 1 if s == "Power" else c["defenseMultiplier"] if s == "Defense" else c["secondaryMultiplier"]
        level = min(level, mod.get("capLevel") or level)            # some could stop growing at an item level
        return {s: c["standardFactor"] * self.gscale[s] * v * level * kind(s)
                for s, v in mod.get("givenStats", {}).items()}

    def essence(self, stat, level):
        c, a = self.const["modifierBase"], self.rule["atlantean"]
        v = c["atlanteanFactor"] * self.gscale[stat] * min(level, self.mods["Atlantean"].get("capLevel") or level)
        if stat == "Defense":
            return v * a["defenseFirstFactor"] * a["defenseSecondFactor"]
        return v if stat == "Power" else v * c["atlanteanSecondaryMultiplier"]

    def jewel(self, gem, tier=5, fused=None, fused_tier=5):
        """Fusing takes the better of 60% of a gem, or (gem + bonus) / 2, for each half."""
        c = self.const["jewel"]
        size = (self.level if self.level > 1 else self.const["maxLevel"]) / c["levelDivisor"]

        def parts(g, t):
            out, f = {}, (t + 1) / c["tierDivisor"]
            if g.get("stat"):
                kind = {"Defense": "defense", "Power": "power"}.get(g["stat"], "substat")
                out[g["stat"]] = self.gem_base["rareBaseValues"][kind] * size * f
            for s, v in g.get("stats", {}).items():
                out[s] = (self.gem_base["mysticBaseValues"][v] if isinstance(v, str) else v) * size * f
            return out, g.get("special", {}).get("drawback", 0)     # drawback ignores tier
        out, (own, drawback) = {}, parts(gem, tier)
        if fused is None:
            out = {s: floor1(v) for s, v in own.items()}
        else:
            other, extra = parts(fused, fused_tier)
            drawback = (drawback + extra) * c["fusionDrawbackMultiplier"]
            for half in (own, other):
                for s, v in half.items():
                    bonus = c["fusionBonus"].get(s, c["fusionBonus"]["Substat"])
                    main = v * c["fusionPrimaryMultiplier"]
                    out[s] = out.get(s, 0) + ((v + bonus) * 0.5 if v + bonus > main * 2 else main)
            out = {s: floor1(v) for s, v in out.items()}
        if drawback:
            out["Drawback"] = round(drawback, 1)
        return out

    def all_jewels(self, best_tier=5):
        """Every jewel up to a tier, best first, one for each distinct set of stats."""
        gems, out = self.gem_base["rare"] + self.gem_base["mystic"], {}
        tiers = range(best_tier, -1, -1)
        for i, a in enumerate(gems):
            options = [(a, t, None, 5) for t in tiers]
            options += [(a, t, b, u) for b in gems[i:] for t in tiers for u in tiers]
            for j in options:
                stats = {s: v for s, v in self.jewel(*j).items() if v}
                if stats:
                    out.setdefault(tuple(sorted(stats.items())), (j, stats))
        return list(out.values())

    def given(self, total, ench):
        """The stat Atlantean gives: the first one at exactly 0. total: the item with its jewels."""
        return next((s for s in self.missing_order if total.get(s, 0) + ench.get(s, 0) == 0), "Power")

    def slot_total(self, piece, spirit_scale=1.0):
        """One slot, rounded down to 0.1 exactly like the site does."""
        item, level, enchant = piece["item"], piece["level"], piece["enchant"]
        base = self.item_stats(item, level, spirit_scale)
        total = dict(base)

        def add(stats):
            for s, v in stats.items():
                total[s] = total.get(s, 0) + v
        if piece["modifier"] == "Imbued":
            add(self.modifier_stats(self.mods["Imbued"], base, level))
        for j in piece["jewels"]:                              # (gem, tier, fused gem or None, fused tier)
            add(self.jewel(*j))
        ench = self.enchant_stats(enchant, level) if enchant else {}
        gives = None
        if piece["modifier"] == "Atlantean" and not (enchant and enchant["name"] == "Virtuous"):
            gives = self.given(total, ench)
        add(ench)
        if gives:
            add({gives: self.essence(gives, level), "Insanity": 1})
        elif piece["modifier"] not in (None, "Imbued", "Atlantean"):
            add(self.modifier_stats(self.mods[piece["modifier"]], base, level))
        if piece["faction"]:
            add(self.modifier_stats(self.factions[piece["faction"]], base, level))
        return {s: floor1(v) for s, v in total.items()}

    def total(self, pieces, points=(0, 0, 0, 0)):
        """The totals the site shows. points = (Magic, Strength, Weapons, Spirit)."""
        out, spirit_scale = {}, self.spirit_scale(points)
        for p in filter(None, pieces):
            for s, v in self.slot_total(p, spirit_scale).items():
                out[s] = out.get(s, 0) + v
        out = {s: round(math.floor(round(v * 10, 8)) / 10, 1) for s, v in out.items()}
        for s, cap in (("Warding", "warding"), ("Insanity", "insanity")):
            if s in out:
                out[s] = min(out[s], self.const["caps"][cap])
        out["EP"] = math.floor(sum(v * self.ep_weight[s] for s, v in out.items()) * 100 + 0.5) / 100
        return out

    # ---- class rules
    def class_of(self, points):
        """points = (Magic, Strength, Weapons, Spirit). Shares are of the points SPENT."""
        spent, c = sum(points), self.const["buildClassification"]
        if not spent:
            return "No build"
        mag, stg, wpn, spi = (p / spent for p in points)
        lo, hi, hybrid, pure = c["savantMinRatio"], c["savantMaxRatio"], c["hybridRatio"], c["pureRatio"]
        if all(lo <= x < hi for x in (mag, stg, wpn, spi)):
            return "Savant"
        for a, b, name in ((spi, mag, "Paladin"), (spi, stg, "Juggernaut"), (spi, wpn, "Knight"),
                           (mag, stg, "Warlock"), (mag, wpn, "Conjurer"), (stg, wpn, "Warlord")):
            if a >= hybrid and b >= hybrid:
                return name
        for x, name in ((spi, "Oracle"), (mag, "Mage"), (stg, "Berserker"), (wpn, "Warrior")):
            if x >= pure:
                return name
        for x, other, name in ((spi, wpn, "Oracle"), (mag, wpn, "Mage"), (stg, wpn, "Berserker"), (wpn, spi, "Warrior")):
            if x >= c["dominantRatio"] and other < c["subRatio"]:
                return name
        return "Savant"

    def ability_slots(self, name):
        """(magics, fighting styles) the class may pick."""
        a = self.awakenings.get(name)
        if a is None: return 1, 1
        if a["secondMagic"]: return 2, 0
        if a["secondFightingStyle"]: return 0, 2
        return int(not a["forgetMagic"]), int(not a["forgetMelee"])

    def spirit_scale(self, points):
        """Share of ALL points the level allows, not of the points spent."""
        c, most = self.const["spiritArmor"], self.level * self.const["statPointsPerLevel"]
        return min(max((points[3] / most if most else 0) * c["ratioMultiplier"], c["minScale"]), c["maxScale"])

    # ---- share link, every field except reagents, Dragonblood and Blood Disease
    def link(self, slots, points=(0, 0, 0, 0), magics=(), styles=()):
        """slots: six entries in site order (3 accessories, chest, legs, shield), None if empty."""
        bits = []
        put = lambda v, n: bits.extend(int(v) >> k & 1 for k in range(n - 1, -1, -1))
        n_mag, n_sty = self.ability_slots(self.class_of(points))
        ids = [self.magics.get(x, 0) for x in (list(magics) + ["", ""])[:2]]
        ids += [self.styles.get(x, 0) for x in (list(styles) + ["", ""])[:2]]
        ids = [v if k % 2 < (n_mag if k < 2 else n_sty) else 0 for k, v in enumerate(ids)]
        spent = [(k, p) for k, p in enumerate(points) if p]
        put(7, 8); put(self.level, 8)
        put(bool(spent) + sum(2 << k for k, v in enumerate(ids) if v), 7)
        if spent:
            put(len(spent), 3)
            for k, p in spent: put(k, 2); put(p, 9)
        for v in ids:
            if v: put(v, 24)
        while slots and slots[-1] is None: slots = slots[:-1]
        put(len(slots), 3)
        for p in slots:
            put(p is not None, 1)
            if p is None: continue
            share = [p["enchant"]["shareId"] if p["enchant"] else 0,
                     self.mods[p["modifier"]]["shareId"] if p["modifier"] else 0,
                     self.factions[p["faction"]]["shareId"] if p["faction"] else 0]
            put(p["item"]["shareId"], 16)
            put(1 * (p["level"] != self.level) | 2 * bool(share[0]) | 4 * bool(share[1])
                | 8 * bool(p["jewels"]) | 16 * bool(share[2]), 5)
            if p["level"] != self.level: put(p["level"], 8)
            for v in share:
                if v: put(v, 16)
            if p["jewels"]: put(len(p["jewels"]), 3)
            for g, t, f, ft in p["jewels"]:
                put(1 | 2 * (t != 5) | 16 * bool(f) | 32 * bool(f and ft != 5), 8)
                put(g["shareId"], 16)
                if t != 5: put(t, 3)
                if f: put(f["shareId"], 16)
                if f and ft != 5: put(ft, 3)
        bits += [0] * (-len(bits) % 8)
        raw = bytes(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8))
        z = zlib.compressobj(6, zlib.DEFLATED, -11, 4)
        packed = b"\xc7" + z.compress(raw) + z.flush()
        return base64.urlsafe_b64encode(min(raw, packed, key=len)).decode().rstrip("=")

    # ---- what the site refuses to equip: the reasons it lists, in its order
    def problems(self, slots, magics, styles):
        out, acc = [], slots[:3]
        name = lambda p: p["item"].get("baseName") or p["item"]["name"]
        for k, p in enumerate(slots):
            why = []
            if p:
                i, others = p["item"], [q for j, q in enumerate(acc) if q and j != k]
                if i["minLevel"] > self.level: why.append("Level")
                if i["template"] and i["statType"] == "Arcanium" and magics: why.append("Magic")
                if "magicId" in i and i["magicId"] not in magics: why.append("Magic")
                if i["template"] and i["statType"] == "Strength" and styles: why.append("Style")
                if "fightingStyleId" in i and i["fightingStyleId"] not in styles: why.append("Style")
                if k < 3:
                    if any(name(q) == name(p) for q in others): why.append("Duplicate")
                    for sub in ("Amulet", "Helmet"):
                        if i.get("subType") == sub and any(q["item"].get("subType") == sub for q in others): why.append(sub)
            out.append(why)
        return out


def floor1(x):
    return math.floor(x * 10) / 10


# =================================================================== what to search for
@dataclass
class Ask:
    goal: dict = field(default_factory=lambda: {GOAL: Fraction(1)})     # stat or EP -> weight
    low: dict = field(default_factory=lambda: dict(RULES))              # minimums; EP must be ABOVE its one
    high: dict = field(default_factory=dict)                            # maximums
    shields: bool = False
    class_gear: bool = False
    magics: tuple = None                                                # None: pick the best
    styles: tuple = None
    drawback: float = 0
    insanity: int = 0
    warded: bool = False                                                # warding cancels insanity first
    force: list = field(default_factory=list)                           # one set of shareIds per forced item
    ban: set = field(default_factory=set)
    tier: int = 5
    ties: bool = False                                                  # keep all that EP could want, even under a maximum

    @property
    def atlantean(self):
        return self.warded or self.insanity > 0

    def weights(self, eng):
        """The goal as one exact weight per stat, with EP written out."""
        ep = self.goal.get("EP", 0)
        return {s: Fraction(self.goal.get(s, 0)) + ep * eng.ep_exact[s] for s in STATS}

    def senses(self, eng):
        """(stats where more can help, stats where less can help). In both: it has to be exact."""
        more, less = set(), set()

        def wants(weights, flip=False):
            for s, w in weights.items():
                if w: (more if (w > 0) != flip else less).add(s)
        wants(self.weights(eng))
        for limits, flip in ((self.low, False), (self.high, True)):
            for s in limits:
                wants(eng.ep_exact if s == "EP" else {s: 1}, flip)
        less |= {"Insanity", "Drawback"}
        if self.warded: more.add("Warding")
        for s, w in eng.ep_exact.items():                       # ties are broken by EP where that is free
            if self.ties and w or s not in more | less: (more if w > 0 else less).add(s)
        return more, less


def goal_units(eng, ask):
    """Whole-number weights, so the goal can be compared exactly: goal = units / per."""
    w = ask.weights(eng)
    size = math.lcm(*(x.denominator for x in w.values()))
    whole = {s: int(x * size) for s, x in w.items()}
    share = math.gcd(*whole.values()) or 1
    return {s: x // share for s, x in whole.items()}, Fraction(10 * size, share)


def ep_units(eng):
    size = math.lcm(*(x.denominator for x in eng.ep_exact.values()))
    return {s: int(x * size) for s, x in eng.ep_exact.items()}, 10 * size


def in_units(units, totals):
    return sum(k * round(10 * totals.get(s, 0)) for s, k in units.items())


def ep_limit(per, value, above):
    """Smallest EP in units that shows as more than value, or the largest that shows as at most value."""
    shown = lambda k: math.floor(k / per * 100 + 0.5) / 100
    k = math.floor(value * per) - 2
    while shown(k) <= value: k += 1
    return k if above else k - 1


def undominated(rows):
    """True for each row that no other row matches or beats in every column (first one wins a tie)."""
    rows = np.asarray(rows, float)
    out = np.ones(len(rows), bool)
    for start in range(0, len(rows), 200):
        part = rows[start:start + 200, None]
        beats = (rows[None] >= part).all(axis=2)                # beats[i, j]: j is at least as good as i
        equal = (rows[None] == part).all(axis=2)
        later = np.arange(len(rows))[None] >= np.arange(start, start + len(part))[:, None]
        out[start:start + 200] = ~(beats & ~(equal & later)).any(axis=1)
    return out


def prune(entries, group, score):
    """Drops entries that another entry of the same group matches or beats."""
    groups = {}
    for x in entries:
        groups.setdefault(group(x), []).append(x)
    return [x for g in groups.values() for x, ok in zip(g, undominated([score(x) for x in g])) if ok]


# =================================================================== what can go in a slot
def owner(item):
    return item.get("magicId") or item.get("fightingStyleId")


def item_choices(eng, ask, any_level, score):
    """Every item the rules allow, with every level and modifier worth having."""
    for item in eng.items:
        kind = eng.slot(item)
        if item["shareId"] in ask.ban or kind == "shield" and not ask.shields:
            continue
        if item["statType"] != "Normal":
            if not ask.class_gear:
                continue
            mine = {"Arcanium": ask.magics, "Strength": ask.styles}.get(item["statType"])
            if mine is not None and (bool(mine) if item["template"] else owner(item) not in mine):
                continue
        levels = eng.item_levels(item)
        if not levels:
            continue
        top = eng.item_stats(item, levels[0])
        if top.get("Drawback", 0) > ask.drawback or top.get("Insanity", 0) > 0 and not ask.atlantean:
            continue
        found, valid = [], item["validModifiers"]
        for level in levels if any_level or min(top.values(), default=0) < 0 else levels[:1]:
            base = eng.item_stats(item, level)

            def add(stats, mod=None, faction=None, gives=None, fallback=False, zero=False):
                total = dict(base)
                for s, v in stats.items():
                    total[s] = total.get(s, 0) + v
                found.append(dict(item=item, kind=kind, level=level, modifier=mod, faction=faction, base=base,
                                  gives=gives, fallback=fallback, zero=zero, stats=total,
                                  sockets=item["jewelSlots"] + (mod == "Gilded")))
            add({})
            for name in valid:
                if name in eng.mods and name != "Atlantean":
                    add(eng.modifier_stats(eng.mods[name], base, level), mod=name)
                elif name in eng.factions:
                    add(eng.modifier_stats(eng.factions[name], base, level), faction=name)
            if ask.atlantean and "Atlantean" in valid:          # one choice per stat the essence could give
                for faction in [None] + [f for f in valid if f in eng.factions]:
                    extra = eng.modifier_stats(eng.factions[faction], base, level) if faction else {}
                    for s in eng.missing_order + ["fallback"]:
                        stat = "Power" if s == "fallback" else s
                        zero = s != "fallback" and base.get(s, 0) < 0     # needs jewels that bring it to exactly 0
                        if s != "fallback" and base.get(s, 0) > 0:
                            continue
                        gain = dict(extra); gain[stat] = gain.get(stat, 0) + eng.essence(stat, level)
                        add({**gain, "Insanity": gain.get("Insanity", 0) + 1}, "Atlantean", faction, stat, s == "fallback", zero)
        yield prune(found, lambda c: (c["level"], c["gives"], c["fallback"], c["zero"]), lambda c: score(c["stats"]) + [c["sockets"]])


def columns(eng, ask, rounding=True):
    """Every useful piece (item + level + modifier + enchant) and jewel, with stats in tenths.

    Jewel stats are whole tenths already, so the site's rounding of a slot only depends on the
    piece: it can be done here, and the searches need no rounding at all. rounding=False leaves
    it out, for the "before rounding" ceilings: enchants then stay a separate list, by level."""
    more, less = ask.senses(eng)
    signs = np.array([[(s in more) for s in STATS], [-(s in less) for s in STATS]], float)
    score = lambda stats: [sign * stats.get(s, 0) for row in signs for s, sign in zip(STATS, row) if sign]
    scores = lambda table: np.hstack([table[:, row != 0] * row[row != 0] for row in signs])
    any_level = any(s in less for s in STATS if s not in FLAT)  # with a maximum, weaker can be better
    vector = lambda stats: np.array([10.0 * stats.get(s, 0) for s in STATS])

    # Which stats a piece already has decides what Atlantean adds, so only compare like with like
    has = lambda stats: tuple(bool(stats.get(s)) for s in eng.missing_order) if ask.atlantean else ()
    enchants, pieces = {(0, ()): [(None, {})]}, []
    every_item = list(item_choices(eng, ask, any_level, score))
    # Jewels can also bring a negative stat to exactly 0, and the site takes it for a missing one then. So on an item with
    # one of these stats, an otherwise weaker jewel can be right because it brings another amount of it.
    below = lambda c: tuple(s for s in eng.missing_order if c["modifier"] == "Atlantean" and c["base"].get(s, 0) < 0)
    kinds = {below(c) for choices in every_item for c in choices}
    negative = [s for s in eng.missing_order if any(s in some for some in kinds)]
    amounts = lambda stats, some: tuple(round(10 * stats.get(s, 0)) for s in some)
    every = [j for j in eng.all_jewels(ask.tier) if j[1].get("Drawback", 0) <= ask.drawback]
    usual = {id(j) for j in prune(every, lambda j: has(j[1]), lambda j: score(j[1]))}
    useful = usual | {id(j) for some in kinds if some for j in prune(every, lambda j: (has(j[1]), amounts(j[1], some)), lambda j: score(j[1]))}
    jewels = [(*j, np.round(vector(j[1])), id(j) in usual) for j in every if id(j) in useful]
    reach = {(s, 0): {0} for s in negative}                     # how much of a stat so many jewels can bring

    def reachable(stat, lack, sockets):
        if (stat, sockets) not in reach:
            reachable(stat, 0, sockets - 1)
            reach[stat, sockets] = {x + round(10 * j[1].get(stat, 0)) for x in reach[stat, sockets - 1] for j in jewels} | reach[stat, sockets - 1]
        return abs(lack - round(lack)) < 1e-6 and round(lack) in reach[stat, sockets]

    def enchants_at(level, exactly=()):
        if (level, exactly) not in enchants:
            some = [(None, {})] + [(e, eng.enchant_stats(e, level)) for e in eng.enchants]
            enchants[level, exactly] = prune(some, lambda e: (bool(e[0]) and e[0]["name"] == "Virtuous", has(e[1]), amounts(e[1], exactly)),
                                             lambda e: score(e[1]))
        return enchants[level, exactly]
    for choices in every_item:
        found = []
        for c in choices:
            under = below(c)
            for enchant, extra in enchants_at(0) if c["kind"] == "shield" or not rounding else enchants_at(c["level"], under):
                needs, bars, odd, zero = frozenset(), None, None, None      # stats its jewels must bring / must not bring
                if under and not (enchant and enchant["name"] == "Virtuous"):
                    # odd: what decides if jewels cancel one of its stats out. zero: the stat they have to cancel, and how much that takes
                    lacks = {s: -10 * (c["base"][s] + extra.get(s, 0)) for s in under}
                    before = [s for s in under if (c["fallback"] or eng.missing_order.index(s) < eng.missing_order.index(c["gives"]))
                              and (not rounding or reachable(s, lacks[s], c["sockets"]))]
                    if c["zero"]:
                        lack = lacks[c["gives"]]
                        if rounding and not reachable(c["gives"], lack, c["sockets"]): continue
                        zero = c["gives"], round(lack) if rounding else lack
                        before.append(c["gives"])
                    if before: odd = c["gives"], c["fallback"], c["zero"], tuple((s, c["base"][s], extra.get(s, 0)) for s in before)
                elif c["zero"]: continue
                if c["modifier"] == "Atlantean":
                    missing = [s for s in eng.missing_order if not c["base"].get(s)]
                    if c["zero"]:
                        missing = [s for s in missing if eng.missing_order.index(s) < eng.missing_order.index(c["gives"])]
                    elif not c["fallback"]:
                        bars = c["gives"]; missing = missing[:missing.index(bars)]
                    needs = frozenset(s for s in missing if not extra.get(s))
                    if enchant and enchant["name"] == "Virtuous" or bars and extra.get(bars) \
                            or rounding and len(needs) > 4 * c["sockets"]:
                        continue
                found.append((c, enchant, needs, bars, vector(c["stats"]) + vector(extra), extra, odd, zero))
        if not found:
            continue
        table = np.array([f[4] for f in found])
        edges = (table == 0) | (np.abs(table - np.round(table)) < 1e-6)
        if rounding:                                            # right on a tenth it can also show one less, see Noise
            table = np.where(np.array([s in FLAT for s in STATS]), table, np.floor(table + 1e-6))
        rank = np.column_stack([scores(table), [f[0]["sockets"] for f in found]])
        groups = {}
        for i, f in enumerate(found):
            groups.setdefault((f[2], f[3], None if rounding else f[0]["level"], f[6]), []).append(i)
        for rows in groups.values():
            for i, ok in zip(rows, undominated(rank[rows])):
                if ok:
                    c, enchant, needs, bars, _, extra, odd, zero = found[i]
                    # What the site adds up per stat: pieces that agree on it have the same float noise
                    edge = [bool(edges[i][k]) and (c["base"].get(s, 0), c["stats"].get(s, 0), extra.get(s, 0)) for k, s in enumerate(STATS)]
                    pieces.append(dict(item=c["item"], kind=c["kind"], level=c["level"], modifier=c["modifier"],
                                       faction=c["faction"], base=c["base"], enchant=enchant, sockets=c["sockets"], needs=needs,
                                       bars=bars, tenths=table[i], rank=rank[i], edge=edge, odd=odd, zero=zero))
    apart = [] if rounding else [(lv, e, stats, vector(stats)) for lv in sorted({p["level"] for p in pieces if p["kind"] != "shield"})
                                 for e, stats in enchants_at(lv, tuple(negative)) if e]
    return pieces, jewels, apart


def picky(piece):
    """An Atlantean piece that only works with the right jewels on it."""
    return bool(piece["needs"] or piece["bars"] or piece["odd"])


def outclassed(ask, pieces):
    """Drops pieces that could always be swapped for one of a better item without breaking a rule."""
    pinned, out = set().union(*ask.force), []
    sub = lambda p: p["item"].get("subType") if p["item"].get("subType") in ("Amulet", "Helmet") else None
    name = lambda p: p["item"].get("baseName") or p["item"]["name"]
    for kind, enough in (("accessory", 3), ("chest", 1), ("legs", 1), ("shield", 1)):
        group = sorted((p for p in pieces if p["kind"] == kind), key=lambda p: -p["rank"].sum())
        if not group:
            continue
        kept, keep = np.empty((len(group), len(group[0]["rank"]))), []
        for p in group:
            better = set()
            for k in np.flatnonzero((kept[:len(keep)] >= p["rank"]).all(axis=1)):
                q = keep[k]                                     # the swap must not add a limit, an ability or a need
                if not q["odd"] and sub(q) in (None, sub(p)) and (not owner(q["item"]) or owner(q["item"]) == owner(p["item"])) \
                        and not q["item"]["template"] and q["needs"] <= p["needs"] and q["bars"] in (None, p["bars"]):
                    better.add(name(q))
                    if len(better) == enough: break
            # Two other accessories may already be in use, so it takes three better ones to be sure
            if len(better) < enough or p["item"]["shareId"] in pinned:
                kept[len(keep)] = p["rank"]; keep.append(p)
        out += keep
    return out


# =================================================================== step 1: pooled search
def pooled(eng, ask, cols=None, whole=True, rounding=True, seconds=60, tie=None, top=None):
    """(ceiling on the goal in units (see goal_units), pieces it used), or None if the rules can't be met.
    whole=False gives (ceiling, goal lost by forcing each piece in, the same for each jewel).
    tie=N looks for the most EP among builds with goal N instead. top: a ceiling already known."""
    pieces, jewels, enchants = cols or columns(eng, ask, rounding)
    every, usual = jewels, np.array([j[3] for j in jewels], bool)
    if ask.atlantean: jewels = [j for j in every if j[3]] + every    # first the ones on normal pieces, then on picky ones
    single = len(jewels) - len(every) if ask.atlantean else len(jewels)
    n_items, n_gems = len(pieces), len(pieces) + len(jewels)
    n = n_gems + len(enchants)
    abilities = sorted({(p["item"]["statType"], owner(p["item"])) for p in pieces if owner(p["item"])})
    w0 = n + len(abilities); width = w0 + 2                     # last two: warding and insanity after their caps
    if not n_items:
        return None if ask.low or ask.force else (0.0, []) if whole else (0.0, np.zeros(0), np.zeros(len(every)))
    table = np.zeros((width, len(STATS)))
    table[:n] = [p["tenths"] for p in pieces] + [j[2] for j in jewels] + [e[3] for e in enchants]
    slots = 6 if ask.shields else 5
    # The site can show up to a tenth per slot less than this: always before rounding, and through
    # float noise after it (see Noise). That is harmless while more is better, but a maximum or a
    # negative weight needs that much leeway.
    slack = {s: 0 if s in FLAT else slots for s in STATS}

    def line(units):
        """A weighted sum of displayed stats: its coefficients, and the leeway up and down."""
        row = table @ np.array([0.0 if s in ("Warding", "Insanity") else units.get(s, 0) for s in STATS])
        row[w0], row[w0 + 1] = 10 * units.get("Warding", 0), 10 * units.get("Insanity", 0)
        return row, sum(w * slack[s] for s, w in units.items() if w > 0), sum(-w * slack[s] for s, w in units.items() if w < 0)

    rows, low, high = [], [], []

    def rule(cells, lo, hi):
        if cells or lo > 0 or hi < 0:
            rows.append(cells); low.append(lo); high.append(hi)
    dense = lambda row: {j: row[j] for j in np.flatnonzero(row)}
    where = lambda test, value=lambda p: 1.0: {j: value(p) for j, p in enumerate(pieces) if test(p)}
    sockets = lambda p: -float(p["sockets"])
    for kind, count in (("accessory", 3), ("chest", 1), ("legs", 1), ("shield", 1)):
        rule(where(lambda p: p["kind"] == kind), 0, count)
    for sub in ("Amulet", "Helmet"):
        rule(where(lambda p: p["kind"] == "accessory" and p["item"].get("subType") == sub), 0, 1)
    same = {}
    for j, p in enumerate(pieces):
        same.setdefault(p["item"].get("baseName") or p["item"]["name"], {})[j] = 1.0
    for cells in same.values():
        rule(cells, 0, 1)
    for ids in ask.force:
        rule(where(lambda p: p["item"]["shareId"] in ids), 1, np.inf)
    for half in (False, True) if ask.atlantean else (False,):
        start, end = (n_items + single, n_gems) if half else (n_items, n_items + single)
        rule({**where(lambda p: p["sockets"] and picky(p) == half, sockets), **{j: 1.0 for j in range(start, end)}}, -np.inf, 0)
    worn = lambda test: where(lambda p: p["kind"] != "shield" and test(p), lambda p: -1.0)
    for level in sorted({e[0] for e in enchants}):              # one enchant per piece
        rule({**worn(lambda p: p["level"] == level), **{n_gems + k: 1.0 for k, e in enumerate(enchants) if e[0] == level}}, -np.inf, 0)
    if ask.atlantean:                                           # what Atlantean pieces need from their jewels
        charms = lambda test: {n_gems + k for k, e in enumerate(enchants) if test(e)}
        if enchants:                                            # Virtuous removes Atlantean
            rule({**worn(lambda p: p["modifier"] != "Atlantean"),
                  **{j: 1.0 for j in charms(lambda e: e[1]["name"] == "Virtuous")}}, -np.inf, 0)
        for s in eng.missing_order:
            gems, spells = {n_items + k for k, j in enumerate(jewels) if k >= single and j[1].get(s)}, charms(lambda e: e[2].get(s))
            rule({**where(lambda p: s in p["needs"]), **{j: -1.0 for j in gems | spells}}, -np.inf, 0)
            rule({**where(lambda p: p["sockets"] and picky(p) and p["bars"] != s, sockets), **{j: 1.0 for j in gems}}, -np.inf, 0)
            if spells: rule({**worn(lambda p: p["bars"] != s), **{j: 1.0 for j in spells}}, -np.inf, 0)
            zero = lambda p: bool(p["zero"]) and p["zero"][0] == s       # the jewels on these bring exactly that much of it
            if any(map(zero, pieces)):
                brings = {j: table[j, STATS.index(s)] for j in gems}; most = max(brings.values(), default=0)
                rule({**where(zero, lambda p: p["zero"][1]), **{j: -table[j, STATS.index(s)] for j in gems | spells}}, -np.inf, 1e-6)
                rule({**where(zero, lambda p: -max(p["zero"][1], 0)), **where(lambda p: p["sockets"] and picky(p) and p["bars"] != s and not zero(p), lambda p: -most * p["sockets"]), **brings}, -np.inf, 1e-6)
    ep, ep_per = ep_units(eng)
    for name, value in ask.low.items():
        row, _, down = line(ep if name == "EP" else {name: 1})
        rule(dense(row), (ep_limit(ep_per, value, True) if name == "EP" else math.ceil(value * 10 - 1e-6)) - down, np.inf)
    for name, value in ask.high.items():
        row, up, _ = line(ep if name == "EP" else {name: 1})
        rule(dense(row), -np.inf, (ep_limit(ep_per, value, False) if name == "EP" else math.floor(value * 10 + 1e-6)) + up)
    drawback, insane, ward = (table[:, STATS.index(s)] for s in ("Drawback", "Insanity", "Warding"))
    if math.isfinite(ask.drawback):
        rule(dense(drawback), -np.inf, 10 * ask.drawback + slack["Drawback"])
    rule(dense(insane - ward if ask.warded else insane), -np.inf, 10 * ask.insanity)
    for k, (raw, cap) in enumerate(((ward, "warding"), (insane, "insanity"))):
        raw, cap = raw / 10, eng.const["caps"][cap]
        most = slots * (raw[:n_items].max(initial=0) + raw[n_gems:n].max(initial=0))
        raw[w0 + k] = -1.0
        rule(dense(raw), 0, np.inf)                             # capped <= real total
        raw[:w0] *= min(1.0, cap / most) if most else 1.0
        rule(dense(raw), -np.inf, 0)                            # and not lower than the cap makes it
    if abilities:                                               # 2 magics, or 2 styles, or 1 of each
        at = {a: n + k for k, a in enumerate(abilities)}
        typed = {}
        for j, p in enumerate(pieces):
            if owner(p["item"]): typed.setdefault(p["item"]["shareId"], (p["item"], {}))[1][j] = 1.0
        for item, cells in typed.values():
            rule({**cells, at[item["statType"], owner(item)]: -1.0}, -np.inf, 0)
        for kinds, limit in ability_limits(ask):
            rule({k: 1.0 for a, k in at.items() if a[0] in kinds}, 0, limit)
        for (stat_type, _), k in at.items():                    # untyped gear is refused once an ability is picked
            blank = where(lambda p: p["item"]["template"] and p["item"]["statType"] == stat_type, lambda p: 0.2)
            if blank: rule({**blank, k: 1.0}, -np.inf, 1)

    row, _, extra = line(goal_units(eng, ask)[0])
    if tie is not None:
        rows.append(dense(row)); low.append(tie - extra); high.append(np.inf)
        row, _, extra = line(ep)
    i, j, v = zip(*((r, c, x) for r, cells in enumerate(rows) for c, x in cells.items()))
    A = csr_matrix((v, (i, j)), shape=(len(rows), width))
    low, high = np.array(low, float), np.array(high, float)
    upper = np.array([1.0] * n_items + [30.0] * len(jewels) + [5.0] * len(enchants) + [1.0] * len(abilities)
                     + [eng.const["caps"]["warding"], eng.const["caps"]["insanity"]])
    size = max(1.0, np.abs(row).max())                          # keeps the solvers' tolerances meaningful
    le, ge = np.isfinite(high), np.isfinite(low)
    ans = linprog(-row / size, A_ub=vstack([A[le], -A[ge]]), b_ub=np.concatenate([high[le], -low[ge]]),
                  bounds=np.column_stack([np.zeros(width), upper]), method="highs")
    if ans.status == 2:
        return None
    if ans.status != 0:
        raise RuntimeError(f"pooled search failed: {ans.message}")
    most, loss = -ans.fun * size, np.maximum(ans.lower.marginals, 0) * size
    if not whole:
        lost = loss[n_gems - len(every):n_gems].copy()
        if ask.atlantean: lost[usual] = np.minimum(lost[usual], loss[n_items:n_items + single])
        return most + extra, loss[:n_items], lost

    # Whole numbers only. Try the cheapest choices first: if that answer costs less than anything
    # left out would, leaving it out changed nothing. Otherwise let in what could still matter.
    # A piece that some other item outclasses is not needed either.
    if tie is None and top is not None:                         # only now: in the step above it would hide the losses
        A = vstack([A, csr_matrix(row)]).tocsc()
        low, high = np.append(low, -np.inf), np.append(high, top + 1e-3)
    end, reach = time.monotonic() + seconds, max(abs(most) * 0.005, 1.0)
    if tie is None and top is not None: reach += max(0.0, most + extra - top)
    while True:
        near = loss <= reach + max(0.5, abs(most) * 1e-6)
        everything, near[n:] = near[:n].all(), True
        if rounding and near[:n_items].sum() < 8000:            # with more, looking takes longer than it saves
            best = {id(p) for p in outclassed(ask, [pieces[k] for k in np.flatnonzero(near[:n_items])])}
            near[:n_items] = [id(p) in best for p in pieces]
        use = np.flatnonzero(near)
        status, dual, x = whole_numbers(row[use] / size, A[:, use].tocsr(), low, high, upper[use], use < w0,
                                        max(1.0, end - time.monotonic()))
        if status == pywraplp.Solver.INFEASIBLE:
            if everything: return None
            reach *= 2; continue
        picked = [pieces[k] for k, v in zip(use, x) if v > 0.5 and k < n_items]
        bound = dual * size                                     # still a true ceiling if time ran out
        if everything or most - bound <= reach or time.monotonic() > end:
            return min(most, bound if everything else max(bound, most - reach)) + extra, picked
        reach = most - bound


def whole_numbers(gain, A, low, high, upper, whole, seconds):
    """Maximises gain @ x with low <= A @ x <= high and 0 <= x <= upper. Returns (status, ceiling, x).
    SCIP, because scipy's milp (HiGHS 1.12) can crash Python outright on small problems like these."""
    solver = pywraplp.Solver.CreateSolver("SCIP")
    solver.SetTimeLimit(int(seconds * 1000))
    x = [solver.IntVar(0, float(u), "") if w else solver.NumVar(0, float(u), "") for u, w in zip(upper, whole)]
    for r in range(A.shape[0]):
        row = solver.Constraint(float(low[r]), float(high[r]))
        for k in range(A.indptr[r], A.indptr[r + 1]):
            row.SetCoefficient(x[A.indices[k]], float(A.data[k]))
    for v, g in zip(x, gain): solver.Objective().SetCoefficient(v, float(g))
    solver.Objective().SetMaximization()
    options = pywraplp.MPSolverParameters()
    options.SetDoubleParam(options.RELATIVE_MIP_GAP, 1e-7)
    status = solver.Solve(options)
    if status not in (solver.OPTIMAL, solver.FEASIBLE):
        return status, math.inf, []
    return status, solver.Objective().BestBound(), [v.solution_value() for v in x]


def ability_limits(ask):
    """How many magics and styles are still free to choose. Named ones count as taken."""
    named = {"Arcanium": ask.magics, "Strength": ask.styles}
    free = tuple(k for k, v in named.items() if v is None)
    taken = sum(len(v) for v in named.values() if v)
    return [(free, 2 - taken)] + [((k,), len(v)) for k, v in named.items() if v is not None]


# =================================================================== steps 2 + 3: exact search
class Noise:
    """The site adds a slot up in floating point, so three jewels of 11.2 make 33.599999 and show as
    33.5. This finds which stats of a slot show a tenth less than they should, for its best jewel order."""

    def __init__(self, eng, more, less):
        self.eng, self.seen = eng, {}
        self.sign = np.array([(s in more) - (s in less) for s in STATS])

    def orders(self, piece, jewels):
        """{shortfall per stat in tenths: jewel order that gives it}"""
        at = {id(j): k for k, j in enumerate(jewels)}
        key = (id(piece), tuple(sorted(at)) if len(at) == len(jewels) else tuple(sorted(id(j) for j in jewels)))
        if key not in self.seen:
            want, out = piece["tenths"] + sum(j[2] for j in jewels), {}
            tried = set()
            for order in itertools.permutations(sorted(jewels, key=id)):
                ids = tuple(map(id, order))
                if ids in tried: continue
                tried.add(ids)
                if piece["odd"] and self.gives(piece, order) != piece["odd"][0]: continue       # not what this piece stands for
                got = self.eng.slot_total({**piece, "jewels": [j[0] for j in order]})
                short = tuple(int(w) - round(10 * got.get(s, 0)) for s, w in zip(STATS, want))
                out.setdefault(short, order)
            self.seen[key] = out
        return self.seen[key]

    def gives(self, piece, order):
        total, ench = dict(piece["base"]), piece["enchant"]
        for j in order:
            for s, v in j[1].items(): total[s] = total.get(s, 0) + v
        return self.eng.given(total, self.eng.enchant_stats(ench, piece["level"]) if ench else {})

    def best(self, piece, jewels, wanted=None):
        """The jewel order with the wanted shortfall, or else the one that costs the least."""
        out = self.orders(piece, jewels)
        if not out: return tuple(jewels)
        return out[wanted] if wanted in out else out[min(out, key=lambda short: (np.dot(short, self.sign), short))]


def exact(eng, ask, cols, relaxed=None, target=None, ceiling=None, seconds=60, tie_break=False, hint=None, split=True):
    """Best build whose goal is at least `target`, in whole units (see goal_units).

    Returns (build, its goal, status, bound). Status "none" means no build reaches the target,
    "unknown" that time ran out first. Nothing beats the bound. tie_break=True maximises EP instead.
    split=False puts all jewels in one pool and checks afterwards which
    piece each can go on. That is faster, and "none" is still a proof, as the pool allows every legal
    build. Status "stuck" means too many of its answers turned out not to work."""
    deadline = time.monotonic() + seconds
    pieces, jewels, _ = cols
    if target is not None and relaxed:                          # the shortlist
        room = relaxed[0] - target + 0.5                        # goals are whole units, so half of one is safe
        pieces, jewels = ([x for x, loss in zip(part, losses) if loss <= room] for part, losses in zip(cols, relaxed[1:]))
    if len(pieces) < 8000: pieces = outclassed(ask, pieces)
    more, less = ask.senses(eng)
    noise, m, groups = Noise(eng, more, less), cp_model.CpModel(), []
    kinds = ("accessory", "accessory", "accessory", "chest", "legs", "shield")
    grown = [k for k, s in enumerate(STATS) if s not in FLAT]
    for group, kind_of in [((k,), None) for k in kinds] if split else [(kinds, False), (kinds, True)][:1 + ask.atlantean]:
        pool = [(p, m.new_bool_var("")) for p in pieces if p["kind"] in group and kind_of in (None, picky(p))]
        most = sum(sorted((p["sockets"] for p, _ in pool), reverse=True)[:len(group)])
        gems = [(j, m.new_int_var(0, most, ""), m.new_bool_var("")) for j in jewels] if most else []
        for j, k, on in gems: m.add(k <= most * on); m.add(k >= on)
        strange = [on for j, _, on in gems if not j[3]]         # jewels that are only worth it on an odd piece
        if strange: m.add(sum(strange) <= len(strange) * sum(v for p, v in pool if p["odd"]))
        if gems: m.add(sum(k for _, k, _ in gems) <= sum(p["sockets"] * v for p, v in pool))
        if split: m.add_at_most_one(v for _, v in pool)
        for s in eng.missing_order if ask.atlantean else ():    # Atlantean gives the first stat missing
            needy, barred = ([v for p, v in pool if s in p["needs"]], [v for p, v in pool if p["bars"] == s])
            brings = [(k, on) for j, k, on in gems if j[1].get(s)]
            if needy: m.add(sum(needy) <= sum(k for k, _ in brings))
            if barred and brings:                               # its jewels all go on other pieces
                m.add(sum(k for k, _ in brings) <= sum(p["sockets"] * v for p, v in pool if p["bars"] != s))
            zero = [(p["zero"][1], v) for p, v in pool if p["zero"] and p["zero"][0] == s]
            if zero:                                            # these take exactly so much of it
                amount, most_of = sum(int(j[2][STATS.index(s)]) * k for j, k, _ in gems), max((int(j[2][STATS.index(s)]) for j, _, _ in gems), default=0)
                exactly = sum(x * v for x, v in zero)
                m.add(amount >= exactly)
                m.add(amount <= exactly + sum(most_of * p["sockets"] * v for p, v in pool if not (p["zero"] and p["zero"][0] == s) and p["bars"] != s))
        short = {}                                              # shows a tenth less, see Noise
        for k in grown if split else ():
            edge = [v for p, v in pool if p["edge"][k]]
            if edge:
                short[k] = m.new_bool_var(""); m.add(short[k] <= sum(edge))
        groups.append((pool, gems, short))
    if split:                                                   # order does not matter
        for (a, *_), (b, *_) in zip(groups[:2], groups[1:3]):
            m.add(sum(i * v for i, (_, v) in enumerate(a, 1)) <= sum(i * v for i, (_, v) in enumerate(b, 1)))

    everything = [(p, v) for pool, _, _ in groups for p, v in pool]
    for kind in dict.fromkeys(kinds):
        m.add(sum(v for p, v in everything if p["kind"] == kind) <= kinds.count(kind))
    limited, picked = {}, {}
    for p, v in everything:
        item = p["item"]
        limited.setdefault(item.get("baseName") or item["name"], []).append(v)
        if p["kind"] == "accessory" and item.get("subType") in ("Amulet", "Helmet"):
            limited.setdefault(("type", item["subType"]), []).append(v)
        if owner(item):
            m.add_implication(v, picked.setdefault((item["statType"], owner(item)), m.new_bool_var("")))
    for group in limited.values():
        m.add_at_most_one(group)
    for ids in ask.force:
        m.add_bool_or([v for p, v in everything if p["item"]["shareId"] in ids])
    for allowed, limit in ability_limits(ask):
        m.add(sum(v for a, v in picked.items() if a[0] in allowed) <= limit)
    for p, v in everything:
        if p["item"]["template"]:
            for a, w in picked.items():
                if a[0] == p["item"]["statType"]: m.add_implication(v, ~w)

    terms = [(p["tenths"], v) for p, v in everything] + [(j[2], k) for _, gems, _ in groups for j, k, _ in gems]
    total = {s: sum(int(t[k]) * v for t, v in terms if t[k]) - sum(g[2][k] for g in groups if k in g[2])
             for k, s in enumerate(STATS)}
    real = dict(total)
    for s in ("Warding", "Insanity"):
        cap = 10 * eng.const["caps"][s.lower()]
        total[s] = m.new_int_var(0, cap, "")
        m.add_min_equality(total[s], [real[s], cap])
    m.add(real["Insanity"] <= 10 * ask.insanity + (real["Warding"] if ask.warded else 0))
    if math.isfinite(ask.drawback): m.add(total["Drawback"] <= math.floor(ask.drawback * 10 + 1e-6))
    ep, ep_per = ep_units(eng)
    total_ep = sum(k * total[s] for s, k in ep.items())
    for s, value in ask.low.items():
        if s == "EP": m.add(total_ep >= ep_limit(ep_per, value, True))
        else: m.add(total[s] >= math.ceil(value * 10 - 1e-6))
    for s, value in ask.high.items():
        if s == "EP": m.add(total_ep <= ep_limit(ep_per, value, False))
        else: m.add(total[s] <= math.floor(value * 10 + 1e-6))
    units = goal_units(eng, ask)[0]
    goal = sum(k * total[s] for s, k in units.items())
    if target is not None: m.add(goal >= target)
    if ceiling is not None: m.add(goal <= ceiling)
    m.maximize(total_ep if tie_break else goal)
    if hint:
        for g, (pool, gems, _) in enumerate(groups):
            worn = [p for p in (hint[g:g + 1] if split else hint) if p and (split or g == picky(p["piece"]))]
            for p, v in pool: m.add_hint(v, any(p is w["piece"] for w in worn))
            for j, k, _ in gems: m.add_hint(k, sum(w["jewels"].count(j[0]) for w in worn))

    def works(build):
        value = in_units(units, eng.total(build, points_for(eng, ask, build)[0]))
        return (target is None or value >= target) and not check(eng, ask, build), value

    def dress(piece, order):
        return {**{k: piece[k] for k in ("item", "level", "modifier", "faction", "enchant")},
                "piece": piece, "jewels": [j[0] for j in order]}
    known = {}

    def explain(g, piece, jewels, claimed):
        """Teaches the model which shortfalls are real for these jewels on this kind of piece."""
        added, (pool, gems, short) = False, groups[g]
        outcomes = noise.orders(piece, jewels)
        for k in short:
            if not piece["edge"][k] or {o[k] for o in outcomes} >= {claimed[k]}:
                continue
            count = {}
            for j in jewels:
                if j[2][k]: count[j[2][k]] = count.get(j[2][k], 0) + 1
            if (k, piece["edge"][k], tuple(sorted(count.items()))) in known:
                continue
            known[k, piece["edge"][k], tuple(sorted(count.items()))] = added = True
            for other, (pool, gems, short) in enumerate(groups):    # true for every slot
                same = [v for p, v in pool if p["edge"][k] == piece["edge"][k]]
                if not same or k not in short: continue
                unlike = []                                     # literals saying the slot is something else
                for x in sorted({j[2][k] for j, _, _ in gems if j[2][k]} | set(count)):
                    n = sum(c for j, c, _ in gems if j[2][k] == x)
                    for test in (n <= count.get(x, 0) - 1, n >= count.get(x, 0) + 1):
                        if isinstance(test, bool) and not test: continue
                        b = m.new_bool_var(""); unlike.append(b); m.add(test).only_enforce_if(b)
                this = m.new_bool_var(""); m.add(sum(same) == this)
                m.add_bool_or([~this, *unlike, ~short[k] if claimed[k] else short[k]])
        return added

    def spoil(piece, jewels):
        """Tells the model that these jewels don't make Atlantean give what this kind of piece stands for."""
        stats = [STATS.index(s) for s, *_ in piece["odd"][3]]
        pattern = lambda j: tuple(int(j[2][k]) for k in stats)
        count = {}
        for j in jewels: count[pattern(j)] = count.get(pattern(j), 0) + 1
        count.pop((0,) * len(stats), None)
        for pool, gems, _ in groups:                            # true for every slot
            same = [v for p, v in pool if p["odd"] == piece["odd"]]
            if not same: continue
            unlike = []
            for x, n in count.items():
                here = sum(k for j, k, _ in gems if pattern(j) == x)
                for test in (here <= n - 1, here >= n + 1):
                    if isinstance(test, bool) and not test: continue
                    b = m.new_bool_var(""); unlike.append(b); m.add(test).only_enforce_if(b)
            others = [on for j, _, on in gems if any(pattern(j)) and pattern(j) not in count]
            m.add_bool_or([*unlike, *others, ~(this := m.new_bool_var(""))]); m.add(sum(same) == this)

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    shuffle, misses = random.Random(1), 0
    while (left := deadline - time.monotonic()) > 0:
        solver.parameters.max_time_in_seconds = left
        status = solver.solve(m)
        if status == cp_model.INFEASIBLE:
            return None, None, "none", None
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break
        bound = math.floor(solver.best_objective_bound + 1e-6)
        slots, differs, pools = [], [], []                                 # (piece or None, its jewels, the shortfall claimed)
        for pool, gems, short in groups:
            loose = [j for j, k, _ in gems for _ in range(solver.value(k))]
            chosen = [p for p, v in pool if solver.value(v)]
            claimed = tuple(solver.value(short[k]) if k in short else 0 for k in range(len(STATS)))
            pools.append((chosen, loose))
            slots += [(p, loose, claimed) for p in chosen] or ([(None, [], None)] if split else [])
            differs += [~v if solver.value(v) else v for _, v in pool]
            for _, k, on in gems:
                if not solver.value(on): differs.append(on); continue
                other = m.new_bool_var(""); differs.append(other)
                m.add(k != solver.value(k)).only_enforce_if(other)
        if split:
            wrong = {(p["odd"], tuple(sorted(id(j) for j in own))): (p, own) for p, own, _ in slots if p and not noise.orders(p, own)}
            if wrong:
                for slot in wrong.values(): spoil(*slot)
                continue
            build = [p and dress(p, noise.best(p, own, claimed)) for p, own, claimed in slots]
            good, value = works(build)
            if good: return build, value, "found", bound
            if any([explain(g, *slot) for g, slot in enumerate(slots) if slot[0] and not slot[0]["odd"]]):
                continue                                        # the model knows better now
            if any(p and p["odd"] for p, _, _ in slots):        # only some orders are allowed there, so try them all
                for orders in itertools.product(*[noise.orders(p, own).values() if p else [None] for p, own, _ in slots]):
                    build = [p and dress(p, order) for (p, _, _), order in zip(slots, orders)]
                    good, value = works(build)
                    if good: return build, value, "found", bound
        else:                                                   # find out which jewels go together
            worn = [p for p, _, _ in slots]
            by_kind = [[p for p in worn if p["kind"] == kind] for kind in dict.fromkeys(kinds)]
            places = [p for some, size in zip(by_kind, (3, 1, 1, 1)) for p in some + [None] * (size - len(some))]
            for _ in range(200):
                dressed = {}
                for some, loose in pools:
                    shuffle.shuffle(loose); at = 0
                    for p in some:
                        dressed[id(p)] = dress(p, noise.best(p, loose[at:at + p["sockets"]])); at += p["sockets"]
                build = [p and dressed[id(p)] for p in places]
                good, value = works(build)
                if good: return build, value, "found", bound
                if time.monotonic() > deadline: break
            # Not by luck, so look properly, but only at these pieces. If they can't do it, rule them out
            retry = exact(eng, ask, (worn, jewels, []), None, target, None, max(1, min(10, deadline - time.monotonic())), tie_break)
            if retry[0]: return retry[0], retry[1], "found", bound
            misses += 1
            if retry[2] != "none" or misses >= 25: return None, None, "stuck", bound
            chosen = {id(p) for p in worn}
            m.add_bool_or([~v if id(p) in chosen else v for p, v in everything])
            m.clear_hints()
            continue
        m.add_bool_or(differs)                                  # misses for some other reason: skip just this build
        m.clear_hints()
    return None, None, "unknown", None


def points_for(eng, ask, build):
    """(stat points, magics, styles) that let the player use the build, with Spirit gear at full strength."""
    ids = lambda key: tuple(sorted({p["item"][key] for p in build if p and key in p["item"]}))
    magics = ids("magicId") if ask.magics is None else tuple(ask.magics)
    styles = ids("fightingStyleId") if ask.styles is None else tuple(ask.styles)
    if not (magics or styles or any(p and p["item"]["statType"] == "Spirit" for p in build)):
        return (0, 0, 0, 0), magics, styles
    c, most = eng.const["spiritArmor"], eng.level * eng.const["statPointsPerLevel"]
    spirit = math.ceil(most * c["maxScale"] / c["ratioMultiplier"])
    rest = most - spirit; half = rest // 2; quarter = (rest - half) // 2
    for mag, stg in ((half, quarter), (rest, 0), (0, rest)):
        points = (mag, stg, rest - mag - stg, spirit)
        n_mag, n_sty = eng.ability_slots(eng.class_of(points))
        if n_mag >= len(magics) and n_sty >= len(styles) and eng.spirit_scale(points) >= c["maxScale"]:
            return points, magics, styles
    raise RuntimeError(f"no stat points at level {eng.level} allow {magics + styles}")


def check(eng, ask, build):
    """Rebuilds the build with the site's math. Returns everything wrong with it, normally nothing."""
    worn = [p for p in build if p]
    points, magics, styles = points_for(eng, ask, build)
    t, raw = eng.total(build, points), [eng.slot_total(p) for p in worn]
    bad, good = (sum(r.get(s, 0) for r in raw) for s in ("Insanity", "Warding"))
    out = [f"{s} too low" for s, v in ask.low.items() if not (t["EP"] > v if s == "EP" else t.get(s, 0) >= v)]
    out += [f"{s} too high" for s, v in ask.high.items() if t.get(s, 0) > v]
    out += [w for why in eng.problems(build, magics, styles) for w in why]
    out += ["too many jewels" for p in worn if len(p["jewels"]) > p["item"]["jewelSlots"] + (p["modifier"] == "Gilded")]
    out += ["wrong item level" for p in worn if p["level"] not in eng.item_levels(p["item"])]
    out += ["jewel tier" for p in worn for _, t1, b, t2 in p["jewels"] if t1 > ask.tier or b and t2 > ask.tier]
    out += ["banned item" for p in worn if p["item"]["shareId"] in ask.ban]
    out += ["forced item missing" for ids in ask.force if not any(p["item"]["shareId"] in ids for p in worn)]
    if bad - (good if ask.warded else 0) > ask.insanity: out.append("insanity")
    if t.get("Drawback", 0) > ask.drawback: out.append("drawback")
    if not ask.shields and build[5:] and build[5]: out.append("shield")
    if not ask.class_gear and any(p["item"]["statType"] != "Normal" for p in worn): out.append("class gear")
    return out


@dataclass
class Answer:
    build: list = None
    goal: float = None
    bound: float = None                                         # nothing legal beats this
    proven: bool = False                                        # with no build: proven impossible
    tie_proven: bool = True                                     # nothing with the same goal has more EP


def best_build(eng, ask, seconds=600, say=lambda text: None):
    end = time.monotonic() + seconds
    left = lambda: end - time.monotonic()
    cols, per = columns(eng, ask), goal_units(eng, ask)[1]
    if any(not any(p["item"]["shareId"] in ids for p in cols[0]) for ids in ask.force):
        return Answer(proven=True)
    relaxed = pooled(eng, ask, cols, whole=False)
    simple = relaxed and pooled(eng, ask, rounding=False, seconds=max(5, min(60, seconds / 5)))
    if simple is None:
        return Answer(proven=True)
    top = bound = math.floor(min(simple[0], relaxed[0]) + 1e-3)
    build = value = None
    # The pool counts a goal before float noise, so there a build can sit above a bound that it doesn't
    # really reach. Only the ceiling of the pooled search holds for both ways of counting.
    cap = lambda: bound if split else top

    # It rarely matters which piece a jewel is on, so all jewels can go in one pool, which is much
    # faster. Unless showing less can be better: then float noise can make a build legal.
    split = any(s in ask.senses(eng)[1] for s in STATS if s not in FLAT)
    if split or ask.atlantean:                                  # start from what the pooled search would wear
        whole = pooled(eng, ask, cols, seconds=max(5, min(90, seconds / 5)), top=top)
        if whole is None:
            return Answer(proven=True)
        top = bound = math.floor(min(whole[0], top) + 1e-3)
        for target in (top, None) if whole[1] else ():
            if not build:
                build, value = exact(eng, ask, (whole[1], *cols[1:]), None, target, None, max(1, min(8, left())))[:2]
    say(f"  nothing can beat {float(top / per):.2f} ({len(cols[0])} pieces and {len(cols[1])} jewels to pick from)")

    # Find a good build: aim for the ceiling and lower the bar until something fits. Everything
    # the shortlist drops is worse than the bar, so a finished search is the true best.
    gap, step, turn = 0, max(1, abs(top) // 1000), max(5, min(20, seconds / 10))
    while build is None and left() > 0:
        target = top - gap if gap <= abs(top) else None         # None: no bar at all, consider everything
        build, value, status, seen = exact(eng, ask, cols, relaxed, target, cap(), min(turn, left()), split=split)
        if status == "none":
            if target is None:
                return Answer(proven=True)
            bound = min(bound, target - 1)
        elif status == "stuck":                                 # look harder, without lowering the bar
            split, bound = True, min(bound, seen)
            continue
        elif build:
            bound = min(bound, seen)
        elif target is None:
            turn *= 2
        gap = max(step, gap * 2)
    if build is None:
        return Answer(bound=float(bound / per))

    # Then prove nothing beats it, or find what does
    while value < bound and left() > 0:
        say(f"  found {float(value / per):.2f}, checking whether anything up to {float(bound / per):.2f} beats it")
        better, new, status, seen = exact(eng, ask, cols, relaxed, value + 1, cap(), left(), split=split)
        if status == "none":
            bound = value
        elif better:
            build, value, bound = better, new, min(bound, seen)
        elif status == "stuck":
            split, bound = True, min(bound, seen)
    if set(ask.goal) != {"EP"}:                                 # of the builds that tie, take the most EP
        ties, most = [(build, value)], math.inf                 # most: no tie has more EP than this
        # With a maximum on a stat, the columns lack what only adds more of it. EP could want just that.
        every = replace(ask, ties=True)
        if every.senses(eng) != ask.senses(eng):
            ask, cols = every, columns(eng, every)
            relaxed = pooled(eng, ask, cols, whole=False)
        if split or ask.atlantean:
            liked = pooled(eng, ask, cols, seconds=max(5, min(60, left())), tie=value)
            if liked: most = liked[0]
            if liked and liked[1]:
                ties.append(exact(eng, ask, (liked[1], *cols[1:]), None, value, None, 8, True)[:2])
        if not ties[-1][0] or len(ties) < 2:
            *found, status, seen = exact(eng, ask, cols, relaxed, value, None, max(5, min(30, left())), True, build, split)
            ties.append(found)
            if status == "found": most = min(most, seen)
        ep = lambda b: in_units(ep_units(eng)[0], eng.total(b, points_for(eng, ask, b)[0]))
        build, value = max((t for t in ties if t[0]), key=lambda t: (t[1], ep(t[0])))
        return Answer(build, float(value / per), float(bound / per), value >= bound, ep(build) >= math.floor(most + 1e-3))
    return Answer(build, float(value / per), float(bound / per), value >= bound)


def ceiling(eng, ask, seconds=60):
    """The most the goal could be before the site's rounding, as text. When the time runs out, no build passes
    the number either, but the real ceiling can be lower."""
    end = time.monotonic() + seconds
    top = pooled(eng, ask, rounding=False, seconds=seconds)
    if top is None: return "impossible"
    return f"{top[0] / float(goal_units(eng, ask)[1]):.2f}" + " (or less, the time ran out)" * (time.monotonic() > end)


# =================================================================== output
def show(eng, ask, build):
    points, magics, styles = points_for(eng, ask, build)

    def gem_name(a, t, b, u):
        grade = lambda x: "" if x == len(eng.tiers) - 1 else eng.tiers[x] + " "
        if b is None: return grade(t) + a["name"]
        if a is b and t == u: return f"Empowered {grade(t)}{a['name']}"
        return f"{grade(t)}{a['name']}-{grade(u)}{b['name']}"
    for p in filter(None, build):
        mods = " + ".join(x for x in (p["modifier"], p["faction"]) if x) or "no modifier"
        print(f"  {p['item']['name']} (L{p['level']}) | {p['enchant']['name'] if p['enchant'] else 'no enchant'}"
              f" | {mods} | {', '.join(gem_name(*j) for j in p['jewels']) or 'no jewels'}")
    if any(points):
        print(f"  Class: {eng.class_of(points)}, with Magic {points[0]}, Strength {points[1]}, Weapons {points[2]}, "
              f"Spirit {points[3]}" + (f"; uses {', '.join(magics + styles)}" if magics + styles else ""))
    t = eng.total(build, points)
    print("  " + ", ".join(f"{s} {t[s]:g}" for s in STATS + ["EP"] if t.get(s)))
    print(f"  {SITE}/?build=" + eng.link(build, points, magics, styles))


def describe(eng, ask):
    goal = " + ".join(s if w == 1 else f"{float(w):g} x {s}" for s, w in ask.goal.items())
    names = {x["shareId"]: x.get("baseName", x["name"]) if x["statType"] != "Normal" else x["name"] for x in eng.items}
    rules = [f"{s} {'>' if s == 'EP' else '>='} {v:g}" for s, v in ask.low.items()]
    rules += [f"{s} <= {v:g}" for s, v in ask.high.items()]
    if ask.atlantean: rules.append(f"insanity {'after warding ' if ask.warded else ''}<= {ask.insanity}")
    if ask.drawback: rules.append("any drawback" if ask.drawback == math.inf else f"drawback <= {ask.drawback:g}")
    if ask.shields: rules.append("shields allowed")
    if ask.class_gear: rules.append("class gear allowed")
    for label, mine in (("magic", ask.magics), ("style", ask.styles)):
        if mine is not None: rules.append(f"{label}: {', '.join(mine) or 'none'}")
    if ask.tier < 5: rules.append(f"jewels up to {eng.tiers[ask.tier]}")
    rules += [f"must use {names[min(ids)]}" for ids in ask.force]
    print(f"Goal: most {goal}, player level {eng.level}")
    print("Rules: " + (", ".join(rules) or "none"))
    if ask.ban:
        banned = sorted({names[i] for i in ask.ban})
        print(f"Banned: {', '.join(banned[:8])}" + (f" and {len(banned) - 8} more" if len(banned) > 8 else ""))
    return goal


# =================================================================== command line
def find_items(eng, text):
    """Items matching a name: the exact name if there is one, otherwise every name with all the words."""
    plain = lambda x: " ".join(re.sub(r"[^a-z0-9 ]", "", x.lower()).split())
    want = plain(text)
    exactly = [x for x in eng.items if want in (plain(x["name"]), plain(x.get("baseName", "")))]
    found = exactly or [x for x in eng.items if want and all(w in plain(x["name"]) for w in want.split())]
    if not found:
        close = difflib.get_close_matches(want, {plain(x["name"]): 0 for x in eng.items}, 3)
        near = [x["name"] for c in close for x in eng.items if plain(x["name"]) == c]
        sys.exit(f"No item called '{text}'." + (f" Did you mean {' or '.join(near)}?" if near else ""))
    return found


def forced(eng, ask, text):
    found = find_items(eng, text)
    names = sorted({x.get("baseName") or x["name"] for x in found})
    if len(names) > 1:
        sys.exit(f"'{text}' matches {len(names)} items, so say which one: {', '.join(names[:12])}"
                 + ("..." if len(names) > 12 else ""))
    why = []
    for x in found:
        kinds = {"Arcanium": ask.magics, "Strength": ask.styles}
        if x["shareId"] in ask.ban: why.append("it is also banned")
        elif x["minLevel"] > eng.level: why.append(f"it needs level {x['minLevel']:g}")
        elif eng.slot(x) == "shield" and not ask.shields: why.append("shields are off (add --shields)")
        elif x["statType"] != "Normal" and not ask.class_gear: why.append("class gear is off (add --class-gear)")
        elif eng.item_stats(x, x["minLevel"]).get("Drawback", 0) > ask.drawback:
            why.append("it has more drawback than allowed (add --drawback)")
        elif kinds.get(x["statType"]) is not None and not x["template"] and owner(x) not in kinds[x["statType"]]:
            why.append(f"it needs {owner(x)}")
        else: return {x["shareId"] for x in found}
    sys.exit(f"Can't use {names[0]}: {why[0]}.")


def numbers(pairs, option):
    out = {}
    for pair in pairs:
        name, _, value = pair.partition("=")
        stat = next((s for s in STATS + ["EP"] if s.lower() == name.lower()), None)
        try:
            out[stat] = float(value)
        except ValueError:
            stat = None
        if stat is None or not math.isfinite(out[stat]):
            sys.exit(f"{option} {pair}: expected STAT=NUMBER, with one of {', '.join(STATS + ['EP'])}")
    return out


def read_goal(words):
    out = {}
    for word in words:
        name, _, value = word.partition("=")
        stat = next((s for s in STATS + ["EP"] if s.lower() == name.lower()), None)
        try:
            weight = Fraction(value or "1")
        except (ValueError, ZeroDivisionError):
            stat = None
        if stat is None:
            sys.exit(f"--goal {word}: expected STAT or STAT=WEIGHT, with one of {', '.join(STATS + ['EP'])}")
        if weight.limit_denominator(1000) != weight or abs(weight) > 1000:
            sys.exit(f"--goal {word}: weights can have 3 decimals and go up to 1000")
        if weight: out[stat] = weight
    if not out: sys.exit("--goal needs at least one weight that isn't 0")
    return out


def abilities_named(words, known, option):
    if words is None or [w.lower() for w in words] == ["none"]:
        return None if words is None else ()
    out = []
    for word in words:
        want = word.lower().replace(" ", "-")
        hits = [k for k in known if k == want] or [k for k in known if want in k]
        if len(hits) != 1:
            sys.exit(f"{option} {word}: pick from {', '.join(known)}, or none")
        out.append(hits[0])
    return tuple(dict.fromkeys(out))


def read_ask(eng, args):
    fresh = not args.bounty and (args.goal or args.min or args.level is not None)
    ask = Ask(low={} if fresh else dict(RULES), warded=args.warded, shields=args.shields)
    if args.goal: ask.goal = read_goal(args.goal)
    ask.low.update(numbers(args.min, "--min")); ask.low.update(numbers(args.set, "--set"))
    ask.low = {s: v for s, v in ask.low.items() if v}
    ask.high = numbers(args.max, "--max")
    ask.drawback = min(args.drawback, ask.high.pop("Drawback", math.inf)) if args.drawback is not None \
        else ask.high.pop("Drawback", 0)
    limit = ask.high.pop("Insanity", 0 if args.insanity is None else args.insanity)
    if limit < 0 or ask.drawback < 0: sys.exit("Limits can't be negative")
    ask.insanity = int(limit if args.insanity is None else min(limit, args.insanity))
    ask.magics = abilities_named(args.magic, eng.magics, "--magic")
    ask.styles = abilities_named(args.style, eng.styles, "--style")
    if len(ask.magics or ()) + len(ask.styles or ()) > 2:
        sys.exit("No class has more than two magics and styles together")
    ask.class_gear = args.class_gear or bool(ask.magics or ask.styles)
    tiers = [t.lower() for t in eng.tiers]
    if args.tier.lower() not in tiers: sys.exit(f"--tier: pick from {', '.join(eng.tiers)}")
    ask.tier = tiers.index(args.tier.lower())
    for text in args.ban: ask.ban |= {x["shareId"] for x in find_items(eng, text)}
    ask.force = [forced(eng, ask, text) for text in args.force]
    return ask


def main():
    ap = argparse.ArgumentParser(description="Arcane Odyssey build solver for ao-gear.pages.dev",
                                 epilog="--goal, --min and --level drop the bounty's rules unless --bounty is given.")
    many = dict(nargs="+", default=[], action="extend")
    ap.add_argument("--data", help="use this equipment .bin instead of downloading it")
    ap.add_argument("--refresh", action="store_true", help="download the site's data again")
    ap.add_argument("--level", type=int, help="player level (default 175)")
    ap.add_argument("--goal", metavar="STAT[=WEIGHT]", help="what to maximise, e.g. EP, or Power=2 Defense=0.1", **many)
    ap.add_argument("--min", metavar="STAT=N", help="minimums (EP must be above its one)", **many)
    ap.add_argument("--max", metavar="STAT=N", help="maximums", **many)
    ap.add_argument("--set", metavar="STAT=N", help="change the bounty's minimums, e.g. EP=1050 (0 removes one)", **many)
    ap.add_argument("--bounty", action="store_true", help="keep the bounty's rules with --goal, --min or --level")
    ap.add_argument("--shields", action="store_true", help="allow shields")
    ap.add_argument("--class-gear", action="store_true", help="allow Arcanium, fighting style and Spirit gear")
    ap.add_argument("--magic", nargs="+", metavar="NAME", help="your magics, or none (turns on class gear)")
    ap.add_argument("--style", nargs="+", metavar="NAME", help="your fighting styles, or none (turns on class gear)")
    ap.add_argument("--drawback", nargs="?", type=float, const=math.inf, metavar="N", help="allow drawback, up to N if given")
    ap.add_argument("--insanity", type=int, metavar="N", help="allow up to N insanity")
    ap.add_argument("--warded", action="store_true", help="warding cancels insanity before that limit")
    ap.add_argument("--force", nargs="+", default=[], action="extend", metavar="NAME", help="items the build must use (quote names with spaces)")
    ap.add_argument("--ban", nargs="+", default=[], action="extend", metavar="NAME", help="items it must not use; bans every match")
    ap.add_argument("--tier", default="Perfect", help="best jewel tier allowed, Crude to Perfect")
    ap.add_argument("--time", type=float, default=600, metavar="SECONDS", help="time limit for the search (default 600)")
    ap.add_argument("--curve", action="store_true", help="ceiling on the goal for a range of EP rules")
    args = ap.parse_args()
    level = 175 if args.level is None else args.level
    blob = Path(args.data).read_bytes() if args.data else download(args.refresh)
    eng = Engine(blob, level)
    if not 1 <= level <= eng.const["maxLevel"]: sys.exit(f"--level must be from 1 to {eng.const['maxLevel']}")
    ask = read_ask(eng, args)
    print(f"AO Gear data {eng.version}, {len(eng.items)} items")
    goal = describe(eng, ask)

    if args.curve:
        if "EP" not in ask.low: sys.exit("--curve needs an EP minimum")
        for ep in range(int(ask.low["EP"]) - 40, int(ask.low["EP"]) + 60, 5):
            top = ceiling(eng, replace(ask, low={**ask.low, "EP": ep}))
            print(f"  EP {ep}: " + (top if top == "impossible" else f"{goal} up to {top}"), flush=True)
        return
    print("Searching...", flush=True)
    ans = best_build(eng, ask, args.time, lambda text: print(text, flush=True))
    if ans.build is None:
        return print("\nNo build can meet these rules (proven)." if ans.proven else
                     f"\nRan out of time before finding a build, so there may still be one (goal at most {ans.bound:.2f}). "
                     "Try a higher --time.")
    wrong = check(eng, ask, ans.build)
    if wrong: sys.exit(f"Bug: the build breaks its own rules ({', '.join(wrong)})")
    print(f"\nBEST BUILD ({'proven, nothing beats it' if ans.proven else f'best found, not proven: at most {ans.bound:.2f} is possible'})")
    show(eng, ask, ans.build)
    if len(ask.goal) > 1 or ask.goal.get("EP", 1) != 1: print(f"  Goal: {ans.goal:g}")
    if ans.proven and not ans.tie_proven:
        print(f"  Note: not every tie was checked, so a build with the same {goal} could still have more EP.")
    if ask.class_gear and any(s in ask.senses(eng)[1] for s in STATS if s not in FLAT):
        print("  Note: assumes Spirit gear at full strength. Under a maximum, spending fewer points could do better.")
    if ask.atlantean:
        return
    print("\nDROP ONE RULE (ceiling before the site's per-slot rounding)")
    print(f"  all rules: {goal} {ceiling(eng, ask)}")
    tests = [(f"no {s} rule", replace(ask, low={k: v for k, v in ask.low.items() if k != s})) for s in ask.low]
    tests += [(f"no {s} maximum", replace(ask, high={k: v for k, v in ask.high.items() if k != s})) for s in ask.high]
    if not ask.shields: tests.append(("shields allowed", replace(ask, shields=True)))
    if not ask.class_gear: tests.append(("class / Arcanium gear allowed", replace(ask, class_gear=True)))
    if not ask.drawback: tests.append(("drawback allowed", replace(ask, drawback=math.inf)))
    for label, other in tests:
        print(f"  {label}: {goal} {ceiling(eng, other)}", flush=True)


if __name__ == "__main__":
    main()
