"""
Arcane Odyssey build solver, matched to https://ao-gear.pages.dev
=================================================================
First Contact Iteration: the first version, for one bounty only. Kept as it was on 24 December 2026,
apart from this note and the file name below. Known mistake: "shields allowed" is too high, because
it counts a jewel socket in shields, where jewels only change a color. The later versions fixed that.

Finds the build with the highest power that still meets RULES below, and proves nothing
beats it. Prints the build plus a link that opens it on the site.

    pip install numpy scipy ortools

    python first_contact.py                  best build, then what each rule costs you
    python first_contact.py --warded         also allow Atlantean, if warding cancels it (slow)
    python first_contact.py --curve          power ceiling as the EP rule gets stricter
    python first_contact.py --set EP=1050 Size=220       try different rules
    python first_contact.py --refresh        re-download the site's data after an update

DATA: read straight from the site's own public data file, saved next to this script the
first time. If the download is blocked, open the site, save the equipment .bin file it
loads, and pass it with  --data equipment.bin

HOW IT WORKS
1. Pooled search. Stats add up and any enchant or jewel can go on any piece, so first only
   count HOW MANY of each to use. This small integer program gives a proven ceiling.
2. Shortlist. The same maths says how much power each piece would cost you if forced in.
   Anything that would drop the build below the target is safely thrown away.
3. Exact search. With what is left, model all five slots separately, including the site's
   habit of rounding every slot DOWN to 0.1. That matters: these builds clear the bounty
   by fractions of a point.
"""
import argparse
import base64
import json
import math
import re
import struct
import sys
import urllib.error
import urllib.request
import zlib
from pathlib import Path

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix

SITE = "https://ao-gear.pages.dev"
CACHE = Path(__file__).with_name("ao_gear_equipment.bin")

# ------------------------------------------------------------------ THE BOUNTY
PLAYER_LEVEL = 175
GOAL = "Power"                                                  # what to maximise
RULES = dict(Defense=1000, Dexterity=200, Size=200, EP=1100)    # EP must be ABOVE this
# Always on: no shields, no class gear (Arcanium, Strength, Spirit), no drawback, insanity 0

STATS = ["Power", "Defense", "Dexterity", "Size", "Range", "Haste",
         "Resistance", "Regeneration", "Pierce", "Warding", "Insanity", "Drawback"]


# =================================================================== site data
def download(refresh):
    if CACHE.exists() and not refresh:
        return CACHE.read_bytes()

    def get(path):
        req = urllib.request.Request(f"{SITE}/{path.lstrip('/')}",
                                     headers={"User-Agent": "ao-bounty-solver/2.0"})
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
            equipType=table["equipType"][bits(2, 4)], jewelSlots=bits(6, 3),
            minLevel=table["minLevel"][bits(9, 4)], maxLevel=table["maxLevel"][bits(13, 5)],
            validModifiers=table["validModifiers"][bits(18, 3)], stats=stat_sets[bits(21, 9)],
            template=bool(bits(30, 2)), **extra.get(i, {})))
    return items, json.loads(part["metadata"])


# =================================================================== stat math
class Engine:
    """The site's formulas, written out. Variable names follow the in-game terms."""

    def __init__(self, blob):
        self.items, m = load_site(blob)
        self.version = m["meta"]["gameVersion"]
        self.const, self.rule = m["constants"], m["calculationRules"]
        self.scale, self.gscale = m["scaling"]["itemStatScales"], self.const["globalScaling"]
        self.enchants = m["enchantments"]
        self.mods = {x["name"]: x for x in m["modifiers"]}
        self.factions = {x["name"]: x for x in m["factionModifiers"]}
        self.missing_order = self.mods["Atlantean"]["special"]["bonusStatOrder"]
        self.gem_base = m["gems"]
        gems = m["gems"]["rare"] + m["gems"]["mystic"]
        self.jewels = []                                        # (gem, fused gem or None, stats)
        for i, a in enumerate(gems):
            for b in [None] + gems[i:]:
                stats = self.jewel(a, b)
                if stats:
                    self.jewels.append((a, b, stats))
        e = self.rule["ep"]
        step = PLAYER_LEVEL // e["tertiaryLevelStep"]
        self.ep_weight = {s: 1.0 for s in STATS}
        self.ep_weight.update(Power=1 / e["powerDivisor"], Defense=1 / e["defenseDivisor"],
                              Warding=e["wardingWeight"] * step, Insanity=-e["insanityWeight"] * step,
                              Drawback=-e["drawbackWeight"] * step)

    @staticmethod
    def slot(item):
        return {"Chestpiece": "chest", "Leggings": "legs", "Legging": "legs", "Boots": "legs",
                "Shield": "shield"}.get(item["equipType"], "accessory")

    @staticmethod
    def top_level(item):
        return min(item["maxLevel"] or PLAYER_LEVEL, PLAYER_LEVEL // 10 * 10)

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
        return {s: c["standardFactor"] * self.gscale[s] * v * level * kind(s)
                for s, v in mod.get("givenStats", {}).items()}

    def essence(self, stat, level):
        c, a = self.const["modifierBase"], self.rule["atlantean"]
        v = c["atlanteanFactor"] * self.gscale[stat] * level
        if stat == "Defense":
            return v * a["defenseFirstFactor"] * a["defenseSecondFactor"]
        return v if stat == "Power" else v * c["atlanteanSecondaryMultiplier"]

    def jewel(self, gem, fused=None):
        """Perfect-tier jewel. Fusing takes the better of 60% of a gem, or (gem + bonus) / 2."""
        c, size = self.const["jewel"], PLAYER_LEVEL / self.const["jewel"]["levelDivisor"]

        def parts(g):
            out = {}
            if g.get("stat"):
                kind = {"Defense": "defense", "Power": "power"}.get(g["stat"], "substat")
                out[g["stat"]] = self.gem_base["rareBaseValues"][kind] * size
            for s, v in g.get("stats", {}).items():
                out[s] = (self.gem_base["mysticBaseValues"][v] if isinstance(v, str) else v) * size
            return out, g.get("special", {}).get("drawback", 0)

        out, (own, drawback) = {}, parts(gem)
        if fused is None:
            out = {s: floor1(v) for s, v in own.items()}
        else:
            other, extra = parts(fused)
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
        for a, b in piece["jewels"]:
            add(self.jewel(a, b))
        ench = self.enchant_stats(enchant, level) if enchant else {}
        gives = None
        if piece["modifier"] == "Atlantean" and not (enchant and enchant["name"] == "Virtuous"):
            gives = next((s for s in self.missing_order if total.get(s, 0) + ench.get(s, 0) == 0), "Power")
        add(ench)
        if gives:
            add({gives: self.essence(gives, level), "Insanity": 1})
        elif piece["modifier"] not in (None, "Imbued", "Atlantean"):
            add(self.modifier_stats(self.mods[piece["modifier"]], base, level))
        if piece["faction"]:
            add(self.modifier_stats(self.factions[piece["faction"]], base, level))
        return {s: floor1(v) for s, v in total.items()}

    def build_total(self, pieces, spirit_scale=1.0):
        out = {}
        for p in pieces:
            for s, v in self.slot_total(p, spirit_scale).items():
                out[s] = out.get(s, 0) + v
        out = {s: round(math.floor(round(v * 10, 8)) / 10, 1) for s, v in out.items()}
        for s, cap in (("Warding", "warding"), ("Insanity", "insanity")):
            if s in out:
                out[s] = min(out[s], self.const["caps"][cap])
        out["EP"] = math.floor(sum(v * self.ep_weight[s] for s, v in out.items()) * 100 + 0.5) / 100
        return out

    def link(self, pieces):
        """Packs a build into the site's own share-link format (version 7)."""
        bits = []
        put = lambda v, n: bits.extend(int(v) >> k & 1 for k in range(n - 1, -1, -1))
        order = [p for kind in ("accessory", "chest", "legs") for p in pieces if self.slot(p["item"]) == kind]
        put(7, 8); put(PLAYER_LEVEL, 8); put(0, 7); put(len(order), 3)
        for p in order:
            mod = self.mods[p["modifier"]]["shareId"] if p["modifier"] else 0
            fac = self.factions[p["faction"]]["shareId"] if p["faction"] else 0
            ench = p["enchant"]["shareId"] if p["enchant"] else 0
            put(1, 1); put(p["item"]["shareId"], 16)
            put(1 * (p["level"] != PLAYER_LEVEL) | 2 * bool(ench) | 4 * bool(mod)
                | 8 * bool(p["jewels"]) | 16 * bool(fac), 5)
            if p["level"] != PLAYER_LEVEL: put(p["level"], 8)
            for share_id in (ench, mod, fac):
                if share_id: put(share_id, 16)
            if p["jewels"]:
                put(len(p["jewels"]), 3)
                for a, b in p["jewels"]:
                    put(1 | 16 * bool(b), 8); put(a["shareId"], 16)
                    if b: put(b["shareId"], 16)
        bits += [0] * (-len(bits) % 8)
        raw = bytes(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8))
        z = zlib.compressobj(6, zlib.DEFLATED, -11, 4)
        packed = b"\xc7" + z.compress(raw) + z.flush()
        code = base64.urlsafe_b64encode(min(raw, packed, key=len)).decode().rstrip("=")
        return f"{SITE}/?build={code}"


def floor1(x):
    return math.floor(x * 10) / 10


# =================================================================== step 1: pooled search
def item_choices(eng, atlantean=False, class_gear=False, drawback=False, shields=False):
    """Every item, with every modifier it may carry, as one column each."""
    out = []
    for item in eng.items:
        kind = eng.slot(item)
        if kind == "shield" and not shields:
            continue
        if item["statType"] != "Normal" and not (class_gear and not item["template"]):
            continue
        level = eng.top_level(item)
        base = eng.item_stats(item, level)
        if base.get("Insanity", 0) > 0 or (base.get("Drawback", 0) > 0 and not drawback):
            continue

        def add(level, stats, mod=None, faction=None, gives=None, fallback=False):
            total = dict(base) if level == eng.top_level(item) else eng.item_stats(item, level)
            for s, v in stats.items():
                total[s] = total.get(s, 0) + v
            out.append(dict(item=item, kind=kind, level=level, modifier=mod, faction=faction, base=base,
                            gives=gives, fallback=fallback, stats=total,
                            sockets=item["jewelSlots"] + (mod == "Gilded")))
        valid = item["validModifiers"]
        add(level, {})
        for name in valid:
            if name in eng.mods and name != "Atlantean":
                add(level, eng.modifier_stats(eng.mods[name], base, level), mod=name)
            elif name in eng.factions:
                add(level, eng.modifier_stats(eng.factions[name], base, level), faction=name)
        if any(v < 0 for v in base.values()):       # a negative stat might be better at a lower level
            for lower in range(-(-int(item["minLevel"]) // 10) * 10, level, 10):
                add(lower, {})
        if atlantean and "Atlantean" in valid:      # one column per stat the essence could give
            for faction in [None] + [f for f in valid if f in eng.factions]:
                extra = eng.modifier_stats(eng.factions[faction], base, level) if faction else {}
                for s in eng.missing_order + ["fallback"]:
                    stat = "Power" if s == "fallback" else s
                    if s != "fallback" and base.get(s):
                        continue
                    gain = dict(extra); gain[stat] = gain.get(stat, 0) + eng.essence(stat, level)
                    add(level, {**gain, "Insanity": 1}, "Atlantean", faction, stat, s == "fallback")
    return out


def pooled(eng, rules, choices, drawback=False, warded=False, whole=True):
    """Returns the ceiling on GOAL, and for each column the GOAL lost by forcing it in."""
    levels = sorted({c["level"] for c in choices if c["kind"] != "shield"})
    enchants = [(e, lv, eng.enchant_stats(e, lv)) for lv in levels for e in eng.enchants]
    jewels = [j for j in eng.jewels if drawback or not j[2].get("Drawback")]
    stats = [c["stats"] for c in choices] + [e[2] for e in enchants] + [j[2] for j in jewels]
    n_items, n_ench, n = len(choices), len(enchants), len(stats)
    owners = sorted({c["item"].get("magicId") or c["item"].get("fightingStyleId") for c in choices
                     if c["item"]["statType"] in ("Arcanium", "Strength")}, key=str)
    width = n + len(owners)
    table = np.zeros((width, len(STATS)))
    for j, row in enumerate(stats):
        for s, v in row.items():
            table[j, STATS.index(s)] = v
    ep_row = table @ np.array([eng.ep_weight[s] for s in STATS])

    rows, low, high = [], [], []

    def rule(cells, lo, hi):
        rows.append(cells); low.append(lo); high.append(hi)
    where = lambda test: {j: 1.0 for j, c in enumerate(choices) if test(c)}
    rule(where(lambda c: c["kind"] == "accessory"), 3, 3)
    rule(where(lambda c: c["kind"] == "chest"), 1, 1)
    rule(where(lambda c: c["kind"] == "legs"), 1, 1)
    rule(where(lambda c: c["kind"] == "shield"), 0, 1)
    for sub in ("Amulet", "Helmet"):
        rule(where(lambda c: c["kind"] == "accessory" and c["item"].get("subType") == sub), 0, 1)
    same = {}
    for j, c in enumerate(choices):
        same.setdefault(c["item"].get("baseName") or c["item"]["name"], {})[j] = 1.0
    for cells in same.values():
        rule(cells, 0, 1)
    for lv in levels:                                           # one enchant per piece
        cells = {j: -1.0 for j, c in enumerate(choices) if c["level"] == lv and c["kind"] != "shield"}
        cells.update({n_items + k: 1.0 for k, e in enumerate(enchants) if e[1] == lv})
        rule(cells, -np.inf, 0)
    cells = {j: -float(c["sockets"]) for j, c in enumerate(choices) if c["sockets"]}
    cells.update({j: 1.0 for j in range(n_items + n_ench, n)})
    rule(cells, -np.inf, 0)                                     # jewels fit in sockets
    for name, minimum in rules.items():
        col = ep_row if name == "EP" else table[:, STATS.index(name)]
        rule({j: col[j] for j in np.flatnonzero(col)}, minimum, np.inf)
    if warded:
        diff = table[:, STATS.index("Insanity")] - table[:, STATS.index("Warding")]
        rule({j: diff[j] for j in np.flatnonzero(diff)}, -np.inf, 0)
    if owners:                                                  # at most two magics / styles
        for j, c in enumerate(choices):
            if c["item"]["statType"] in ("Arcanium", "Strength"):
                own = c["item"].get("magicId") or c["item"].get("fightingStyleId")
                rule({j: 1.0, n + owners.index(own): -1.0}, -np.inf, 0)
        rule({n + k: 1.0 for k in range(len(owners))}, 0, 2)

    i, j, v = zip(*((r, c, x) for r, cells in enumerate(rows) for c, x in cells.items()))
    A = csr_matrix((v, (i, j)), shape=(len(rows), width))
    low, high = np.array(low, float), np.array(high, float)
    upper = np.array([1.0] * n_items + [5.0] * n_ench + [25.0] * len(jewels) + [1.0] * len(owners))
    cost = -table[:, STATS.index(GOAL)]
    if whole:
        ans = milp(cost, constraints=LinearConstraint(A, low, high), integrality=np.ones(width),
                   bounds=Bounds(0, upper), options=dict(time_limit=300, mip_rel_gap=1e-7))
        return None if ans.x is None else -ans.mip_dual_bound
    eq = low == high
    le, ge = ~eq & np.isfinite(high), ~eq & np.isfinite(low)
    ans = linprog(cost, A_ub=csr_matrix(np.vstack([A[le].toarray(), -A[ge].toarray()])),
                  b_ub=np.concatenate([high[le], -low[ge]]), A_eq=A[eq], b_eq=high[eq],
                  bounds=list(zip(np.zeros(width), upper)), method="highs")
    if ans.status != 0:
        return None
    loss = np.maximum(ans.lower.marginals, 0)
    return -ans.fun, loss[:n_items], enchants, loss[n_items:n_items + n_ench], jewels, loss[n_items + n_ench:n]


# =================================================================== steps 2 + 3: exact search
def exact(eng, rules, choices, relaxed, target, warded, seconds, nudge=5):
    """Best build whose GOAL is at least `target`, using the site's per-slot rounding."""
    ceiling, item_loss, enchants, ench_loss, jewels, jewel_loss = relaxed
    room = ceiling - target + 1e-6
    choices = [c for c, x in zip(choices, item_loss) if x <= room]
    enchants = [e for e, x in zip(enchants, ench_loss) if x <= room]
    jewels = [j for j, x in zip(jewels, jewel_loss) if x <= room]
    counted = [s for s in STATS if s not in ("Warding", "Insanity", "Drawback")]
    UNIT, TENTH = 10 ** 6, 10 ** 5                              # work in millionths of a point
    m, slots, tenths, ward, insane = cp_model.CpModel(), [], {s: [] for s in counted}, [], []

    for kind in ("accessory", "accessory", "accessory", "chest", "legs"):
        parts = {s: [] for s in counted}

        def add(stats, var):
            for s, v in stats.items():
                if s == "Warding": ward.append(int(v) * var)
                elif s == "Insanity": insane.append(int(v) * var)
                else: parts[s].append(round(v * UNIT) * var)
        pool = [(c, m.new_bool_var("")) for c in choices if c["kind"] == kind]
        ench = [(e, m.new_bool_var("")) for e in enchants]
        gems = [(j, m.new_int_var(0, 5, ""), m.new_bool_var("")) for j in jewels]
        m.add_exactly_one(v for _, v in pool)
        for lv in {e[1] for e in enchants} | {c["level"] for c, _ in pool}:
            m.add(sum(v for e, v in ench if e[1] == lv) <= sum(v for c, v in pool if c["level"] == lv))
        m.add(sum(k for _, k, _ in gems) <= sum(c["sockets"] * v for c, v in pool))
        for c, v in pool: add(c["stats"], v)
        for e, v in ench: add(e[2], v)
        for j, k, on in gems:
            add(j[2], k); m.add(k <= 5 * on); m.add(k >= on)

        # Atlantean gives the first stat missing from item + jewels + enchant
        brings = {s: [v for e, v in ench if e[2].get(s)] + [on for j, _, on in gems if j[2].get(s)]
                  for s in eng.missing_order}
        for c, v in pool:
            if c["modifier"] != "Atlantean":
                continue
            for e, w in ench:
                if e[0]["name"] == "Virtuous": m.add(v + w <= 1)
            for s in eng.missing_order:
                if s == c["gives"] and not c["fallback"]:
                    for w in brings[s]: m.add(v + w <= 1)
                    break
                if not c["base"].get(s):
                    m.add(v <= sum(brings[s]))
        for s in counted:
            f = m.new_int_var(-20000, 20000, "")
            m.add(TENTH * f <= sum(parts[s]) + nudge)
            tenths[s].append(f)
        slots.append((pool, ench, gems))

    acc = [s[0] for s in slots[:3]]
    for a, b in zip(acc, acc[1:]):                              # order does not matter
        m.add(sum(i * v for i, (_, v) in enumerate(a)) < sum(i * v for i, (_, v) in enumerate(b)))
    for test in [lambda c, k=k: c["item"].get("subType") == k for k in ("Amulet", "Helmet")] + \
                [lambda c, k=k: c["item"]["name"] == k for k in {c["item"]["name"] for c, _ in acc[0]}]:
        m.add(sum(v for a in acc for c, v in a if test(c)) <= 1)

    total = {s: sum(tenths[s]) for s in counted}
    w = m.new_int_var(0, eng.const["caps"]["warding"], "")
    m.add(w <= sum(ward) if ward else w == 0)
    m.add(sum(insane) <= sum(ward) if warded and insane else sum(insane) == 0)
    ep60 = sum(round(60 * eng.ep_weight[s]) * total[s] for s in counted) \
        + round(600 * eng.ep_weight["Warding"]) * w + round(600 * eng.ep_weight["Insanity"]) * sum(insane)
    for s, minimum in rules.items():
        if s == "EP": m.add(ep60 >= round(600 * minimum) + 6)   # strictly above, by 0.01
        else: m.add(total[s] >= math.ceil(minimum * 10))
    m.add(total[GOAL] >= round(target * 10))
    m.maximize(10 ** 6 * total[GOAL] + ep60)                    # ties broken by EP

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 8
    status = solver.solve(m)
    if status == cp_model.INFEASIBLE:
        return None, True
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, False
    build = []
    for pool, ench, gems in slots:
        c = next(c for c, v in pool if solver.value(v))
        build.append(dict(item=c["item"], level=c["level"], modifier=c["modifier"], faction=c["faction"],
                          enchant=next((e[0] for e, v in ench if solver.value(v)), None),
                          jewels=[j[:2] for j, k, _ in gems for _ in range(solver.value(k))]))
    return build, status == cp_model.OPTIMAL


def passes(eng, build, rules, warded):
    t = eng.build_total(build)
    raw = [eng.slot_total(p) for p in build]
    bad, good = (sum(r.get(s, 0) for r in raw) for s in ("Insanity", "Warding"))
    return all(t["EP"] > v if s == "EP" else t.get(s, 0) >= v for s, v in rules.items()) \
        and (bad <= good if warded else bad == 0) and not t.get("Drawback")


def best_build(eng, rules, warded=False, seconds=240):
    choices = item_choices(eng, atlantean=warded)
    relaxed = pooled(eng, rules, choices, warded=warded, whole=False)
    if relaxed is None:
        return None, None, True
    ceiling = relaxed[0] if warded else pooled(eng, rules, choices)
    if ceiling is None:
        return None, None, True
    # Aim just under the ceiling and lower the bar until something fits. Everything the shortlist
    # drops is worse than the bar, so the first hit is the true best.
    target, step = floor1(ceiling + 1e-9), 0.1
    while target > ceiling - 40:
        build, proven = exact(eng, rules, choices, relaxed, round(target, 1), warded, seconds)
        if build and not passes(eng, build, rules, warded):     # float rounding fooled it: be stricter
            build, _ = exact(eng, rules, choices, relaxed, round(target, 1), warded, seconds, nudge=-5)
            proven = False
        if build:
            return build, ceiling, proven
        if not proven:
            print(f"  (ran out of time at {target:.1f}, trying lower)")
        target -= step
        step = min(step * 2, 1.6)
    return None, ceiling, True


# =================================================================== output
def show(eng, build):
    for p in build:
        gems = ", ".join(a["name"] if b is None else f"Empowered {a['name']}" if a is b
                         else f"{a['name']}-{b['name']}" for a, b in p["jewels"])
        mods = " + ".join(x for x in (p["modifier"], p["faction"]) if x) or "no modifier"
        print(f"  {p['item']['name']} (L{p['level']}) | {p['enchant']['name'] if p['enchant'] else 'no enchant'}"
              f" | {mods} | {gems or 'no jewels'}")
    t = eng.build_total(build)
    print("  " + ", ".join(f"{s} {t[s]:g}" for s in STATS + ["EP"] if t.get(s)))
    print("  " + eng.link(build))


def main():
    ap = argparse.ArgumentParser(description="Arcane Odyssey build solver for ao-gear.pages.dev")
    ap.add_argument("--data", help="use this equipment .bin instead of downloading it")
    ap.add_argument("--refresh", action="store_true", help="download the site's data again")
    ap.add_argument("--warded", action="store_true", help="allow Atlantean if warding cancels the insanity")
    ap.add_argument("--curve", action="store_true", help="power ceiling for a range of EP rules")
    ap.add_argument("--set", nargs="+", default=[], metavar="STAT=N", help="change rules, e.g. EP=1050 (0 removes one)")
    args = ap.parse_args()
    eng = Engine(Path(args.data).read_bytes() if args.data else download(args.refresh))
    rules = dict(RULES)
    for pair in args.set:
        name, _, value = pair.partition("=")
        name = next((s for s in STATS + ["EP"] if s.lower() == name.lower()), None)
        if name is None or name in ("Warding", "Insanity", "Drawback"):
            sys.exit(f"Unknown rule: {pair}")
        rules[name] = float(value)
    rules = {s: v for s, v in rules.items() if v}
    print(f"AO Gear data {eng.version}, {len(eng.items)} items")
    print("Rules: " + ", ".join(f"{s} {'>' if s == 'EP' else '>='} {v:g}" for s, v in rules.items()))

    if args.curve:
        choices = item_choices(eng)
        for ep in range(1060, 1160, 5):
            top = pooled(eng, {**rules, "EP": ep}, choices)
            print(f"  EP {ep}: " + ("impossible" if top is None else f"{GOAL} up to {top:.2f}"), flush=True)
        return
    if args.warded:
        print("Searching. This mode can take several minutes...", flush=True)
    build, ceiling, proven = best_build(eng, rules, args.warded)
    if build is None:
        return print("\nNo build can meet these rules.")
    print(f"\nBEST BUILD ({'proven, nothing beats it' if proven else 'best found, not proven'}; "
          f"ceiling before rounding {ceiling:.2f})")
    show(eng, build)
    if args.warded:
        return
    print("\nDROP ONE RULE (ceiling before the site's per-slot rounding)")
    print(f"  all rules: {GOAL} {ceiling:.2f}")
    tests = [(f"no {s} rule", {k: v for k, v in rules.items() if k != s}, {}) for s in rules]
    tests += [("shields allowed", rules, dict(shields=True)),
              ("class / Arcanium gear allowed", rules, dict(class_gear=True)),
              ("drawback allowed", rules, dict(drawback=True))]
    for label, r, allow in tests:
        top = pooled(eng, r, item_choices(eng, **allow), drawback=allow.get("drawback", False))
        print(f"  {label}: {GOAL} {top:.2f}", flush=True)


if __name__ == "__main__":
    main()
