import BuildProof.Rules
import Lean.Data.Json
/-!
# Reading the site's data file

The file is read as it is served by the site. `Engine::load` in `engine.hpp` does the same in C++. Nothing is proved here:
the theorem is about whatever this makes of the file.
-/

namespace BuildProof
open Lean (Json JsonNumber)

/-- A decimal number as it is written. -/
def decimal (n : JsonNumber) : Rat := (n.mantissa : Rat) / (10 ^ n.exponent : Nat)

/-- The number that 64 bits stand for as a double. -/
def doubleOfBits (n : Nat) : Rat :=
  let e : Nat := n / 2 ^ 52 % 2 ^ 11
  let m : Nat := n % 2 ^ 52
  let x : Rat := if e = 0 then (m : Rat) * 2 ^ (-1074 : Int) else ((m + 2 ^ 52 : Nat) : Rat) * 2 ^ ((e : Int) - 1075)
  if n / 2 ^ 63 = 1 then -x else x

abbrev Bytes := ByteArray
abbrev Reader := StateT Nat (ReaderT Bytes (Except String))

def byte : Reader Nat := fun pos bytes => if h : pos < bytes.size then .ok (bytes[pos].toNat, pos + 1) else .error "the file is cut short"
def number (size : Nat) : Reader Nat := do
  let mut out := 0
  for k in [0:size] do out := out + (← byte) * 256 ^ k
  return out
def double : Reader Rat := doubleOfBits <$> number 8
def many (n : Nat) (one : Reader α) : Reader (Array α) := do
  let mut out := #[]
  for _ in [0:n] do out := out.push (← one)
  return out
def Reader.on (r : Reader α) (bytes : Bytes) : Except String α := (·.1) <$> r 0 bytes

def textTable : Reader (Array String) := do
  let sizes ← many (← number 4) (number 2)
  sizes.mapM fun size => do
    let pos ← get
    let bytes ← read
    set (pos + size)
    if pos + size > bytes.size then throw "the file is cut short"
    match String.fromUTF8? (bytes.extract pos (pos + size)) with
      | some s => return s
      | none => throw "a text is damaged"

def statNames : Array String := #["Power", "Defense", "Dexterity", "Size", "Range", "Haste", "Resistance", "Regeneration", "Pierce",
  "Warding", "Insanity", "Drawback"]
def statNamed (name : String) : Except String Stat := match statNames.idxOf? name with
  | some k => if h : k < 12 then .ok ⟨k, h⟩ else .error name
  | none => .error s!"unknown stat {name}"

section json
def Json.at (j : Json) (keys : List String) : Except String Json := keys.foldlM (fun j k => j.getObjVal? k) j
def Json.exact (j : Json) (keys : List String) : Except String Rat := do return decimal (← (← Json.at j keys).getNum?)
def Json.double (j : Json) (keys : List String) : Except String Rat := rnd <$> Json.exact j keys
def Json.nat (j : Json) (keys : List String) : Except String Nat := do
  let x ← Json.exact j keys
  if x.den = 1 ∧ 0 ≤ x.num then return x.num.toNat else throw s!"not a whole number: {keys}"
def Json.text (j : Json) (keys : List String) : Except String String := do (← Json.at j keys).getStr?
def Json.list (j : Json) (keys : List String) : Except String (Array Json) := do (← Json.at j keys).getArr?
def Json.maybe (j : Json) (key : String) : Option Json := match j.getObjVal? key with
  | .ok .null => none
  | .ok x => some x
  | .error _ => none
def Json.pairs (j : Json) : Except String (List (String × Json)) := do return (← j.getObj?).toList
def Json.stats (j : Json) (key : String) : Except String StatList := match Json.maybe j key with
  | some l => do (← Json.pairs l).mapM fun (name, x) => do return (← statNamed name, rnd (decimal (← x.getNum?)))
  | none => return []
def Json.three (j : Json) (keys : List (List String)) : Except String Three := match keys with
  | [p, d, o] => do return ⟨← Json.double j p, ← Json.double j d, ← Json.double j o⟩
  | _ => throw "three numbers"
end json

def readModifier (j : Json) : Except String Modifier := do
  let cap ← match Json.maybe j "capLevel" with
    | some _ => do let c ← Json.nat j ["capLevel"]; pure (if c = 0 then none else some c)
    | none => pure none
  return { name := ← Json.text j ["name"], share := ← Json.nat j ["shareId"], gives := ← Json.stats j "givenStats", cap }

def readGem (gems j : Json) : Except String Gem := do
  let single ← match Json.maybe j "stat" with
    | some s => do
      let s ← statNamed (← s.getStr?)
      let kind := if s = Stat.defense then "defense" else if s = Stat.power then "power" else "substat"
      pure [(s, ← Json.double gems ["rareBaseValues", kind])]
    | none => pure []
  let several ← match Json.maybe j "stats" with
    | some l => do (← Json.pairs l).mapM fun (name, x) => do
      let v ← match x with
        | .str kind => Json.double gems ["mysticBaseValues", kind]
        | x => do pure (rnd (decimal (← x.getNum?)))
      return (← statNamed name, v)
    | none => pure []
  let drawback ← match Json.maybe j "special" with
    | some s => if (Json.maybe s "drawback").isSome then Json.double s ["drawback"] else pure 0
    | none => pure 0
  return { name := ← Json.text j ["name"], share := ← Json.nat j ["shareId"], stats := single ++ several, drawback }

def readEnchant (j : Json) : Except String Enchant := do
  let warding ← match Json.maybe j "special" with
    | some s => if (Json.maybe s "warding").isSome then Json.double s ["warding"] else pure 0
    | none => pure 0
  let name ← Json.text j ["name"]
  return { name, share := ← Json.nat j ["shareId"], stats := ← Json.stats j "stats", warding, removesAtlantean := name == "Virtuous" }

def indexOf (what : String) (l : Array α) (p : α → Bool) : Except String Nat := match l.findIdx? p with
  | some k => .ok k
  | none => .error s!"not in the data: {what}"

/-- The whole file, for a player of this level. -/
def readSite (file : Bytes) (level : Nat) : Except String (Site × Json) := do
  let head (k : Nat) : Except String Nat := (do set k; number 4 : Reader Nat).on file
  let count ← head 0
  let parts := ((← head 4) - 4) / 8
  if parts ≠ 12 ∧ parts ≠ 13 then throw "the format of the file has changed"
  let names := ["words", "shareIds", "statTypes", "names", "descriptions", "imageRefs", "imageHashes"]
    ++ (if parts = 13 then ["imageLiterals"] else []) ++ ["strings", "stats", "extras", "tables", "metadata"]
  let part (name : String) : Except String Bytes := do
    let k := names.idxOf name
    let from_ ← head (4 + 8 * k)
    let size ← head (8 + 8 * k)
    if from_ + size > file.size then throw "the file is cut short"
    return file.extract from_ (from_ + size)
  let strings ← textTable.on (← part "strings")
  let text : Reader String := do match strings[← number 2]? with
    | some s => return s
    | none => throw "a text is missing"
  let statMap : Reader StatList := do return (← many (← number 1) do return (← liftM (statNamed (← text)), ← double)).toList
  let levelOf : Reader Nat := do
    let v ← number 1
    if v ≠ 255 then return v
    let x ← double
    if x.den = 1 ∧ 0 ≤ x.num then return x.num.toNat else throw "a level is not a whole number"
  let (equip, minLevels, maxLevels, valid, statTypes) ← (do
    let _rarity ← many (← number 1) text
    let equip ← many (← number 1) text
    let minLevels ← many (← number 1) levelOf
    let maxLevels ← many (← number 1) levelOf
    let valid ← many (← number 1) do many (← number 4) text
    let statTypes ← many (← number 1) text
    return (equip, minLevels, maxLevels, valid, statTypes) : Reader _).on (← part "tables")
  let statSets ← (do many (← number 2) statMap : Reader _).on (← part "stats")
  let some meta_ := String.fromUTF8? (← part "metadata") | throw "the metadata is damaged"
  let m ← Json.parse meta_
  let c ← Json.at m ["constants"]
  let r ← Json.at m ["calculationRules"]
  let b ← Json.at c ["buildClassification"]
  let perStat (j : Json) : Except String Stats := do
    let l ← (← Json.pairs j).mapM fun (name, x) => do return (← statNamed name, rnd (decimal (← x.getNum?)))
    return StatList.get l
  let enchants ← (← Json.list m ["enchantments"]).mapM readEnchant
  let modifierList ← Json.list m ["modifiers"]
  let modifiers ← modifierList.mapM readModifier
  let factions ← (← Json.list m ["factionModifiers"]).mapM readModifier
  let gems ← Json.at m ["gems"]
  let gemList ← ((← Json.list gems ["rare"]) ++ (← Json.list gems ["mystic"])).mapM (readGem gems)
  let ids (l : Array Json) : Except String (Array String) := l.mapM (Json.text · ["id"])
  let magics ← ids (← Json.list m ["magics"])
  let styles ← ids (← Json.list m ["fightingStyles"])
  let truthy (j : Json) (key : String) : Bool := match Json.maybe j key with | none | some (.bool false) => false | some x => x != 0 && x != ""
  let awakenings ← (← Json.pairs (← Json.at m ["awakenings"])).mapM fun (name, x) =>
    pure (Awakening.mk name (truthy x "secondMagic") (truthy x "secondFightingStyle") (truthy x "forgetMagic") (truthy x "forgetMelee"))
  let atlantean ← indexOf "Atlantean" modifiers (·.name == "Atlantean")
  let some atl := modifierList[atlantean]? | throw "Atlantean"
  let order (l : Array Json) : Except String (List Stat) := l.toList.mapM fun s => do statNamed (← s.getStr?)
  let step := level / (← Json.nat r ["ep", "tertiaryLevelStep"])
  let powerDivisor ← Json.exact r ["ep", "powerDivisor"]
  let defenseDivisor ← Json.exact r ["ep", "defenseDivisor"]
  let wardingWeight ← Json.exact r ["ep", "wardingWeight"]
  let insanityWeight ← Json.exact r ["ep", "insanityWeight"]
  let drawbackWeight ← Json.exact r ["ep", "drawbackWeight"]
  let itemNames ← textTable.on (← part "names")
  let words ← (many count (number 4)).on (← part "words")
  let shares ← (many count (number 2)).on (← part "shareIds")
  let types ← (many ((count + 3) / 4) (number 1)).on (← part "statTypes")
  -- the extras: some fields per item, in a fixed order
  let extras ← part "extras"
  let mut items : Array Item := #[]
  let mut bases : Array String := #[]
  let entry {α : Type} (what : String) (l : Array α) (k : Nat) : Except String α := match l[k]? with
    | some x => .ok x
    | none => .error s!"the file is damaged: {what}"
  for i in [0:count] do
    let w := words[i]!
    let bits (from_ size : Nat) : Nat := w / 2 ^ from_ % 2 ^ size
    let eq ← entry "slot" equip (bits 2 4)
    let kind : Kind := if eq == "Chestpiece" then .chest else if eq == "Leggings" || eq == "Legging" || eq == "Boots" then .legs
      else if eq == "Shield" then .shield else .accessory
    let type ← entry "type" statTypes (types[i / 4]! / 4 ^ (i % 4) % 4)
    let some allowed := valid[bits 18 3]? | throw "the file is damaged: modifiers"
    let name ← entry "name" itemNames i
    bases := bases.push name
    items := items.push {
      name, share := shares[i]!, family := 0, kind
      gear := if type == "Arcanium" then .arcanium else if type == "Strength" then .strength else if type == "Spirit" then .spirit else .normal
      sub := .plain
      sockets := if kind = .shield then 0 else bits 6 3   -- a jewel in a shield only changes its color, though the data gives it a socket
      minLevel := ← entry "level" minLevels (bits 9 4), maxLevel := ← entry "level" maxLevels (bits 13 5)
      modifiers := (List.range modifiers.size).filter fun k => modifiers[k]?.any (allowed.contains ·.name)
      factions := (List.range factions.size).filter fun k => factions[k]?.any (allowed.contains ·.name)
      stats := ← entry "stats" statSets (bits 21 9), bonus := none, imbue := none, template := bits 30 2 ≠ 0, magic := none, style := none, flat := [] }
  let extra : Reader (Array (Nat × (Item → Item) × Option String)) := do
    let mut out := #[]
    while (← get) < extras.size do
      let who ← number 2
      let mask ← number 2
      let has (k : Nat) : Bool := mask / 2 ^ k % 2 = 1
      let mut change : Item → Item := id
      let mut base := none
      if has 0 then
        let s ← text
        let old := change
        change := fun it => { old it with sub := if s == "Amulet" then .amulet else if s == "Helmet" then .helmet else .plain }
      if has 1 then
        let s ← text
        if s ≠ "" then base := some s
      if has 2 then
        let k ← liftM (indexOf "a magic" magics (· == (← text)))
        let old := change
        change := fun it => { old it with magic := some k }
      if has 3 then
        let k ← liftM (indexOf "a fighting style" styles (· == (← text)))
        let old := change
        change := fun it => { old it with style := some k }
      if has 4 then let _ ← text
      if has 5 then let _ ← double
      if has 6 then let _ ← double
      if has 7 then
        let flat ← statMap
        let old := change
        change := fun it => { old it with flat }
      if has 8 then
        let slot ← double
        let weights ← statMap
        let old := change
        change := fun it => { old it with imbue := some (weights, slot) }
      if has 9 then
        let s ← liftM (statNamed (← text))
        let weight ← double
        let mult ← double
        let old := change
        change := fun it => { old it with bonus := some (s, weight, mult) }
      out := out.push (who, change, base)
    return out
  for (who, change, base) in ← extra.on extras do
    items := items.modify who change
    if let some b := base then bases := bases.set! who b
  let all := items.mapIdx fun i it => { it with family := bases.idxOf bases[i]! }
  return ({
    version := ← Json.text m ["meta", "gameVersion"], level, items := all, enchants, modifiers, factions, gems := gemList
    tiers := (← Json.list gems ["tiers"]).size
    atlantean, imbued := ← indexOf "Imbued" modifiers (·.name == "Imbued"), gilded := ← indexOf "Gilded" modifiers (·.name == "Gilded")
    missingOrder := ← order (← Json.list atl ["special", "bonusStatOrder"]), imbuedOrder := ← order (← Json.list r ["imbued", "statOrder"])
    scale := ← perStat (← Json.at m ["scaling", "itemStatScales"]), growth := ← perStat (← Json.at c ["globalScaling"])
    unattuned := ← Json.double r ["armor", "unattunedPowerMultiplier"], imbueScale := ← Json.double c ["imbue", "multiplier"]
    imbueKind := ← Json.three c [["imbue", "powerFactor"], ["imbue", "defenseFactor"], ["imbue", "substatFactor"]]
    standard := ← Json.double c ["modifierBase", "standardFactor"]
    givenKind := ⟨1, ← Json.double c ["modifierBase", "defenseMultiplier"], ← Json.double c ["modifierBase", "secondaryMultiplier"]⟩
    essenceScale := ← Json.double c ["modifierBase", "atlanteanFactor"], essenceOther := ← Json.double c ["modifierBase", "atlanteanSecondaryMultiplier"]
    essenceDefense1 := ← Json.double r ["atlantean", "defenseFirstFactor"], essenceDefense2 := ← Json.double r ["atlantean", "defenseSecondFactor"]
    imbuedKind := ⟨1, ← Json.double c ["modifierBase", "imbuedDefenseMultiplier"], ← Json.double c ["modifierBase", "secondaryMultiplier"]⟩
    imbuedCap := ← Json.nat r ["imbued", "countCap"], imbuedSlope := ← Json.double r ["imbued", "countSlope"], imbuedStart := ← Json.double r ["imbued", "countIntercept"]
    maxLevel := ← Json.nat c ["maxLevel"], gemLevel := ← Json.double c ["jewel", "levelDivisor"], gemTier := ← Json.double c ["jewel", "tierDivisor"]
    fuseMain := ← Json.double c ["jewel", "fusionPrimaryMultiplier"], fuseDrawback := ← Json.double c ["jewel", "fusionDrawbackMultiplier"]
    fuseBonus := ← Json.three c [["jewel", "fusionBonus", "Power"], ["jewel", "fusionBonus", "Defense"], ["jewel", "fusionBonus", "Substat"]]
    capWarding := ← Json.nat c ["caps", "warding"], capInsanity := ← Json.nat c ["caps", "insanity"]
    epWeight := fun s => if s = Stat.power then 1 / powerDivisor else if s = Stat.defense then 1 / defenseDivisor
      else if s = Stat.warding then wardingWeight * step else if s = Stat.insanity then -(insanityWeight * step)
      else if s = Stat.drawback then -(drawbackWeight * step) else 1
    magics, styles, awakenings, pointsPerLevel := ← Json.nat c ["statPointsPerLevel"]
    savantLow := ← Json.double b ["savantMinRatio"], savantHigh := ← Json.double b ["savantMaxRatio"], hybrid := ← Json.double b ["hybridRatio"]
    pure := ← Json.double b ["pureRatio"], dominant := ← Json.double b ["dominantRatio"], subRatio := ← Json.double b ["subRatio"]
    spiritRatio := ← Json.double c ["spiritArmor", "ratioMultiplier"], spiritMin := ← Json.double c ["spiritArmor", "minScale"]
    spiritMax := ← Json.double c ["spiritArmor", "maxScale"] }, m)

end BuildProof
