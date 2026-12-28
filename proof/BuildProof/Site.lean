import BuildProof.Float
/-!
# The site's data and formulas

What https://ao-gear.pages.dev shows for a build, written out as definitions. Everything the proof claims is about
these, so this file and `Rules.lean` are the ones to read with care. `engine.hpp` has the same formulas in C++.
Every number that is a double on the site is a double here, and is added up in the same order.
-/

namespace BuildProof

/-- The stats, by number. -/
abbrev Stat := Fin 12
namespace Stat
abbrev power : Stat := 0
abbrev defense : Stat := 1
abbrev dexterity : Stat := 2
abbrev size : Stat := 3
abbrev range : Stat := 4
abbrev haste : Stat := 5
abbrev resistance : Stat := 6
abbrev regeneration : Stat := 7
abbrev pierce : Stat := 8
abbrev warding : Stat := 9
abbrev insanity : Stat := 10
abbrev drawback : Stat := 11
end Stat

/-- An amount of every stat. -/
abbrev Stats := Stat → Rat

/-- The stats something has, as the data lists them. What is not listed is 0. -/
abbrev StatList := List (Stat × Rat)
def StatList.get (l : StatList) (s : Stat) : Rat := (l.lookup s).getD 0

/-- One number for power, one for defense and one for all other stats. -/
structure Three where
  power : Rat
  defense : Rat
  other : Rat
def Three.of (t : Three) (s : Stat) : Rat := if s = Stat.power then t.power else if s = Stat.defense then t.defense else t.other

inductive Kind | accessory | chest | legs | shield deriving DecidableEq, Repr
inductive Gear | normal | arcanium | strength | spirit deriving DecidableEq, Repr
inductive Sub | plain | amulet | helmet deriving DecidableEq, Repr

structure Item where
  name : String
  share : Nat
  /-- The same number for items that count as duplicates of each other. -/
  family : Nat
  kind : Kind
  gear : Gear
  sub : Sub
  sockets : Nat
  minLevel : Nat
  /-- 0: no limit -/
  maxLevel : Nat
  /-- The modifiers and factions it can have. -/
  modifiers : List Nat
  factions : List Nat
  stats : StatList
  /-- An extra amount of one stat: the stat, its weight and its multiplier. -/
  bonus : Option (Stat × Rat × Rat)
  /-- What Arcanium and fighting style gear adds: weights, and the factor of the slot. -/
  imbue : Option (StatList × Rat)
  /-- Arcanium or fighting style gear without a chosen magic or style. -/
  template : Bool
  /-- The magic or the fighting style it is for. -/
  magic : Option Nat
  style : Option Nat
  flat : StatList

structure Enchant where
  name : String
  share : Nat
  stats : StatList
  warding : Rat
  removesAtlantean : Bool

/-- `cap`: the item level at which it stops growing, if there is one. -/
structure Modifier where
  name : String
  share : Nat
  gives : StatList
  cap : Option Nat

structure Gem where
  name : String
  share : Nat
  stats : StatList
  drawback : Rat

/-- A class that changes how many magics and fighting styles a player can have. -/
structure Awakening where
  name : String
  secondMagic : Bool
  secondStyle : Bool
  noMagic : Bool
  noStyle : Bool

/-- Everything the formulas need. The numbers are doubles, except those of `epWeight`. -/
structure Site where
  version : String
  level : Nat
  items : Array Item
  enchants : Array Enchant
  modifiers : Array Modifier
  factions : Array Modifier
  gems : Array Gem
  tiers : Nat
  atlantean : Nat
  imbued : Nat
  gilded : Nat
  /-- The order in which Atlantean looks for a missing stat. -/
  missingOrder : List Stat
  imbuedOrder : List Stat
  scale : Stats
  growth : Stats
  unattuned : Rat
  imbueScale : Rat
  imbueKind : Three
  standard : Rat
  givenKind : Three
  essenceScale : Rat
  essenceOther : Rat
  essenceDefense1 : Rat
  essenceDefense2 : Rat
  imbuedKind : Three
  imbuedCap : Nat
  imbuedSlope : Rat
  imbuedStart : Rat
  maxLevel : Nat
  gemLevel : Rat
  gemTier : Rat
  fuseMain : Rat
  fuseDrawback : Rat
  fuseBonus : Three
  capWarding : Nat
  capInsanity : Nat
  /-- What a point of each stat is worth in EP. These are exact, not doubles. -/
  epWeight : Stats
  magics : Array String
  styles : Array String
  awakenings : List Awakening
  pointsPerLevel : Nat
  /-- The shares of the stat points that make a class. -/
  savantLow : Rat
  savantHigh : Rat
  hybrid : Rat
  pure : Rat
  dominant : Rat
  subRatio : Rat
  /-- How much of its stats Spirit gear gives: the share of points in Spirit times `spiritRatio`, between the other two. -/
  spiritRatio : Rat
  spiritMin : Rat
  spiritMax : Rat

/-! ## A single item -/

/-- `x` rounded down to 0.1: how many tenths that is, and the double the site stores. -/
def tenthsOf (x : Rat) : Int := (x *ᶠ 10).floor
def shown (tenths : Int) : Rat := (tenths : Rat) /ᶠ 10

/-- What the item has by itself. `spirit`: how much of its stats Spirit gear gives. -/
def itemStat (d : Site) (it : Item) (level : Nat) (spirit : Rat) (s : Stat) : Rat :=
  let x := d.scale s *ᶠ it.stats.get s *ᶠ level
  let x := match it.bonus with
    | some (t, weight, mult) => if t = s then d.scale s *ᶠ weight *ᶠ mult *ᶠ level +ᶠ x else x
    | none => x
  let x := match it.imbue with
    | some (weights, slot) => x +ᶠ weights.get s *ᶠ level *ᶠ d.scale s *ᶠ d.imbueScale *ᶠ d.imbueKind.of s *ᶠ slot
    | none => x
  let x := if s = Stat.power ∧ it.template then x *ᶠ d.unattuned else x
  let x := x +ᶠ it.flat.get s
  if it.gear = .spirit then x *ᶠ spirit else x

def enchantStat (e : Enchant) (level : Nat) (s : Stat) : Rat :=
  if s = Stat.warding ∧ e.warding ≠ 0 then e.warding else e.stats.get s *ᶠ level

/-- The level that counts for something that stops growing at `cap`. -/
def capped (cap : Option Nat) (level : Nat) : Nat := match cap with
  | some c => min level c
  | none => level

/-- What an ordinary modifier or a faction adds. -/
def modifierStat (d : Site) (m : Modifier) (level : Nat) (s : Stat) : Rat :=
  d.standard *ᶠ d.growth s *ᶠ m.gives.get s *ᶠ capped m.cap level *ᶠ d.givenKind.of s

/-- What Imbued adds: more of what the item already has. -/
def imbuedStat (d : Site) (base : Stats) (level : Nat) (s : Stat) : Rat :=
  let n := d.imbuedOrder.countP (fun t => 0 < base t)
  if s ∈ d.imbuedOrder ∧ 0 < base s then
    d.growth s *ᶠ (d.standard *ᶠ level /ᶠ n *ᶠ ((min n d.imbuedCap : Nat) *ᶠ d.imbuedSlope +ᶠ d.imbuedStart)) *ᶠ d.imbuedKind.of s
  else 0

/-- How much Atlantean gives of a stat. -/
def essence (d : Site) (level : Nat) (s : Stat) : Rat :=
  let v := d.essenceScale *ᶠ d.growth s *ᶠ capped (d.modifiers[d.atlantean]?.bind (·.cap)) level
  if s = Stat.power then v else if s = Stat.defense then v *ᶠ d.essenceDefense1 *ᶠ d.essenceDefense2 else v *ᶠ d.essenceOther

/-! ## Jewels -/

/-- A gem and its tier, by number. A jewel is one of those, or two fused together. -/
structure Half where
  gem : Nat
  tier : Nat
  deriving DecidableEq, Repr
structure Jewel where
  main : Half
  fused : Option Half
  deriving DecidableEq, Repr

def gemStat (d : Site) (h : Half) (s : Stat) : Rat := match d.gems[h.gem]? with
  | some g => g.stats.get s *ᶠ ((if 1 < d.level then d.level else d.maxLevel : Nat) /ᶠ d.gemLevel) *ᶠ ((h.tier + 1 : Nat) /ᶠ d.gemTier)
  | none => 0
def gemDrawback (d : Site) (h : Half) : Rat := match d.gems[h.gem]? with
  | some g => g.drawback
  | none => 0

/-- What one half of a fused jewel brings: 60% of the gem, or the mean of the gem and a fixed bonus if that is more. -/
def halfStat (d : Site) (h : Half) (s : Stat) : Rat :=
  let v := gemStat d h s
  if v = 0 then 0 else
  let main := v *ᶠ d.fuseMain
  if main *ᶠ 2 < v +ᶠ d.fuseBonus.of s then (v +ᶠ d.fuseBonus.of s) *ᶠ (1/2) else main

/-- A stat of a jewel in tenths. Its drawback is rounded to the nearest tenth and everything else down. -/
def inTenths (drawback v : Rat) (s : Stat) : Int :=
  if s = Stat.drawback ∧ drawback ≠ 0 then (drawback *ᶠ 10 + 1/2).floor else tenthsOf v

/-- What a jewel adds, in tenths. -/
def jewelTenths (d : Site) (j : Jewel) (s : Stat) : Int := match j.fused with
  | some h => inTenths ((gemDrawback d j.main +ᶠ gemDrawback d h) *ᶠ d.fuseDrawback) (halfStat d j.main s +ᶠ halfStat d h s) s
  | none => inTenths (gemDrawback d j.main) (gemStat d j.main s) s

/-! ## A slot -/

/-- An item as it is worn. Everything is the number of an entry in the data. -/
structure Worn where
  item : Nat
  level : Nat
  enchant : Option Nat
  modifier : Option Nat
  faction : Option Nat
  jewels : List Jewel
  deriving Repr

/-- The numbers added up one after the other, as doubles. -/
def fsum (l : List Rat) : Rat := l.foldl (· +ᶠ ·) 0

/-- What the item and the jewels bring, before the enchant. -/
def beforeEnchant (d : Site) (it : Item) (w : Worn) (spirit : Rat) (s : Stat) : List Rat :=
  let base := itemStat d it w.level spirit
  [base s, if w.modifier = some d.imbued then imbuedStat d base w.level s else 0]
    ++ w.jewels.map (fun j => shown (jewelTenths d j s))

def enchantOf (d : Site) (w : Worn) : Option Enchant := w.enchant.bind (d.enchants[·]?)
def enchantGives (e : Option Enchant) (level : Nat) (s : Stat) : Rat := match e with
  | some e => enchantStat e level s
  | none => 0
def enchantPart (d : Site) (w : Worn) (s : Stat) : Rat := enchantGives (enchantOf d w) w.level s

/-- The stat Atlantean gives: the first one that the piece still lacks, or power. Nothing if the piece is not Atlantean. -/
def atlanteanGives (d : Site) (it : Item) (w : Worn) (spirit : Rat) : Option Stat :=
  if w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean) then
    some ((d.missingOrder.find? fun s => fsum (beforeEnchant d it w spirit s) +ᶠ enchantPart d w s = 0).getD Stat.power)
  else none

def givenStat (d : Site) (m : Option Modifier) (level : Nat) (s : Stat) : Rat := match m with
  | some m => modifierStat d m level s
  | none => 0

/-- What comes after the jewels: the enchant, the gift of Atlantean and the insanity it costs, another modifier, the faction. -/
def afterJewels (d : Site) (w : Worn) (gives : Option Stat) (s : Stat) : List Rat :=
  [enchantPart d w s,
   if gives = some s then essence d w.level s else 0,
   if gives.isSome ∧ s = Stat.insanity then 1 else 0,
   if w.modifier = some d.imbued ∨ w.modifier = some d.atlantean then 0 else givenStat d (w.modifier.bind (d.modifiers[·]?)) w.level s,
   givenStat d (w.faction.bind (d.factions[·]?)) w.level s]

/-- A slot as the site shows it, in tenths. -/
def slotTenths (d : Site) (w : Worn) (spirit : Rat) (s : Stat) : Int := match d.items[w.item]? with
  | some it => tenthsOf (fsum (beforeEnchant d it w spirit s ++ afterJewels d w (atlanteanGives d it w spirit) s))
  | none => 0

/-! ## A build -/

/-- A build: three accessories, a chest piece, leggings and a shield, in the site's order. Any of them can be missing. -/
structure Build where
  acc1 : Option Worn
  acc2 : Option Worn
  acc3 : Option Worn
  chest : Option Worn
  legs : Option Worn
  shield : Option Worn
  deriving Repr

def Build.accessories (b : Build) : List Worn := [b.acc1, b.acc2, b.acc3].filterMap id
def Build.worn (b : Build) : List Worn := [b.acc1, b.acc2, b.acc3, b.chest, b.legs, b.shield].filterMap id

/-- `x` rounded to eight decimals. -/
def eightDecimals (x : Rat) : Rat := ((x * 100000000 + 1/2).floor : Rat) / 100000000

/-- The total before the site's limits on warding and insanity, in tenths. The site adds up the slots as doubles and
cuts off the noise at the eighth decimal. -/
def Build.rawTenths (d : Site) (b : Build) (spirit : Rat) (s : Stat) : Int :=
  (rnd (eightDecimals (fsum (b.worn.map fun w => shown (slotTenths d w spirit s)) *ᶠ 10))).floor

/-- The total the site shows, in tenths: warding and insanity stop counting at some point. -/
def Build.tenths (d : Site) (b : Build) (spirit : Rat) (s : Stat) : Int :=
  let x := b.rawTenths d spirit s
  if s = Stat.warding then min x (10 * d.capWarding) else if s = Stat.insanity then min x (10 * d.capInsanity) else x

/-- The EP of a build, without rounding. -/
def Build.ep (d : Site) (b : Build) (spirit : Rat) : Rat :=
  ((List.finRange 12).map fun s => d.epWeight s * (b.tenths d spirit s / 10)).sum

/-- EP with two decimals, as the site shows it. -/
def Build.epShown (d : Site) (b : Build) (spirit : Rat) : Rat := ((b.ep d spirit * 100 + 1/2).floor : Rat) / 100

/-! ## Stat points and classes -/

structure Points where
  magic : Nat
  strength : Nat
  weapons : Nat
  spirit : Nat
  deriving Repr

def Points.spent (p : Points) : Nat := p.magic + p.strength + p.weapons + p.spirit

/-- The class these points make. It goes by shares of the points spent. -/
def classOf (d : Site) (p : Points) : String :=
  if p.spent = 0 then "No build" else
  let mag := (p.magic : Rat) /ᶠ p.spent
  let str := (p.strength : Rat) /ᶠ p.spent
  let wpn := (p.weapons : Rat) /ᶠ p.spent
  let spi := (p.spirit : Rat) /ᶠ p.spent
  let middle (x : Rat) : Bool := d.savantLow ≤ x ∧ x < d.savantHigh
  if middle mag && middle str && middle wpn && middle spi then "Savant" else
  match [(spi, mag, "Paladin"), (spi, str, "Juggernaut"), (spi, wpn, "Knight"), (mag, str, "Warlock"), (mag, wpn, "Conjurer"), (str, wpn, "Warlord")].find?
      fun x => d.hybrid ≤ x.1 ∧ d.hybrid ≤ x.2.1 with
  | some x => x.2.2
  | none =>
  let single := [(spi, wpn, "Oracle"), (mag, wpn, "Mage"), (str, wpn, "Berserker"), (wpn, spi, "Warrior")]
  match single.find? fun x => d.pure ≤ x.1 with
  | some x => x.2.2
  | none =>
  match single.find? fun x => d.dominant ≤ x.1 ∧ x.2.1 < d.subRatio with
  | some x => x.2.2
  | none => "Savant"

/-- How many magics and how many fighting styles a class can have. -/
def abilitySlots (d : Site) (cls : String) : Nat × Nat := match d.awakenings.find? (·.name = cls) with
  | some a => if a.secondMagic then (2, 0) else if a.secondStyle then (0, 2) else (if a.noMagic then 0 else 1, if a.noStyle then 0 else 1)
  | none => (1, 1)

/-- How much of its stats Spirit gear gives. It goes by the share of all points the level allows. -/
def spiritScale (d : Site) (p : Points) : Rat :=
  let most := d.level * d.pointsPerLevel
  min (max ((if most = 0 then 0 else (p.spirit : Rat) /ᶠ most) *ᶠ d.spiritRatio) d.spiritMin) d.spiritMax

end BuildProof
