import BuildProof.Site
/-!
# What is claimed

What a player can ask for, which builds are allowed, and what it means that nothing beats a build.
-/

namespace BuildProof

/-- What to search for. The numbers are exact. -/
structure Ask where
  /-- What a point of each stat and of EP is worth. -/
  goal : List (Stat × Rat)
  goalEP : Rat
  low : List (Stat × Rat)
  high : List (Stat × Rat)
  /-- EP has to be above this, and at most that. -/
  lowEP : Option Rat
  highEP : Option Rat
  shields : Bool
  insanity : Nat
  /-- Warding cancels insanity before the limit on insanity. -/
  warded : Bool
  /-- `none`: any amount -/
  drawback : Option Rat
  /-- The best tier of the jewels, by number. -/
  tier : Nat
  ban : List Nat
  /-- One item of each of these lists has to be worn. -/
  force : List (List Nat)
  /-- Arcanium, fighting style and Spirit gear -/
  classGear : Bool
  /-- The player's magics and fighting styles. `none`: any -/
  magics : Option (List Nat)
  styles : Option (List Nat)

/-- The highest level an item can have for this player. -/
def topLevel (d : Site) (it : Item) : Nat :=
  min (if it.maxLevel = 0 then d.level else it.maxLevel) (if 10 ≤ d.level then d.level / 10 * 10 else 1)

/-- An item has its lowest level or a multiple of 10. -/
def LevelOk (d : Site) (it : Item) (level : Nat) : Prop :=
  it.minLevel ≤ d.level ∧ (level = it.minLevel ∨ level % 10 = 0 ∧ it.minLevel ≤ level ∧ level ≤ topLevel d it)

def HalfOk (d : Site) (a : Ask) (h : Half) : Prop := h.gem < d.gems.size ∧ h.tier ≤ a.tier
def JewelOk (d : Site) (a : Ask) (j : Jewel) : Prop := HalfOk d a j.main ∧ ∀ h ∈ j.fused, HalfOk d a h

/-- `it`, worn like this, can go in a slot of this kind. -/
structure ItemOk (d : Site) (a : Ask) (kind : Kind) (w : Worn) (it : Item) : Prop where
  kind : it.kind = kind
  gear : it.gear = .normal ∨ a.classGear = true
  allowed : w.item ∉ a.ban
  level : LevelOk d it w.level
  modifier : ∀ m ∈ w.modifier, m ∈ it.modifiers
  faction : ∀ f ∈ w.faction, f ∈ it.factions
  sockets : w.jewels.length ≤ it.sockets + if w.modifier = some d.gilded then 1 else 0

structure WornOk (d : Site) (a : Ask) (kind : Kind) (w : Worn) : Prop where
  item : ∃ it ∈ d.items[w.item]?, ItemOk d a kind w it
  /-- The enchants of shields change no stats and are left out. -/
  enchant : ∀ e ∈ w.enchant, e < d.enchants.size ∧ kind ≠ .shield
  /-- Of the modifiers, only Atlantean goes together with a faction. -/
  one : w.modifier.isSome → w.faction.isSome → w.modifier = some d.atlantean
  jewels : ∀ j ∈ w.jewels, JewelOk d a j

def familyOf (d : Site) (w : Worn) : Option Nat := d.items[w.item]?.map (·.family)
def subOf (d : Site) (w : Worn) : Sub := (d.items[w.item]?.map (·.sub)).getD .plain

/-- Two accessories that can be worn together: not the same item, not two amulets, not two helmets. -/
def Together (d : Site) (v w : Worn) : Prop := familyOf d v ≠ familyOf d w ∧ (subOf d v = .plain ∨ subOf d v ≠ subOf d w)

/-- What a player needs for a build: stat points, magics and fighting styles. -/
structure Kit where
  points : Points
  magics : List Nat
  styles : List Nat
  deriving Repr

/-- Can someone with these magics and styles wear this? -/
structure Suits (magics styles : List Nat) (it : Item) : Prop where
  noMagic : it.gear = .arcanium → it.template = true → magics = []
  magic : ∀ m ∈ it.magic, m ∈ magics
  noStyle : it.gear = .strength → it.template = true → styles = []
  style : ∀ s ∈ it.style, s ∈ styles

/-- Can a player of this level have this, and wear the build with it? With Spirit gear, there have to be enough points in
Spirit for its full strength. -/
structure KitOk (d : Site) (a : Ask) (b : Build) (k : Kit) : Prop where
  points : k.points.spent ≤ d.level * d.pointsPerLevel
  magics : k.magics.length ≤ (abilitySlots d (classOf d k.points)).1
  styles : k.styles.length ≤ (abilitySlots d (classOf d k.points)).2
  ownMagics : ∀ l ∈ a.magics, k.magics = l
  ownStyles : ∀ l ∈ a.styles, k.styles = l
  suits : ∀ w ∈ b.worn, ∀ it ∈ d.items[w.item]?, Suits k.magics k.styles it ∧ (it.gear = .spirit → spiritScale d k.points = d.spiritMax)

/-- The stats of a build, with Spirit gear at full strength. -/
abbrev Build.total (d : Site) (b : Build) (s : Stat) : Int := b.tenths d d.spiritMax s

/-- The builds that can be worn and meet all rules. -/
structure Legal (d : Site) (a : Ask) (b : Build) : Prop where
  acc1 : ∀ w ∈ b.acc1, WornOk d a .accessory w
  acc2 : ∀ w ∈ b.acc2, WornOk d a .accessory w
  acc3 : ∀ w ∈ b.acc3, WornOk d a .accessory w
  chest : ∀ w ∈ b.chest, WornOk d a .chest w
  legs : ∀ w ∈ b.legs, WornOk d a .legs w
  shield : ∀ w ∈ b.shield, WornOk d a .shield w ∧ a.shields = true
  together : b.accessories.Pairwise (Together d)
  low : ∀ r ∈ a.low, r.2 ≤ b.total d r.1 / 10
  high : ∀ r ∈ a.high, (b.total d r.1 / 10 : Rat) ≤ r.2
  lowEP : ∀ v ∈ a.lowEP, v < b.epShown d d.spiritMax
  highEP : ∀ v ∈ a.highEP, b.epShown d d.spiritMax ≤ v
  insanity : (b.worn.map fun w => slotTenths d w d.spiritMax Stat.insanity).sum
    - (if a.warded then (b.worn.map fun w => slotTenths d w d.spiritMax Stat.warding).sum else 0) ≤ 10 * a.insanity
  drawback : ∀ v ∈ a.drawback, (b.total d Stat.drawback / 10 : Rat) ≤ v
  force : ∀ l ∈ a.force, ∃ w ∈ b.worn, w.item ∈ l
  kit : ∃ k, KitOk d a b k

/-- What the player wants as much as possible of. -/
def goalOf (d : Site) (a : Ask) (b : Build) : Rat :=
  (a.goal.map fun g => g.2 * (b.total d g.1 / 10 : Rat)).sum + a.goalEP * b.ep d d.spiritMax

/-- What a certificate can say about a question. -/
inductive Claim where
  /-- This build is allowed, has this goal, and nothing beats it. -/
  | best (build : Build) (kit : Kit) (goal : Rat)
  /-- No allowed build has a higher goal than this. -/
  | atMost (goal : Rat)
  /-- No build is allowed. -/
  | impossible

/-- A number that no allowed build can beat, or nothing if there is no allowed build. -/
def Claim.top : Claim → Option Rat
  | .best _ _ v => some v
  | .atMost v => some v
  | .impossible => none

/-- What it means that a claim is true. -/
def Claim.True (d : Site) (a : Ask) : Claim → Prop
  | .best b _ v => Legal d a b ∧ goalOf d a b = v ∧ ∀ b', Legal d a b' → goalOf d a b' ≤ v
  | .atMost v => ∀ b, Legal d a b → goalOf d a b ≤ v
  | .impossible => ∀ b, ¬ Legal d a b

end BuildProof
