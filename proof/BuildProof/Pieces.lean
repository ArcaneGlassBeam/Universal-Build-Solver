import BuildProof.Jewels
/-!
# All pieces

Every way to put a piece together: item, level, enchant, modifier and faction. The jewels come later. The checker goes
through all of them itself, so a certificate can't leave one out. `scan_spec` proves that for every slot of an allowed
build, `scan` has a piece that covers it, or that the slot is too far from the best ones for a build that beats the answer.
-/

namespace BuildProof

/-! ## The parts of a piece -/

def enchantStats (d : Site) (level e : Nat) (s : Stat) : Rat := enchantGives d.enchants[e]? level s
def modifierStats (d : Site) (level m : Nat) (s : Stat) : Rat := givenStat d d.modifiers[m]? level s
def factionStats (d : Site) (level f : Nat) (s : Stat) : Rat := givenStat d d.factions[f]? level s
/-- What Atlantean gives if `g` is the stat that is missing. -/
def giftStats (d : Site) (level : Nat) (g : Stat) (s : Stat) : Rat := if some g = some s then essence d level s else 0
/-- And what it costs. -/
def giftCost (s : Stat) : Rat := if s = Stat.insanity then 1 else 0

/-- The stats Atlantean can give. -/
def gifts (d : Site) : List Stat := if Stat.power ∈ d.missingOrder then d.missingOrder else Stat.power :: d.missingOrder

/-- An enchant: its number, whether it takes Atlantean away, and what it brings. -/
structure Charm where
  number : Option Nat
  removes : Bool
  part : Part

/-- The parts that are the same for all items of one level. -/
structure Shared where
  level : Nat
  enchants : List Charm
  modifiers : Array Part
  factions : Array Part
  gifts : List (Stat × Part)

def shared (d : Site) (level : Nat) : Shared where
  level := level
  enchants := (List.range d.enchants.size).map fun e => ⟨some e, d.enchants[e]?.any (·.removesAtlantean), .of (enchantStats d level e)⟩
  modifiers := (Array.range d.modifiers.size).map fun m => .of (modifierStats d level m)
  factions := (Array.range d.factions.size).map fun f => .of (factionStats d level f)
  gifts := (gifts d).map fun g => (g, .of (giftStats d level g))

/-- Are the parts small enough for the rounding bounds? -/
def Shared.fine (sh : Shared) : Bool :=
  sh.enchants.all (·.part.small) && sh.modifiers.all (·.small) && sh.factions.all (·.small) && sh.gifts.all (·.2.small)

/-- The modifier and the faction, and what they bring. `gift`: what Atlantean gives, which needs an enchant that leaves
Atlantean on the piece. -/
structure Extra where
  modifier : Option Nat
  faction : Option Nat
  gift : Option Stat
  sockets : Nat
  part : Part

def extras (d : Site) (sh : Shared) (it : Item) (imbued : Part) : List Extra :=
  let cost := Part.of giftCost
  ⟨none, none, none, 0, .zero⟩ ::
  ((it.modifiers.filter (· ≠ d.atlantean)).map fun m =>
    ⟨some m, none, none, if m = d.gilded then 1 else 0, if m = d.imbued then imbued else sh.modifiers.getD m .zero⟩) ++
  (it.factions.map fun f => ⟨none, some f, none, 0, sh.factions.getD f .zero⟩) ++
  (if d.atlantean ∈ it.modifiers then sh.gifts.flatMap fun g =>
    ⟨some d.atlantean, none, some g.1, 0, g.2.add cost⟩ ::
      it.factions.map fun f => ⟨some d.atlantean, some f, some g.1, 0, (g.2.add cost).add (sh.factions.getD f .zero)⟩ else [])

theorem modifiers_get (d : Site) (level m : Nat) :
    (shared d level).modifiers.getD m .zero = .of (modifierStats d level m) := by
  by_cases h : m < d.modifiers.size
  · simp [shared, h]
  · simp only [shared, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rw [Array.getElem?_eq_none (by simpa using h)]
    exact (Part.of_zero fun s => by simp [modifierStats, givenStat, h]).symm

theorem factions_get (d : Site) (level f : Nat) :
    (shared d level).factions.getD f .zero = .of (factionStats d level f) := by
  by_cases h : f < d.factions.size
  · simp [shared, h]
  · simp only [shared, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rw [Array.getElem?_eq_none (by simpa using h)]
    exact (Part.of_zero fun s => by simp [factionStats, givenStat, h]).symm

/-! ## Every modifier and faction is there -/

theorem lowOf_zero : lowOf 0 = 0 := by rw [lowOf, Rat.zero_mul]; rfl
theorem someOf_zero : someOf 0 = 0 := by rw [someOf, Rat.zero_mul]; rfl

/-- `p` stands for the parts `l`. -/
def Adds (p : Part) (l : Stat → List Rat) : Prop :=
  ∀ s : Stat, p.lo[s] = ((l s).map lowOf).sum ∧ p.n[s] = ((l s).map someOf).sum

/-- For a slot as it is worn there is an extra with the same modifier and faction. `imb`: what Imbued would add. -/
theorem extra_there {d : Site} (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) {it : Item} {w : Worn} {gives : Option Stat}
    (hm : ∀ m ∈ w.modifier, m ∈ it.modifiers) (hf : ∀ f ∈ w.faction, f ∈ it.factions)
    (one : w.modifier.isSome → w.faction.isSome → w.modifier = some d.atlantean) (imb : Stats)
    (hg : ∀ g ∈ gives, g ∈ gifts d ∧ w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean)) :
    ∃ x ∈ extras d (shared d w.level) it (.of imb), x.gift = gives ∧
      (∀ s, afterJewels d { w with modifier := x.modifier, faction := x.faction } gives s = afterJewels d w gives s) ∧
      (gives.isSome → x.modifier = w.modifier) ∧ (gives = none → x.modifier = some d.atlantean → False) ∧ (x.modifier = some d.imbued ↔ w.modifier = some d.imbued) ∧
      x.sockets = (if w.modifier = some d.gilded then 1 else 0) ∧
      Adds x.part fun s => (if w.modifier = some d.imbued then imb s else 0) :: (afterJewels d w gives s).tail := by
  have none0 (s : Stat) : givenStat d none w.level s = 0 := rfl
  match gives, hg with
  | some g, hg =>
    obtain ⟨g1, g2, g3⟩ := hg g rfl
    have hmem : (g, Part.of (giftStats d w.level g)) ∈ (shared d w.level).gifts := List.mem_map_of_mem (f := fun g => (g, Part.of (giftStats d w.level g))) g1
    have i1 : ¬ (some d.atlantean = some d.imbued) := by simpa using h1.symm
    have i2 : ¬ (some d.atlantean = some d.gilded) := by simpa using h2.symm
    match hfac : w.faction with
    | none =>
      refine ⟨⟨some d.atlantean, none, some g, 0, (Part.of (giftStats d w.level g)).add (.of giftCost)⟩, ?_, rfl, fun s => by rw [← g2, ← hfac], fun _ => g2.symm, by simp, by rw [g2], by simp [g2, i2], fun s => ?_⟩
      · simp only [extras, hm d.atlantean g2, ite_true, List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, hmem, List.mem_cons_self⟩
      · simp only [Part.add_lo, Part.add_n, Part.of_lo, Part.of_n, afterJewels, g2, hfac, i1, ite_false, List.tail_cons, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero, or_true, ite_true, Option.bind_none, none0, giftStats, giftCost, Option.isSome_some, true_and]
        omega
    | some f =>
      refine ⟨⟨some d.atlantean, some f, some g, 0, ((Part.of (giftStats d w.level g)).add (.of giftCost)).add ((shared d w.level).factions.getD f .zero)⟩, ?_, rfl, fun s => by rw [← g2, ← hfac], fun _ => g2.symm, by simp, by rw [g2], by simp [g2, i2], fun s => ?_⟩
      · simp only [extras, hm d.atlantean g2, ite_true, List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, hmem, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf f hfac, rfl⟩)⟩
      · rw [factions_get]
        simp only [Part.add_lo, Part.add_n, Part.of_lo, Part.of_n, afterJewels, g2, hfac, i1, ite_false, List.tail_cons, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero, or_true, ite_true, giftStats, giftCost, Option.isSome_some, true_and, Option.bind_some, factionStats]
        omega
  | none, _ =>
    have plain (hmod : w.modifier = none ∨ w.modifier = some d.atlantean) : ∀ s, (afterJewels d w none s).tail =
        [0, 0, 0, givenStat d (w.faction.bind (d.factions[·]?)) w.level s] := fun s => by
      rcases hmod with h | h <;> simp [afterJewels, h, none0]
    have skip (hmod : w.modifier = none ∨ w.modifier = some d.atlantean) : ¬ w.modifier = some d.imbued ∧ ¬ w.modifier = some d.gilded := by
      rcases hmod with h | h <;> simp [h, h1.symm, h2.symm]
    by_cases hmod : w.modifier = none ∨ w.modifier = some d.atlantean
    · obtain ⟨s1, s2⟩ := skip hmod
      match hfac : w.faction with
      | none =>
        refine ⟨⟨none, none, none, 0, .zero⟩, List.mem_cons_self, rfl, fun s => ?_, by simp, by simp, by simp [s1], by simp [s2], fun s => ?_⟩
        · rcases hmod with h | h <;> simp [afterJewels, h, hfac, none0, enchantPart, enchantOf]
        simp only [plain hmod, s1, hfac, ite_false, Option.bind_none, none0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero,
          Part.zero_lo, Part.zero_n]
        omega
      | some f =>
        refine ⟨⟨none, some f, none, 0, (shared d w.level).factions.getD f .zero⟩, ?_, rfl, fun s => ?_, by simp, by simp, by simp [s1], by simp [s2], fun s => ?_⟩
        · simp only [extras, List.mem_cons, List.mem_append, List.mem_map]
          exact .inl (.inr ⟨f, hf f hfac, rfl⟩)
        · rcases hmod with h | h <;> simp [afterJewels, h, hfac, none0, enchantPart, enchantOf]
        · rw [factions_get]
          simp only [plain hmod, s1, hfac, ite_false, Option.bind_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero,
            Part.of_lo, Part.of_n, factionStats]
          omega
    · match hmm : w.modifier with
      | none => simp [hmm] at hmod
      | some m =>
        have hne : m ≠ d.atlantean := fun e => hmod (.inr (by rw [hmm, e]))
        have hfac : w.faction = none := by
          match hfac : w.faction with
          | none => rfl
          | some f => exact absurd (one (by simp [hmm]) (by simp [hfac])) fun h => hmod (.inr h)
        refine ⟨⟨some m, none, none, if m = d.gilded then 1 else 0, if m = d.imbued then .of imb else (shared d w.level).modifiers.getD m .zero⟩, ?_, rfl, fun s => by rw [← hmm, ← hfac], by simp, by simpa using hne, Iff.rfl, by simp, fun s => ?_⟩
        · simp only [extras, List.mem_cons, List.mem_append, List.mem_map]
          exact .inl (.inl (.inr ⟨m, List.mem_filter.mpr ⟨hm m hmm, by simpa using hne⟩, rfl⟩))
        · rw [modifiers_get]
          by_cases hi : m = d.imbued
          · simp only [afterJewels, hmm, hi, hfac, true_or, ite_true, Option.bind_none, none0, List.tail_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              lowOf_zero, someOf_zero, Part.of_lo, Part.of_n]
            simp [lowOf_zero, someOf_zero]
          · simp only [afterJewels, hmm, hi, hne, hfac, or_false, ite_false, Option.some.injEq, Option.bind_none, none0, List.tail_cons, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero, Part.of_lo, Part.of_n, modifierStats]
            simp [lowOf_zero, someOf_zero]

/-! ## What Atlantean gives

The gift is the first stat in the site's order that is still missing. The item and the enchant decide some of that. For
the rest it depends on the jewels, so there is one piece for each stat that it could be, with what that asks of the jewels. -/

/-- The stats that can be the gift. Each comes with the stats that jewels have to bring for that, and with the one that no
jewel may bring. -/
def giftChoices (base enchant : Part) : List Stat → List Stat → List (Stat × List Stat × Option Stat)
  | [], needs => [(Stat.power, needs, none)]
  | s :: l, needs =>
    if base.lo[s] < 0 || enchant.lo[s] < 0 then (s, needs, none) :: giftChoices base enchant l needs
    else if base.lo[s] = 0 && base.n[s] = 0 && enchant.lo[s] = 0 && enchant.n[s] = 0 then (s, needs, some s) :: giftChoices base enchant l (needs ++ [s])
    else giftChoices base enchant l needs

theorem lowOf_neg {x : Rat} (h : x < 0) : lowOf x < 0 := by
  unfold lowOf
  exact Rat.floor_lt_iff.mpr (by simp only [Rat.intCast_zero]; grind)

theorem zero_of {x : Rat} (h1 : lowOf x = 0) (h2 : someOf x = 0) : x = 0 := by
  have := lowOf_near x
  rw [h1, h2] at this
  simp only [Rat.intCast_zero] at this
  grind

/-- Do the jewels do what this choice asks for? -/
def Asks (ks : List (Stat → Int)) (needs : List Stat) (avoid : Option Stat) : Prop :=
  (∀ s ∈ needs, ∃ k ∈ ks, k s ≠ 0) ∧ ∀ s ∈ avoid, ∀ k ∈ ks, k s = 0

theorem gift_choice {base enchant : Stats} {ks : List (Stat → Int)} {order : List Stat} (hk : ∀ k ∈ ks, ∀ s ∈ order, 0 ≤ k s)
    {needs : List Stat} (hn : ∀ s ∈ needs, ∃ k ∈ ks, k s ≠ 0) :
    ∃ c ∈ giftChoices (.of base) (.of enchant) order needs, Asks ks c.2.1 c.2.2 ∧
      c.1 = (order.find? fun s => fsum ([base s, 0] ++ ks.map (fun k => shown (k s))) +ᶠ enchant s = 0).getD Stat.power := by
  induction order generalizing needs with
  | nil => exact ⟨_, List.mem_cons_self, ⟨hn, by simp⟩, rfl⟩
  | cons s l ih =>
    have hl : ∀ k ∈ ks, ∀ s ∈ l, 0 ≤ k s := fun k h t ht => hk k h t (by simp [ht])
    unfold giftChoices
    simp only [Part.of_lo, Part.of_n, List.find?_cons]
    split
    · split
      · exact ⟨_, List.mem_cons_self, ⟨hn, by simp⟩, rfl⟩
      · obtain ⟨c, h1, h2⟩ := ih hl hn
        exact ⟨c, List.mem_cons_of_mem _ h1, h2⟩
    next sign =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at sign
    have hb : 0 ≤ base s := Rat.not_lt.mp fun h => sign.1 (lowOf_neg h)
    have he : 0 ≤ enchant s := Rat.not_lt.mp fun h => sign.2 (lowOf_neg h)
    have hs : ∀ x ∈ [base s, 0] ++ ks.map (fun k => shown (k s)), 0 ≤ x := fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with (rfl | rfl) | ⟨k, h, rfl⟩
      · exact hb
      · exact Rat.le_refl
      · exact (shown_nonneg (hk k h s (by simp))).1
    obtain ⟨f1, f2⟩ := fsum_nonneg hs
    obtain ⟨-, f3⟩ := fadd_nonneg f1 he
    have all (h : fsum ([base s, 0] ++ ks.map (fun k => shown (k s))) +ᶠ enchant s = 0) : base s = 0 ∧ enchant s = 0 ∧ ∀ k ∈ ks, k s = 0 := by
      obtain ⟨h1, h2⟩ := f3 h
      refine ⟨f2 h1 _ (by simp), h2, fun k h => (shown_nonneg (hk k h s (by simp))).2 (f2 h1 _ ?_)⟩
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun k => shown (k s)) h)
    split
    · next zero =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at zero
      obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := zero
      split
      · next h =>
        exact ⟨_, List.mem_cons_self, ⟨hn, fun t ht k hk' => by cases ht; exact (all (of_decide_eq_true h)).2.2 k hk'⟩, rfl⟩
      · next h =>
        have h := of_decide_eq_false h
        obtain ⟨c, h1, h2⟩ := ih hl (needs := needs ++ [s]) fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · exact hn t ht
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            subst ht
            apply Decidable.byContradiction
            intro none
            have none : ∀ k ∈ ks, k t = 0 := fun k hk' => Decidable.byContradiction fun e => none ⟨k, hk', e⟩
            refine h ?_
            rw [zero_of z1 z2, zero_of z3 z4, fsum_zero]
            · exact fadd_zero
            · intro x hx
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
              rcases hx with (rfl | rfl) | ⟨k, h, rfl⟩
              · rfl
              · rfl
              · rw [none k h]; exact shown_zero
        exact ⟨c, List.mem_cons_of_mem _ h1, h2⟩
    · next zero =>
      split
      · next h =>
        obtain ⟨h1, h2, -⟩ := all (of_decide_eq_true h)
        rw [h1, h2, lowOf_zero, someOf_zero] at zero
        simp at zero
      · exact ih hl hn

/-! ## The search through all pieces -/

/-- What class gear asks of the player: this magic or fighting style, or none at all. -/
structure Ability where
  magic : Option Nat
  style : Option Nat
  noMagic : Bool
  noStyle : Bool
  deriving DecidableEq

/-- How a piece is put together, before it gets any jewels. -/
structure Make (K : Nat) where
  kind : Kind
  item : Nat
  level : Nat
  enchant : Option Nat
  modifier : Option Nat
  faction : Option Nat
  /-- Pieces with the same key can't be worn together, unless it is 0. -/
  key : Nat
  ability : Option Ability
  sockets : Nat
  row : Row K
  /-- Each of these stats has to come from a jewel, or Atlantean would give something else. -/
  needs : List Stat
  /-- And this one must not. -/
  avoid : Option Stat

/-- The prices of the first step, together with what a socket, the jewels of a piece, and the pieces that go in the same
slot are worth at most, and how far a piece can be from that. -/
structure First (K : Nat) where
  price : Row K
  socket : Int
  jewels : Nat → List Stat → Option Stat → Int
  top : Kind → Nat → Int
  slack : Int

variable {K : Nat}

/-- What a piece brings, and what the item counts for by itself. -/
def pieceRow (even : Stat → Bool) (rules : Vector Rule K) (item : Nat) (p : Part) : Row K := rules.map fun r => r.piece even p + r.count item

/-- What an enchant is worth, in units of 1/2^24, and the same for the rest of a piece. Together: a quick bound. -/
def enchantWorth (rules : Vector Rule K) (price : Row K) (e : Part) : Int := price.worth (rules.map (·.raw e))
def restWorth (rules : Vector Rule K) (price : Row K) (item : Nat) (p : Part) : Int :=
  price.worth (rules.map fun r => r.raw p + r.waste + unit * r.count item)

theorem worth_scaled (p x : Row K) (c : Int) : c * p.worth x = ((List.finRange K).map fun i => p[i] * (c * x[i])).sum := by
  rw [worth_eq, ← sum_mul, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp_apply]; rw [Int.mul_left_comm]

theorem quick (even : Stat → Bool) (rules : Vector Rule K) {price : Row K} (hp : ∀ i : Fin K, 0 ≤ price[i]) (item : Nat) (p e : Part) :
    unit * price.worth (pieceRow even rules item (p.add e)) ≤ restWorth rules price item p + enchantWorth rules price e := by
  unfold restWorth enchantWorth
  rw [← worth_add, worth_scaled, worth_eq]
  refine sum_le fun i _ => Int.mul_le_mul_of_nonneg_left ?_ (hp i)
  have := (rules[i]).piece_le even p e
  simp only [pieceRow, Row.add, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith, Int.mul_add] at *
  omega

def abilityOf (it : Item) : Option Ability :=
  let a : Ability := ⟨it.magic, it.style, it.gear = .arcanium && it.template, it.gear = .strength && it.template⟩
  if a = ⟨none, none, false, false⟩ then none else some a

/-- Only one amulet and one helmet can be worn, and nothing twice. -/
def keyOf (it : Item) : Nat := if it.kind = .accessory then match it.sub with
  | .amulet => 1
  | .helmet => 2
  | .plain => it.family + 3 else 0

/-- All ways to put `it`, which has this number, together at one level that are not too far from the best pieces.
`enchants`: with what they are worth. `best`: the most of that. `none` if a number is too large for the rounding bounds. -/
def scanItem (d : Site) (even : Stat → Bool) (rules : Vector Rule K) (first : First K) (sh : Shared) (enchants : List (Int × Charm)) (best : Int) (item : Nat) (it : Item) :
    List (Option (Make K)) :=
  let stats := Vector.ofFn (itemStat d it sh.level d.spiritMax)
  let base := Part.of fun s => stats[s]
  let imbued := Part.of (imbuedStat d (fun s => stats[s]) sh.level)
  if base.small && imbued.small && it.sockets < 9 then
    let key := keyOf it
    let ability := abilityOf it
    let least := first.top it.kind key - first.slack
    (extras d sh it imbued).flatMap fun x =>
      let p := base.add x.part
      let sockets := it.sockets + x.sockets
      let rest := restWorth rules first.price item p + unit * (first.socket * sockets - least)
      if rest + best < 0 then [] else
      enchants.flatMap fun y =>
        let e := y.2
        if rest + y.1 < 0 || x.gift.isSome && e.removes then [] else
        let row := pieceRow even rules item (p.add e.part)
        let worth := first.price.worth row
        if worth + first.socket * sockets < least then [] else
        let make (needs : List Stat) (avoid : Option Stat) : Option (Make K) :=
          some ⟨it.kind, item, sh.level, e.number, x.modifier, x.faction, key, ability, sockets, row, needs, avoid⟩
        match x.gift with
        | none => [make [] none]
        | some g => ((giftChoices base e.part d.missingOrder []).filter fun c => c.1 = g && least ≤ worth + first.jewels sockets c.2.1 c.2.2).map fun c => make c.2.1 c.2.2
  else [none]

/-- Can the item have this level? -/
def levelOk (d : Site) (it : Item) (level : Nat) : Bool :=
  it.minLevel ≤ d.level && (level = it.minLevel || level % 10 = 0 && it.minLevel ≤ level && level ≤ topLevel d it)

/-- The same for all items and levels. `ok`: which items can be part of a build? -/
def scan (d : Site) (ok : Nat → Item → Bool) (even : Stat → Bool) (rules : Vector Rule K) (first : First K) : List (Option (Make K)) :=
  let items := d.items.toList.zipIdx.filter fun x => ok x.2 x.1
  let bare : Int × Charm := (0, ⟨none, false, .zero⟩)
  let tasks := (List.range (max d.level 1 + 1)).map fun level => Task.spawn fun _ =>
    let items := items.filter (levelOk d ·.1 level)
    if items.isEmpty then [] else
    let sh := shared d level
    if sh.fine then
      let enchants := bare :: sh.enchants.map fun e => (enchantWorth rules first.price e.part, e)
      let best := most enchants
      items.flatMap fun x => if x.1.kind = .shield then scanItem d even rules first sh [bare] 0 x.2 x.1 else scanItem d even rules first sh enchants best x.2 x.1
    else [none]
  tasks.flatMap (·.get)

/-! ## Nothing is left out -/

/-- The piece with these jewels. -/
def Make.worn (m : Make K) (js : List Jewel) : Worn := ⟨m.item, m.level, m.enchant, m.modifier, m.faction, js⟩

/-- What a slot really brings for each rule. -/
def slotRow (d : Site) (rules : Vector Rule K) (w : Worn) : Row K := rules.map fun r => r.value (slotTenths d w d.spiritMax) + r.count w.item

/-- `m` stands for the item, enchant, modifier and faction of `w`: with its jewels, it brings at least as much as `w` for every rule. -/
structure Covers (d : Site) (rules : Vector Rule K) (w : Worn) (it : Item) (m : Make K) : Prop where
  same : slotRow d rules (m.worn w.jewels) = slotRow d rules w
  kind : m.kind = it.kind
  key : m.key = keyOf it
  ability : m.ability = abilityOf it
  sockets : w.jewels.length ≤ m.sockets
  rows : ∀ i : Fin K, (slotRow d rules w)[i] ≤ m.row[i] + (w.jewels.map fun j => (jewelRow rules (.ofFn (jewelTenths d j)))[i]).sum
  asks : Asks (w.jewels.map (jewelTenths d)) m.needs m.avoid
  size : ∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144

theorem same_slot {d : Site} {rules : Vector Rule K} {w : Worn} {it : Item} (hi : d.items[w.item]? = some it) {m f : Option Nat}
    (h1 : ∀ s, afterJewels d { w with modifier := m, faction := f } (atlanteanGives d it w d.spiritMax) s = afterJewels d w (atlanteanGives d it w d.spiritMax) s)
    (h2 : (atlanteanGives d it w d.spiritMax).isSome → m = w.modifier) (h3 : atlanteanGives d it w d.spiritMax = none → m = some d.atlantean → False)
    (h4 : m = some d.imbued ↔ w.modifier = some d.imbued) :
    slotRow d rules { w with modifier := m, faction := f } = slotRow d rules w := by
  have before (s : Stat) : beforeEnchant d it { w with modifier := m, faction := f } d.spiritMax s = beforeEnchant d it w d.spiritMax s := by
    unfold beforeEnchant
    dsimp only
    simp only [h4]
  have gives : atlanteanGives d it { w with modifier := m, faction := f } d.spiritMax = atlanteanGives d it w d.spiritMax := by
    match h : atlanteanGives d it w d.spiritMax with
    | none =>
      unfold atlanteanGives
      rw [ite_eq_right fun c => h3 h c.1]
    | some g =>
      have e := h2 (by rw [h]; rfl)
      rw [← h]
      unfold atlanteanGives
      simp only [e]
      rfl
  have : slotTenths d { w with modifier := m, faction := f } d.spiritMax = slotTenths d w d.spiritMax := by
    funext s
    unfold slotTenths
    simp only [hi, before, gives, h1]
  unfold slotRow
  rw [this]

theorem gives_spec {d : Site} {it : Item} {w : Worn} {g : Stat} (h : g ∈ atlanteanGives d it w d.spiritMax) :
    g ∈ gifts d ∧ w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean) := by
  unfold atlanteanGives at h
  split at h
  · next h' =>
    refine ⟨?_, h'⟩
    simp only [Option.mem_def, Option.some.injEq] at h
    unfold gifts
    match hf : d.missingOrder.find? fun s => fsum (beforeEnchant d it w d.spiritMax s) +ᶠ enchantPart d w s = 0 with
    | some g' =>
      rw [hf] at h; simp only [Option.getD_some] at h
      have := List.mem_of_find?_eq_some hf
      subst h; split
      · exact this
      · exact List.mem_cons_of_mem _ this
    | none =>
      rw [hf] at h; simp only [Option.getD_none] at h
      subst h; split
      · assumption
      · exact List.mem_cons_self
  · simp at h

theorem extras_small {d : Site} {level : Nat} (h : (shared d level).fine = true) :
    (∀ m s, Within 2048 (modifierStats d level m s)) ∧ (∀ f s, Within 2048 (factionStats d level f s)) ∧
      (∀ g ∈ gifts d, ∀ s, Within 2048 (giftStats d level g s)) ∧
      ∀ e ∈ (shared d level).enchants, e.part.small = true := by
  simp only [Shared.fine, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have zero : Within 2048 0 := by unfold Within; grind
  refine ⟨fun m s => ?_, fun f s => ?_, fun g hg s => ?_, h1⟩
  · by_cases hm : m < d.modifiers.size
    · exact Part.small_of (by simpa [shared] using h2 m (by simpa [shared] using hm)) s
    · simpa [modifierStats, givenStat, hm] using zero
  · by_cases hf : f < d.factions.size
    · exact Part.small_of (by simpa [shared] using h3 f (by simpa [shared] using hf)) s
    · simpa [factionStats, givenStat, hf] using zero
  · exact Part.small_of (h4 _ (List.mem_map_of_mem (f := fun g => (g, Part.of (giftStats d level g))) hg)) s

/-- Is this piece not too far from the best ones? -/
def Close (first : First K) (m : Make K) : Prop := first.top m.kind m.key - first.slack ≤ first.price.worth m.row + first.socket * m.sockets ∧
  first.top m.kind m.key - first.slack ≤ first.price.worth m.row + first.jewels m.sockets m.needs m.avoid

theorem scanItem_spec {d : Site} {even : Stat → Bool} {rules : Vector Rule K} {first : First K} (hp : ∀ i : Fin K, 0 ≤ first.price[i])
    (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) {it : Item} {w : Worn} (hi : d.items[w.item]? = some it)
    {enchants : List (Int × Charm)} {best : Int} (fine : (shared d w.level).fine = true)
    (hes : ∀ s, Within 2048 (enchantPart d w s))
    {v : Int} (he : (v, ⟨w.enchant, (enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)⟩) ∈ enchants)
    (hv0 : enchantWorth rules first.price (Part.of (enchantPart d w)) ≤ v) (hv1 : v ≤ best)
    (hm : ∀ m ∈ w.modifier, m ∈ it.modifiers) (hf : ∀ f ∈ w.faction, f ∈ it.factions)
    (one : w.modifier.isSome → w.faction.isSome → w.modifier = some d.atlantean)
    (hs : w.jewels.length ≤ it.sockets + if w.modifier = some d.gilded then 1 else 0)
    (hj : ∀ j ∈ w.jewels, ∀ s, (-4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096) ∧ (even s = true → jewelTenths d j s % 5 = 0) ∧
      (s ∈ d.missingOrder → 0 ≤ jewelTenths d j s))
    (ok : none ∉ scanItem d even rules first (shared d w.level) enchants best w.item it) :
    ∃ m, Covers d rules w it m ∧ (Close first m → some m ∈ scanItem d even rules first (shared d w.level) enchants best w.item it) := by
  obtain ⟨x, hx, hxg, xsame, xm1, xm2, xm3, hxs, hxp⟩ := extra_there h1 h2 hm hf one (imbuedStat d (itemStat d it w.level d.spiritMax) w.level)
    (gives := atlanteanGives d it w d.spiritMax) fun g hg => gives_spec hg
  have hv : (fun s : Stat => (Vector.ofFn (itemStat d it w.level d.spiritMax))[s]) = itemStat d it w.level d.spiritMax := by funext s; simp
  unfold scanItem at ok ⊢
  simp only [show (shared d w.level).level = w.level from rfl, hv] at ok ⊢
  split at ok
  case isFalse => simp at ok
  case isTrue small =>
  simp only [small, ite_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at small
  obtain ⟨⟨sb, si⟩, sn⟩ := small
  obtain ⟨fm, ff, fg, -⟩ := extras_small fine
  have zero : Within 2048 0 := by unfold Within; grind
  -- what the jewels do if Atlantean gives something
  have choice : ∃ c : List Stat × Option Stat, Asks (w.jewels.map (jewelTenths d)) c.1 c.2 ∧
      (match atlanteanGives d it w d.spiritMax with
        | none => c = ([], none)
        | some g => (g, c) ∈ giftChoices (.of (itemStat d it w.level d.spiritMax)) (.of (enchantPart d w)) d.missingOrder []) := by
    match hg : atlanteanGives d it w d.spiritMax with
    | none => exact ⟨_, ⟨by simp, by simp⟩, rfl⟩
    | some g =>
      obtain ⟨c, c1, c2, c3⟩ := gift_choice (base := itemStat d it w.level d.spiritMax) (enchant := enchantPart d w) (ks := w.jewels.map (jewelTenths d))
        (order := d.missingOrder) (needs := []) (fun k hk s h => by
          obtain ⟨j, h', rfl⟩ := List.mem_map.mp hk
          exact (hj j h' s).2.2 h) (by simp)
      have := gives_spec hg
      have e : c.1 = g := by
        unfold atlanteanGives at hg
        rw [ite_eq_left this.2] at hg
        rw [c3, ← Option.some.inj hg]
        have hmod : ¬ w.modifier = some d.imbued := by rw [this.2.1]; simpa using h1.symm
        congr 1
        congr 1
        funext s
        simp only [beforeEnchant, hmod, ite_false, List.map_map, Function.comp_def]
      exact ⟨c.2, c2, by rw [← e]; exact c1⟩
  obtain ⟨c, asks, choice⟩ := choice
  generalize hbase : Part.of (itemStat d it w.level d.spiritMax) = base at *
  generalize he0 : Part.of (enchantPart d w) = e at *
  have parts : ∀ s : Stat, ((base.add x.part).add e).lo[s] = ((([itemStat d it w.level d.spiritMax s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level d.spiritMax) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w d.spiritMax) s)).map lowOf).sum ∧ ((base.add x.part).add e).n[s] =
      ((([itemStat d it w.level d.spiritMax s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level d.spiritMax) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w d.spiritMax) s)).map someOf).sum := fun s => by
    have := hxp s
    rw [Part.add_lo, Part.add_n, Part.add_lo, Part.add_n, this.1, this.2, ← hbase, ← he0, Part.of_lo, Part.of_n, Part.of_lo, Part.of_n]
    unfold afterJewels
    simp only [List.map_cons, List.sum_cons, List.tail_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil]
    omega
  have within : ∀ s, ∀ y ∈ [itemStat d it w.level d.spiritMax s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level d.spiritMax) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w d.spiritMax) s, Within 2048 y := fun s y hy => by
    simp only [afterJewels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl
    · rw [← hbase] at sb; exact Part.small_of sb s
    · split
      · exact Part.small_of si s
      · exact zero
    · exact hes s
    · match hg : atlanteanGives d it w d.spiritMax with
      | none => simpa using zero
      | some g => simpa [giftStats] using fg g (gives_spec hg).1 s
    · split
      · unfold Within; grind
      · exact zero
    · split
      · exact zero
      · match w.modifier with
        | none => exact zero
        | some m => exact fm m s
    · match w.faction with
      | none => exact zero
      | some f => exact ff f s
  have slot : ∀ s, slotTenths d w d.spiritMax s = tenthsOf (fsum ([itemStat d it w.level d.spiritMax s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level d.spiritMax) w.level s else 0]
      ++ (w.jewels.map (jewelTenths d)).map (fun k => shown (k s)) ++ afterJewels d w (atlanteanGives d it w d.spiritMax) s)) := fun s => by
    simp only [slotTenths, hi, beforeEnchant, List.map_map, Function.comp_def]
  have few : (w.jewels.map (jewelTenths d)).length ≤ 9 := by rw [List.length_map]; split at hs <;> omega
  have bounded : ∀ k ∈ w.jewels.map (jewelTenths d), ∀ s, -4096 ≤ k s ∧ k s ≤ 4096 := fun k hk s => by
    obtain ⟨j, h, rfl⟩ := List.mem_map.mp hk
    exact (hj j h s).1
  have evens : ∀ s, even s = true → ∀ k ∈ w.jewels.map (jewelTenths d), k s % 5 = 0 := fun s h k hk => by
    obtain ⟨j, h', rfl⟩ := List.mem_map.mp hk
    exact (hj j h' s).2.1 h
  refine ⟨⟨it.kind, w.item, w.level, w.enchant, x.modifier, x.faction, keyOf it, abilityOf it, it.sockets + x.sockets,
    pieceRow even rules w.item ((base.add x.part).add e), c.1, c.2⟩, ⟨?_, rfl, rfl, rfl, by simpa [hxs] using hs, fun i => ?_, asks, fun s => ?_⟩, fun ⟨worth, near⟩ => ?_⟩
  · exact same_slot hi xsame xm1 xm2 xm3
  · have := slot_covered rules[i] within bounded evens (fun s => by simp [afterJewels]) few (fun s => (parts s).1) (fun s => (parts s).2)
    simp only [List.map_map, Function.comp_def] at this slot
    simp only [jewelRow_get]
    simp only [slotRow, pieceRow, funext slot, Fin.getElem_fin, Vector.getElem_map] at this ⊢
    omega
  · have := slot_bounds (ks := (w.jewels.map (jewelTenths d)).map (· s)) (within s) (by simpa using fun j h => (hj j h s).1) (by simp [afterJewels]) (by simpa using few)
    rw [slot s]
    simp only [List.map_map, Function.comp_def] at this ⊢
    exact this.2.2.2
  · dsimp only at worth near ⊢
    refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
    have bound := quick even rules hp w.item (base.add x.part) e
    generalize hl : first.top it.kind (keyOf it) - first.slack = least at *
    have far : 0 ≤ restWorth rules first.price w.item (base.add x.part) + unit * (first.socket * ((it.sockets + x.sockets : Nat) : Int) - least) + v := by
      have := Int.mul_le_mul_of_nonneg_left worth (show 0 ≤ unit by decide)
      rw [Int.mul_add] at this
      rw [Int.mul_sub]
      omega
    rw [ite_eq_right (by omega)]
    refine List.mem_flatMap.mpr ⟨_, he, ?_⟩
    have hat : ¬ (x.gift.isSome && (enchantOf d w).any (·.removesAtlantean)) = true := by
      rw [hxg]
      match hg : atlanteanGives d it w d.spiritMax with
      | none => simp
      | some g => simpa using (gives_spec hg).2.2
    dsimp only
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, hat⟩), ite_eq_right (by omega), hxg]
    match hg : atlanteanGives d it w d.spiritMax with
    | none =>
      rw [hg] at choice; dsimp only at choice
      rw [choice]; exact List.mem_cons_self
    | some g =>
      rw [hg] at choice
      exact List.mem_map.mpr ⟨(g, c), List.mem_filter.mpr ⟨choice, by simpa using near⟩, rfl⟩

theorem levelOk_iff {d : Site} {it : Item} {level : Nat} : levelOk d it level = true ↔ LevelOk d it level := by
  simp [levelOk, LevelOk, and_assoc]

theorem level_le {d : Site} {it : Item} {level : Nat} (h : LevelOk d it level) : level < max d.level 1 + 1 := by
  unfold LevelOk topLevel at h
  rcases h with ⟨h1, h2 | ⟨-, -, h2⟩⟩
  · omega
  · have : (if 10 ≤ d.level then d.level / 10 * 10 else 1) ≤ max d.level 1 := by split <;> omega
    omega


theorem worth_no_enchant (rules : Vector Rule K) (price : Row K) : enchantWorth rules price .zero = 0 := by
  have : rules.map (·.raw .zero) = (.zero : Row K) := by
    ext i hi
    simp only [Vector.getElem_map, Rule.raw, rawTerm, Part.zero_lo, Part.zero_n]
    have : ∀ l : List (Stat × Int), (l.map fun x => x.2 * if 0 ≤ x.2 then (0 : Int) + 0 else 0).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; split <;> simp
    rw [this]; simp [Row.zero]
  unfold enchantWorth
  rw [this, worth_zero]

/-- For every piece that can be worn, `scan` has one that covers it, unless it is too far from the best ones. -/
theorem scan_spec {d : Site} {a : Ask} {allowed : Nat → Item → Bool} {even : Stat → Bool} {rules : Vector Rule K} {first : First K} (hp : ∀ i : Fin K, 0 ≤ first.price[i])
    (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) (ok : none ∉ scan d allowed even rules first)
    (hj : ∀ j, JewelOk d a j → ∀ s, (-4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096) ∧ (even s = true → jewelTenths d j s % 5 = 0) ∧
      (s ∈ d.missingOrder → 0 ≤ jewelTenths d j s))
    {w : Worn} {kind : Kind} (hw : WornOk d a kind w) (can : ∀ it, d.items[w.item]? = some it → allowed w.item it = true) :
    ∃ it p, d.items[w.item]? = some it ∧ it.kind = kind ∧ Covers d rules w it p ∧ (Close first p → some p ∈ scan d allowed even rules first) := by
  obtain ⟨it, hi, hit⟩ := hw.item
  have hi : d.items[w.item]? = some it := hi
  let items := d.items.toList.zipIdx.filter fun x => allowed x.2 x.1
  have mem : (it, w.item) ∈ items.filter (levelOk d ·.1 w.level) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, can it hi⟩, levelOk_iff.mpr hit.level⟩
    rw [List.mk_mem_zipIdx_iff_getElem?]; simpa using hi
  let bare : Int × Charm := (0, ⟨none, false, .zero⟩)
  let charms (level : Nat) := bare :: (shared d level).enchants.map fun e => (enchantWorth rules first.price e.part, e)
  have scan_eq : scan d allowed even rules first = (List.range (max d.level 1 + 1)).flatMap fun level =>
    if (items.filter (levelOk d ·.1 level)).isEmpty then [] else
    if (shared d level).fine then (items.filter (levelOk d ·.1 level)).flatMap fun x =>
      if x.1.kind = .shield then scanItem d even rules first (shared d level) [bare] 0 x.2 x.1
      else scanItem d even rules first (shared d level) (charms level) (most (charms level)) x.2 x.1
    else [none] := by
    unfold scan
    dsimp only
    rw [List.flatMap_map]
    rfl
  have level := List.mem_range.mpr (level_le hit.level)
  have there : ¬ (items.filter (levelOk d ·.1 w.level)).isEmpty = true := fun h => by
    rw [List.isEmpty_iff.mp h] at mem; simp at mem
  have fine : (shared d w.level).fine = true := by
    by_cases h : (shared d w.level).fine = true
    · exact h
    · refine absurd ?_ ok
      rw [scan_eq]
      refine List.mem_flatMap.mpr ⟨w.level, level, ?_⟩
      rw [ite_eq_right there, ite_eq_right h]; simp
  obtain ⟨enchants, best, sub, he⟩ : ∃ enchants best, (∀ y ∈ scanItem d even rules first (shared d w.level) enchants best w.item it, y ∈ scan d allowed even rules first) ∧
      ∃ v, (v, (⟨w.enchant, (enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)⟩ : Charm)) ∈ enchants ∧
        enchantWorth rules first.price (Part.of (enchantPart d w)) ≤ v ∧ v ≤ best ∧ (Part.of (enchantPart d w)).small = true := by
    have sub (y) (hy : y ∈ if it.kind = .shield then scanItem d even rules first (shared d w.level) [bare] 0 w.item it
        else scanItem d even rules first (shared d w.level) (charms w.level) (most (charms w.level)) w.item it) : y ∈ scan d allowed even rules first := by
      rw [scan_eq]
      refine List.mem_flatMap.mpr ⟨w.level, level, ?_⟩
      rw [ite_eq_right there, ite_eq_left fine]
      exact List.mem_flatMap.mpr ⟨(it, w.item), mem, hy⟩
    have zero : Part.zero.small = true := Vector.all_eq_true.mpr fun i hi => by simp [Part.zero]
    have plain (h : w.enchant = none) : (⟨w.enchant, (enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)⟩ : Charm) = ⟨none, false, .zero⟩ := by
      have e : enchantOf d w = none := by simp [enchantOf, h]
      have : Part.of (enchantPart d w) = .zero := Part.of_zero fun s => by simp [enchantPart, enchantGives, e]
      rw [this, e, h]; rfl
    by_cases hs : it.kind = .shield
    · have h : w.enchant = none := by
        match h : w.enchant with
        | none => rfl
        | some e => exact absurd (hit.kind ▸ hs) (hw.enchant e h).2
      refine ⟨[bare], 0, fun y hy => sub y (by rw [ite_eq_left hs]; exact hy), 0, by rw [plain h]; exact List.mem_cons_self, ?_, Int.le_refl _, ?_⟩
      · have := congrArg Charm.part (plain h); dsimp only at this; rw [this, worth_no_enchant]; exact Int.le_refl _
      · have := congrArg Charm.part (plain h); dsimp only at this; rw [this]; exact zero
    · refine ⟨charms w.level, most (charms w.level), fun y hy => sub y (by rw [ite_eq_right hs]; exact hy), enchantWorth rules first.price (Part.of (enchantPart d w)), ?_⟩
      have key : (enchantWorth rules first.price (Part.of (enchantPart d w)), (⟨w.enchant, (enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)⟩ : Charm)) ∈ charms w.level ∧
          (Part.of (enchantPart d w)).small = true := by
        match h : w.enchant with
        | none =>
          have e := plain h
          have := congrArg Charm.part e; dsimp only at this
          rw [h] at e
          rw [e, this, worth_no_enchant]
          exact ⟨List.mem_cons_self, zero⟩
        | some e =>
          obtain ⟨h3, -⟩ := hw.enchant e h
          have m : (⟨some e, (enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)⟩ : Charm) ∈ (shared d w.level).enchants := by
            refine List.mem_map.mpr ⟨e, List.mem_range.mpr h3, ?_⟩
            simp only [enchantOf, h, Option.bind_some, Charm.mk.injEq, true_and]
            congr 1; funext s
            simp [enchantStats, enchantPart, enchantOf, h]
          exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, m, rfl⟩), (extras_small fine).2.2.2 _ m⟩
      exact ⟨key.1, Int.le_refl _, le_most key.1, key.2⟩
  obtain ⟨v, he, v0, v1, small⟩ := he
  obtain ⟨p, cover, there⟩ := scanItem_spec hp h1 h2 hi (rules := rules) (first := first) fine
    (Part.small_of small) he v0 v1 hit.modifier hit.faction hw.one hit.sockets
    (fun j h => hj j (hw.jewels j h)) (fun h => ok (sub _ h))
  exact ⟨it, p, hi, hit.kind, cover, fun h => sub _ (there h)⟩

end BuildProof
