import BuildProof.Rows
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

/-- The parts that are the same for all items of one level. An enchant comes with whether it takes Atlantean away. -/
structure Shared where
  level : Nat
  enchants : List (Bool × Part)
  modifiers : Array Part
  factions : Array Part
  gifts : List Part

def shared (d : Site) (level : Nat) : Shared where
  level := level
  enchants := (List.range d.enchants.size).map fun e => (d.enchants[e]?.any (·.removesAtlantean), .of (enchantStats d level e))
  modifiers := (Array.range d.modifiers.size).map fun m => .of (modifierStats d level m)
  factions := (Array.range d.factions.size).map fun f => .of (factionStats d level f)
  gifts := (gifts d).map fun g => .of (giftStats d level g)

/-- Are the parts small enough for the rounding bounds, and do the enchants leave the rare stats alone? -/
def Shared.fine (sh : Shared) : Bool :=
  sh.enchants.all (fun e => e.2.small && e.2.common) && sh.modifiers.all (·.small) && sh.factions.all (·.small) && sh.gifts.all (·.small)

/-- What the modifier and the faction bring. `atlantean`: only with an enchant that leaves Atlantean on the piece. -/
structure Extra where
  sockets : Nat
  part : Part
  atlantean : Bool

def extras (d : Site) (sh : Shared) (it : Item) (imbued : Part) : List Extra :=
  let cost := Part.of giftCost
  ⟨0, .zero, false⟩ ::
  ((it.modifiers.filter (· ≠ d.atlantean)).map fun m =>
    ⟨if m = d.gilded then 1 else 0, if m = d.imbued then imbued else sh.modifiers.getD m .zero, false⟩) ++
  (it.factions.map fun f => ⟨0, sh.factions.getD f .zero, false⟩) ++
  (if d.atlantean ∈ it.modifiers then sh.gifts.flatMap fun g =>
    ⟨0, g.add cost, true⟩ :: it.factions.map fun f => ⟨0, (g.add cost).add (sh.factions.getD f .zero), true⟩ else [])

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
theorem someOf_zero : someOf 0 = 0 := by simp [someOf]

/-- `p` stands for the parts `l`. -/
def Adds (p : Part) (l : Stat → List Rat) : Prop :=
  ∀ s : Stat, p.lo[s] = ((l s).map lowOf).sum ∧ p.n[s] = ((l s).map someOf).sum

/-- For a slot as it is worn there is an extra with the same modifier and faction. `imb`: what Imbued would add. -/
theorem extra_there {d : Site} (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) {it : Item} {w : Worn} {gives : Option Stat}
    (hm : ∀ m ∈ w.modifier, m ∈ it.modifiers) (hf : ∀ f ∈ w.faction, f ∈ it.factions)
    (one : w.modifier.isSome → w.faction.isSome → w.modifier = some d.atlantean) (imb : Stats)
    (hg : ∀ g ∈ gives, g ∈ gifts d ∧ w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean)) :
    ∃ x ∈ extras d (shared d w.level) it (.of imb), (x.atlantean = true → ¬ (enchantOf d w).any (·.removesAtlantean)) ∧
      x.sockets = (if w.modifier = some d.gilded then 1 else 0) ∧
      Adds x.part fun s => (if w.modifier = some d.imbued then imb s else 0) :: (afterJewels d w gives s).tail := by
  have none0 (s : Stat) : givenStat d none w.level s = 0 := rfl
  match gives, hg with
  | some g, hg =>
    obtain ⟨g1, g2, g3⟩ := hg g rfl
    have hmem : (Part.of (giftStats d w.level g)) ∈ (shared d w.level).gifts := List.mem_map_of_mem g1
    have i1 : ¬ (some d.atlantean = some d.imbued) := by simpa using h1.symm
    have i2 : ¬ (some d.atlantean = some d.gilded) := by simpa using h2.symm
    match hfac : w.faction with
    | none =>
      refine ⟨⟨0, (Part.of (giftStats d w.level g)).add (.of giftCost), true⟩, ?_, fun _ => g3, by simp [g2, i2], fun s => ?_⟩
      · simp only [extras, hm d.atlantean g2, ite_true, List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, hmem, List.mem_cons_self⟩
      · simp only [Part.add_lo, Part.add_n, Part.of_lo, Part.of_n, afterJewels, g2, hfac, i1, ite_false, List.tail_cons, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero, or_true, ite_true, Option.bind_none, none0, giftStats, giftCost, Option.isSome_some, true_and]
        omega
    | some f =>
      refine ⟨⟨0, ((Part.of (giftStats d w.level g)).add (.of giftCost)).add ((shared d w.level).factions.getD f .zero), true⟩, ?_, fun _ => g3, by simp [g2, i2], fun s => ?_⟩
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
        refine ⟨⟨0, .zero, false⟩, List.mem_cons_self, by simp, by simp [s2], fun s => ?_⟩
        simp only [plain hmod, s1, hfac, ite_false, Option.bind_none, none0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowOf_zero, someOf_zero,
          Part.zero_lo, Part.zero_n]
        omega
      | some f =>
        refine ⟨⟨0, (shared d w.level).factions.getD f .zero, false⟩, ?_, by simp, by simp [s2], fun s => ?_⟩
        · simp only [extras, List.mem_cons, List.mem_append, List.mem_map]
          exact .inl (.inr ⟨f, hf f hfac, rfl⟩)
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
        refine ⟨⟨if m = d.gilded then 1 else 0, if m = d.imbued then .of imb else (shared d w.level).modifiers.getD m .zero, false⟩, ?_, by simp, by simp, fun s => ?_⟩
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

/-! ## The search through all pieces -/

/-- The groups of pieces that compete for the same places. -/
inductive Group | chest | legs | shield | amulet | helmet | other deriving DecidableEq, Repr
def groupOf (it : Item) : Group := match it.kind with
  | .chest => .chest
  | .legs => .legs
  | .shield => .shield
  | .accessory => match it.sub with
    | .amulet => .amulet
    | .helmet => .helmet
    | .plain => .other

/-- The prices of the first step, together with what a socket and the best piece of each group are worth at most, and how
far a piece can be from the best of its group. -/
structure First (K : Nat) where
  price : Row K
  socket : Int
  top : Group → Int
  slack : Int

variable {K : Nat}

def pieceRow (rules : Vector Rule K) (p : Part) : Row K := rules.map (·.piece p)

/-- What an enchant is worth, in units of 1/2^24, and the same for the rest of a piece. Together: a quick bound. -/
def enchantWorth (rules : Vector Rule K) (price : Row K) (e : Part) : Int := price.worth (rules.map (·.raw e))
def restWorth (rules : Vector Rule K) (price : Row K) (p : Part) : Int :=
  price.worth (rules.map fun r => r.raw p + unit * r.held p + r.waste)

theorem quick (rules : Vector Rule K) {price : Row K} (hp : ∀ i : Fin K, 0 ≤ price[i]) (p e : Part) (he : e.common = true) :
    unit * price.worth (pieceRow rules (p.add e)) ≤ restWorth rules price p + enchantWorth rules price e := by
  unfold restWorth enchantWorth
  rw [← worth_add]
  have : unit * price.worth (pieceRow rules (p.add e)) = total K fun i => price[i] * (unit * (pieceRow rules (p.add e))[i]) := by
    unfold Row.worth
    generalize pieceRow rules (p.add e) = x
    have mul : ∀ {k : Nat} (f : Fin k → Int), unit * total k f = total k fun i => unit * f i := by
      intro k f
      induction k with
      | zero => rfl
      | succ k ih => simp only [total, Int.mul_add, ih]
    rw [mul]; congr 1; funext i
    rw [Int.mul_left_comm]
  rw [this]
  refine total_le fun i => Int.mul_le_mul_of_nonneg_left ?_ (hp i)
  have := (rules[i]).piece_le p e he
  simp only [pieceRow, Row.add, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith] at *
  omega

/-- All ways to put `it` together at one level that are not too far from the best piece of the group. `none` if a number
is too large for the rounding bounds. -/
def scanItem (d : Site) (rules : Vector Rule K) (first : First K) (sh : Shared) (enchants : List (Bool × Part)) (it : Item) :
    List (Option (Group × Cand K)) :=
  let stats := Vector.ofFn (itemStat d it sh.level 1)
  let base := Part.of fun s => stats[s]
  let imbued := Part.of (imbuedStat d (fun s => stats[s]) sh.level)
  if base.small && imbued.small && it.sockets < 9 then
    let least := first.top (groupOf it) - first.slack
    let best := most (enchants.map fun e => (enchantWorth rules first.price e.2, e))
    (extras d sh it imbued).flatMap fun x =>
      let p := base.add x.part
      let sockets := it.sockets + x.sockets
      if restWorth rules first.price p + best + unit * (first.socket * sockets) < unit * least then [] else
      enchants.filterMap fun e =>
        if x.atlantean && e.1 then none else
        let c : Cand K := ⟨some it.family, sockets, pieceRow rules (p.add e.2)⟩
        if least ≤ c.worth first.price first.socket then some (some (groupOf it, c)) else none
  else [none]

/-- Can the item have this level? -/
def levelOk (d : Site) (it : Item) (level : Nat) : Bool :=
  it.minLevel ≤ d.level && (level = it.minLevel || level % 10 = 0 && it.minLevel ≤ level && level ≤ topLevel d it)

/-- The same for all items and levels. -/
def scan (d : Site) (a : Ask) (rules : Vector Rule K) (first : First K) : List (Option (Group × Cand K)) :=
  let items := (d.items.toList.zipIdx.filter fun x => x.1.gear = .normal && !a.ban.contains x.2 && (x.1.kind ≠ .shield || a.shields)).map (·.1)
  (List.range (max d.level 1 + 1)).flatMap fun level =>
    let items := items.filter (levelOk d · level)
    if items.isEmpty then [] else
    let sh := shared d level
    if sh.fine then items.flatMap fun it =>
      scanItem d rules first sh ((false, .zero) :: if it.kind = .shield then [] else sh.enchants) it
    else [none]

/-! ## Nothing is left out -/

/-- `p` stands for the item, enchant, modifier and faction of `w`: with its jewels, it brings at least as much as `w` for every rule. -/
structure Covers (d : Site) (rules : Vector Rule K) (w : Worn) (it : Item) (p : Cand K) : Prop where
  family : p.family = some it.family
  sockets : w.jewels.length ≤ p.sockets
  rows : ∀ i : Fin K, rules[i].value (slotTenths d w 1) ≤ p.row[i] + (w.jewels.map fun j => rules[i].jewel (jewelTenths d j)).sum
  size : ∀ s, -262144 ≤ slotTenths d w 1 s ∧ slotTenths d w 1 s ≤ 262144

theorem gives_spec {d : Site} {it : Item} {w : Worn} {g : Stat} (h : g ∈ atlanteanGives d it w 1) :
    g ∈ gifts d ∧ w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean) := by
  unfold atlanteanGives at h
  split at h
  · next h' =>
    refine ⟨?_, h'⟩
    simp only [Option.mem_def, Option.some.injEq] at h
    unfold gifts
    match hf : d.missingOrder.find? fun s => fsum (beforeEnchant d it w 1 s) +ᶠ enchantPart d w s = 0 with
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
      ∀ e ∈ (shared d level).enchants, e.2.small = true ∧ e.2.common = true := by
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
  · exact Part.small_of (h4 _ (List.mem_map_of_mem hg)) s

theorem scanItem_spec {d : Site} {rules : Vector Rule K} {first : First K} (hp : ∀ i : Fin K, 0 ≤ first.price[i])
    (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) {it : Item} {w : Worn} (hi : d.items[w.item]? = some it)
    {enchants : List (Bool × Part)} (fine : (shared d w.level).fine = true) (hec : ∀ e ∈ enchants, e.2.common = true)
    (hes : ∀ s, Within 2048 (enchantPart d w s))
    (he : ((enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)) ∈ enchants)
    (hm : ∀ m ∈ w.modifier, m ∈ it.modifiers) (hf : ∀ f ∈ w.faction, f ∈ it.factions)
    (one : w.modifier.isSome → w.faction.isSome → w.modifier = some d.atlantean)
    (hs : w.jewels.length ≤ it.sockets + if w.modifier = some d.gilded then 1 else 0)
    (hj : ∀ j ∈ w.jewels, ∀ s, -4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096)
    (ok : none ∉ scanItem d rules first (shared d w.level) enchants it) :
    ∃ p, Covers d rules w it p ∧ (first.top (groupOf it) - first.slack ≤ p.worth first.price first.socket →
      some (groupOf it, p) ∈ scanItem d rules first (shared d w.level) enchants it) := by
  obtain ⟨x, hx, hxa, hxs, hxp⟩ := extra_there h1 h2 hm hf one (imbuedStat d (itemStat d it w.level 1) w.level)
    (gives := atlanteanGives d it w 1) fun g hg => gives_spec hg
  have hv : (fun s : Stat => (Vector.ofFn (itemStat d it w.level 1))[s]) = itemStat d it w.level 1 := by funext s; simp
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
  generalize hbase : Part.of (itemStat d it w.level 1) = base at *
  generalize he0 : Part.of (enchantPart d w) = e at *
  have parts : ∀ s : Stat, ((base.add x.part).add e).lo[s] = ((([itemStat d it w.level 1 s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level 1) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w 1) s)).map lowOf).sum ∧ ((base.add x.part).add e).n[s] =
      ((([itemStat d it w.level 1 s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level 1) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w 1) s)).map someOf).sum := fun s => by
    have := hxp s
    rw [Part.add_lo, Part.add_n, Part.add_lo, Part.add_n, this.1, this.2, ← hbase, ← he0, Part.of_lo, Part.of_n, Part.of_lo, Part.of_n]
    unfold afterJewels
    simp only [List.map_cons, List.sum_cons, List.tail_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil]
    omega
  have within : ∀ s, ∀ y ∈ [itemStat d it w.level 1 s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level 1) w.level s else 0]
      ++ afterJewels d w (atlanteanGives d it w 1) s, Within 2048 y := fun s y hy => by
    simp only [afterJewels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl
    · rw [← hbase] at sb; exact Part.small_of sb s
    · split
      · exact Part.small_of si s
      · exact zero
    · exact hes s
    · match hg : atlanteanGives d it w 1 with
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
  have slot : ∀ s, slotTenths d w 1 s = tenthsOf (fsum ([itemStat d it w.level 1 s, if w.modifier = some d.imbued then imbuedStat d (itemStat d it w.level 1) w.level s else 0]
      ++ (w.jewels.map (jewelTenths d)).map (fun k => shown (k s)) ++ afterJewels d w (atlanteanGives d it w 1) s)) := fun s => by
    simp only [slotTenths, hi, beforeEnchant, List.map_map, Function.comp_def]
  have few : (w.jewels.map (jewelTenths d)).length ≤ 9 := by rw [List.length_map]; split at hs <;> omega
  have bounded : ∀ k ∈ w.jewels.map (jewelTenths d), ∀ s, -4096 ≤ k s ∧ k s ≤ 4096 := fun k hk s => by
    obtain ⟨j, h, rfl⟩ := List.mem_map.mp hk
    exact hj j h s
  refine ⟨⟨some it.family, it.sockets + x.sockets, pieceRow rules ((base.add x.part).add e)⟩, ⟨rfl, by simpa [hxs] using hs, fun i => ?_, fun s => ?_⟩, fun worth => ?_⟩
  · have := slot_covered rules[i] within bounded (fun s => by simp [afterJewels]) few (fun s => (parts s).1) (fun s => (parts s).2)
    rw [funext slot]
    simpa [pieceRow, Function.comp_def] using this
  · have := slot_bounds (ks := (w.jewels.map (jewelTenths d)).map (· s)) (within s) (by simpa using fun j h => hj j h s) (by simp [afterJewels]) (by simpa using few)
    rw [slot s]
    simp only [List.map_map, Function.comp_def] at this ⊢
    exact this.2.2.2
  · refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
    have bound := quick rules hp (base.add x.part) e (hec _ he)
    have := le_most (List.mem_map_of_mem (f := fun e : Bool × Part => (enchantWorth rules first.price e.2, e)) he)
    dsimp only at this
    have near : ¬ restWorth rules first.price (base.add x.part) + most (enchants.map fun e => (enchantWorth rules first.price e.2, e))
        + unit * (first.socket * ((it.sockets + x.sockets : Nat) : Int)) < unit * (first.top (groupOf it) - first.slack) := by
      unfold Cand.worth at worth
      dsimp only at worth
      have := Int.mul_le_mul_of_nonneg_left worth (show 0 ≤ unit by decide)
      rw [Int.mul_add] at this
      omega
    rw [ite_eq_right near]
    refine List.mem_filterMap.mpr ⟨_, he, ?_⟩
    have hat : ¬ (x.atlantean && (enchantOf d w).any (·.removesAtlantean)) = true := by
      simp only [Bool.and_eq_true, not_and]; exact hxa
    rw [ite_eq_right hat, ite_eq_left worth]

theorem levelOk_iff {d : Site} {it : Item} {level : Nat} : levelOk d it level = true ↔ LevelOk d it level := by
  simp [levelOk, LevelOk, and_assoc]

theorem level_le {d : Site} {it : Item} {level : Nat} (h : LevelOk d it level) : level < max d.level 1 + 1 := by
  unfold LevelOk topLevel at h
  rcases h with ⟨h1, h2 | ⟨-, -, h2⟩⟩
  · omega
  · have : (if 10 ≤ d.level then d.level / 10 * 10 else 1) ≤ max d.level 1 := by split <;> omega
    omega

/-- For every piece that can be worn, `scan` has one that covers it, unless it is too far from the best ones. -/
theorem scan_spec {d : Site} {a : Ask} {rules : Vector Rule K} {first : First K} (hp : ∀ i : Fin K, 0 ≤ first.price[i])
    (h1 : d.imbued ≠ d.atlantean) (h2 : d.gilded ≠ d.atlantean) (ok : none ∉ scan d a rules first)
    (hj : ∀ j, JewelOk d a j → ∀ s, -4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096)
    {w : Worn} {kind : Kind} (hw : WornOk d a kind w) (shield : kind = .shield → a.shields = true) :
    ∃ it p, d.items[w.item]? = some it ∧ it.kind = kind ∧ Covers d rules w it p ∧
      (first.top (groupOf it) - first.slack ≤ p.worth first.price first.socket → some (groupOf it, p) ∈ scan d a rules first) := by
  obtain ⟨it, hi, hit⟩ := hw.item
  have hi : d.items[w.item]? = some it := hi
  let items := (d.items.toList.zipIdx.filter fun x => x.1.gear = .normal && !a.ban.contains x.2 && (x.1.kind ≠ .shield || a.shields)).map (·.1)
  have mem : it ∈ items.filter (levelOk d · w.level) := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(it, w.item), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, levelOk_iff.mpr hit.level⟩
    · rw [List.mk_mem_zipIdx_iff_getElem?]; simpa using hi
    · have := hit.kind
      have := hit.allowed
      simp only [hit.gear, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, true_and, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      refine ⟨this, ?_⟩
      by_cases h : it.kind = .shield
      · exact .inr (shield (by rw [← hit.kind, h]))
      · exact .inl h
  have scan_eq : scan d a rules first = (List.range (max d.level 1 + 1)).flatMap fun level =>
    if (items.filter (levelOk d · level)).isEmpty then [] else
    if (shared d level).fine then (items.filter (levelOk d · level)).flatMap fun it =>
      scanItem d rules first (shared d level) ((false, .zero) :: if it.kind = .shield then [] else (shared d level).enchants) it
    else [none] := rfl
  have level := List.mem_range.mpr (level_le hit.level)
  have there : ¬ (items.filter (levelOk d · w.level)).isEmpty = true := fun h => by
    rw [List.isEmpty_iff.mp h] at mem; simp at mem
  have fine : (shared d w.level).fine = true := by
    by_cases h : (shared d w.level).fine = true
    · exact h
    · refine absurd ?_ ok
      rw [scan_eq]
      refine List.mem_flatMap.mpr ⟨w.level, level, ?_⟩
      rw [ite_eq_right there, ite_eq_right h]; simp
  have sub (y) (hy : y ∈ scanItem d rules first (shared d w.level) ((false, .zero) :: if it.kind = .shield then [] else (shared d w.level).enchants) it) :
      y ∈ scan d a rules first := by
    rw [scan_eq]
    refine List.mem_flatMap.mpr ⟨w.level, level, ?_⟩
    rw [ite_eq_right there, ite_eq_left fine]
    exact List.mem_flatMap.mpr ⟨it, mem, hy⟩
  obtain ⟨-, -, -, fe⟩ := extras_small fine
  have none_part : enchantOf d w = none → Part.of (enchantPart d w) = .zero := fun h => Part.of_zero fun s => by simp [enchantPart, enchantGives, h]
  have he : ((enchantOf d w).any (·.removesAtlantean), Part.of (enchantPart d w)) ∈
      (false, Part.zero) :: if it.kind = .shield then [] else (shared d w.level).enchants := by
    match h : w.enchant with
    | none =>
      have : enchantOf d w = none := by simp [enchantOf, h]
      rw [none_part this, this]; exact List.mem_cons_self
    | some e =>
      obtain ⟨h3, h4⟩ := hw.enchant e h
      refine List.mem_cons_of_mem _ ?_
      rw [ite_eq_right (by rw [hit.kind]; exact h4)]
      refine List.mem_map.mpr ⟨e, List.mem_range.mpr h3, ?_⟩
      simp only [enchantOf, h, Option.bind_some, Prod.mk.injEq, true_and]
      congr 1; funext s
      simp [enchantStats, enchantPart, enchantOf, h]
  have common : ∀ e ∈ (false, Part.zero) :: if it.kind = .shield then [] else (shared d w.level).enchants, e.2.small = true ∧ e.2.common = true := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Vector.all_eq_true.mpr fun i hi => by simp [Part.zero],
        List.all_eq_true.mpr fun s _ => by rw [Part.zero_lo, Part.zero_n]; simp⟩
    · split at he
      · simp at he
      · exact fe e he
  obtain ⟨p, cover, there⟩ := scanItem_spec hp h1 h2 hi (rules := rules) (first := first) fine (fun e h => (common e h).2)
    (Part.small_of (common _ he).1) he hit.modifier hit.faction hw.one hit.sockets
    (fun j h => hj j (hw.jewels j h)) (fun h => ok (sub _ h))
  exact ⟨it, p, hi, hit.kind, cover, fun h => sub _ (there h)⟩

end BuildProof
