import BuildProof.Fills
import BuildProof.Asks
/-!
# The checker

A certificate has a part for each set of rules. It gives prices for a first step over all pieces, more prices and choices of
jewels, and a tree of cases that closes the builds as a whole. `verify` checks it, and `verify_sound` is the theorem all of
this is for: if `verify` says yes, no allowed build beats the answer.
-/

namespace BuildProof

variable {K : Nat}

/-- What somebody else has worked out for one set of rules. None of it is trusted. -/
structure Piecework (K : Nat) where
  /-- The prices of the first step, and what the best pieces are worth at them. -/
  price : Row K
  chest : Int
  legs : Int
  shield : Int
  accessories : Caps
  /-- How far those are above what is needed. A certificate for another question has the wrong number here, and it is
  better to notice that before going through all pieces. -/
  slack : Int
  /-- All prices that the cases use. -/
  prices : Array (Row K)
  /-- Choices of jewels that can't be enough. -/
  jewels : List (Known K × Gems K)
  tree : Tree

def Piecework.top (c : Piecework K) : Kind → Nat → Int
  | .chest, _ => c.chest
  | .legs, _ => c.legs
  | .shield, _ => c.shield
  | .accessory, key => c.accessories.get key

def Piecework.room (c : Piecework K) (shields : Bool) (need : Int) : Int :=
  max 0 (c.chest + c.legs + (if shields then c.shield else 0) + c.accessories.total 3 - need)

/-- An empty slot. -/
def nothing : Make K := ⟨.chest, 0, 0, none, none, none, 0, none, 0, .zero, [], none⟩

/-- An open slot for so many pieces of a kind. The first one of `pieces` stands for nothing. -/
def openSlot (pieces : Array (Make K)) (count : Nat) (kind : Kind) : Slot := ⟨count, (Array.range pieces.size).filter fun i => i = 0 || pieces[i]?.any (·.kind = kind), [], []⟩

/-- The builds as a whole. -/
def start (shields : Bool) (pieces : Array (Make K)) : Case K :=
  ⟨.zero, [], [openSlot pieces 1 .chest, openSlot pieces 1 .legs] ++ (if shields then [openSlot pieces 1 .shield] else []) ++ [openSlot pieces 3 .accessory], []⟩

/-! ## The jewels at the prices of the first step -/

/-- This is for something that is impossible, where the prices can be too large for `worst`. -/
def never : Int := -(2 ^ 80)

/-- The jewels, and what they are worth. -/
def valued (order : List Stat) (rules : Vector Rule K) (price : Row K) (jewels : List (Jewel × Vector Int 12)) : List (Int × Stone K) :=
  jewels.map fun x => let r := jewelRow rules x.2; (price.worth r, ⟨x.1, x.2, r, bits (fun s => x.2[s] ≠ 0) order⟩)

/-- What the best one with each set of stats is worth. -/
def bestOf (n : Nat) (none_ : Int) (l : List (Int × Stone K)) : Array Int := l.foldl (fun t x => t.modify x.2.has (max x.1)) (Array.replicate (2 ^ n) none_)

/-- The same for at least these stats, by the stat that they must not have. -/
def tablesOf (order : List Stat) (none_ : Int) (top : Array Int) : List (Option Stat × Array Int) :=
  (none :: order.map some).map fun s => (s, atLeast order.length top none_ (bits (some · = s) order))
def tableFor (order : List Stat) (none_ : Int) (top : Array Int) (tables : List (Option Stat × Array Int)) (avoid : Option Stat) : Array Int :=
  match tables.find? (·.1 = avoid) with
  | some t => t.2
  | none => atLeast order.length top none_ (bits (some · = avoid) order)

/-- What the jewels of a piece are worth at most. -/
def jewelsWorth (order : List Stat) (none_ : Int) (top : Array Int) (tables : List (Option Stat × Array Int)) (sockets : Nat) (needs : List Stat) (avoid : Option Stat) : Int :=
  Want.worth none_ sockets (ways (2 ^ order.length) sockets (bits (· ∈ needs) order)) (tableFor order none_ top tables avoid)

/-- How much a jewel has to be worth to be part of a build that is good enough: the negative of this, for each set of stats. `near`: what the pieces
ask of their jewels, and what they are worth without them, compared to the best. The other jewels are the best ones that fit. -/
def chances (order : List Stat) (none_ : Int) (top : Array Int) (slack : Int) (near : List (Want × Int)) : Array Int :=
  let size := 2 ^ order.length
  let kinds := (once (near.map (·.1)).toArray).toList.map fun w =>
    (w, atLeast order.length top none_ w.avoid, near.foldl (fun s x => if x.1 = w then max s x.2 else s) none_)
  (Array.range size).map fun h => kinds.foldl (fun s x => if x.1.sockets = 0 || h &&& x.1.avoid ≠ 0 then s else
    max s (x.2.2 + slack + Want.worth none_ (x.1.sockets - 1) (ways size (x.1.sockets - 1) (x.1.needs - (x.1.needs &&& h))) x.2.1)) none_

/-! ## The check -/

/-- Can this item be part of a build? -/
def allowed (a : Ask) (i : Nat) (it : Item) : Bool := (it.gear = .normal || a.classGear) && !a.ban.contains i && (it.kind ≠ .shield || a.shields) &&
  (abilityOf it).all fun x => !clash a.magics a.styles [x]

/-- The pieces by kind, after the one that stands for an empty slot. -/
def numbered (left : List (Make K)) : Array (Make K) := (nothing :: [Kind.chest, .legs, .shield, .accessory].flatMap fun k => left.filter (·.kind = k)).toArray

def verifyPart (d : Site) (a : Ask) (rules : Vector Rule K) (c : Piecework K) : Bool :=
  let need : Row K := rules.map (·.need)
  let order := d.missingOrder
  let jewels := allJewels d a
  let all := valued order rules c.price jewels
  let slack := c.room a.shields (c.price.worth need)
  let even := Vector.ofFn fun s : Stat => jewels.all fun x => x.2[s] % 5 = 0
  -- the first step
  let top := bestOf order.length never all
  let first : First K := ⟨c.price, max 0 (most all), jewelsWorth order never top (tablesOf order never top), c.top, slack⟩
  let found := scan d (allowed a) (fun s => even[s]) rules first
  let makes := found.filterMap id
  -- what is left of the jewels and the pieces
  let chance := chances order never top slack (makes.map fun m => (m.want order, c.price.worth m.row - c.top m.kind m.key))
  let stones := (all.filter fun x => 0 ≤ x.1 + chance.getD x.2.has 0).map (·.2)
  let there := bestOf order.length worst (stones.map (0, ·))
  let tables := tablesOf order worst there
  let pieces := numbered (makes.filter fun m => m.needs.isEmpty || 0 ≤ jewelsWorth order worst there tables m.sockets m.needs m.avoid)
  let W := (⟨d, rules, stones, a.magics, a.styles⟩ : Setup K).world need pieces
  d.imbued ≠ d.atlantean && d.gilded ≠ d.atlantean && (List.finRange K).all (fun i => 0 ≤ c.price[i]) &&
    jewels.all (fun x => jewelSmall x.2 && order.all fun s => 0 ≤ x.2[s]) &&
    found.all (·.isSome) && makes.all (fun m => c.price.worth m.row + first.jewels m.sockets m.needs m.avoid ≤ c.top m.kind m.key) &&
    0 ≤ c.chest && 0 ≤ c.legs && 0 ≤ c.shield && 0 ≤ c.accessories.m3 && c.accessories.fine &&
    c.prices.all (fun p => (List.finRange K).all fun i => 0 ≤ p[i]) &&
    c.jewels.all (fun x => checkGems W x.2 x.1.base x.1.free W.gems) &&
    check W (c.prices.map fun p => Thunk.mk fun _ => W.lane p) (c.jewels.map (·.1)).toArray c.tree .all (.case (start a.shields pieces))

def ruleVector (l : List Rule) : Vector Rule l.length := ⟨l.toArray, by simp⟩

/-- A part for each set of rules. -/
def Parts : List (List Rule) → Type
  | [] => Unit
  | r :: l => Piecework r.length × Parts l

def verifyParts (d : Site) (a : Ask) : (sets : List (List Rule)) → Parts sets → Bool
  | [], _ => true
  | r :: l, (c, cs) => c.room a.shields (c.price.worth ((ruleVector r).map (·.need))) = c.slack && verifyPart d a (ruleVector r) c && verifyParts d a l cs

structure Certificate (d : Site) (a : Ask) (top : Option Rat) where
  /-- Look at builds with more warding or insanity than the site counts by themselves, even where that isn't necessary? -/
  always : Bool
  parts : Parts (ruleSets d a top always)

/-- Checks a certificate. -/
def verify (d : Site) (a : Ask) (top : Option Rat) (c : Certificate d a top) : Bool := rulesOk d a top && verifyParts d a _ c.parts

/-! ## The jewels -/

theorem tableFor_eq (order : List Stat) (none_ : Int) (top : Array Int) (avoid : Option Stat) :
    tableFor order none_ top (tablesOf order none_ top) avoid = atLeast order.length top none_ (bits (some · = avoid) order) := by
  unfold tableFor
  split
  · next t ht =>
    have h1 := List.mem_of_find?_eq_some ht
    have h2 := List.find?_some ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp h1
    have h2 := of_decide_eq_true h2
    dsimp only at h2 ⊢; rw [h2]
  · rfl

theorem bestOf_spec {n : Nat} {none_ : Int} {l : List (Int × Stone K)} : (bestOf n none_ l).size = 2 ^ n ∧
    ∀ x ∈ l, x.2.has < 2 ^ n → x.1 ≤ (bestOf n none_ l).getD x.2.has 0 := by
  have key (l : List (Int × Stone K)) (t : Array Int) (ht : t.size = 2 ^ n) : (l.foldl (fun t x => t.modify x.2.has (max x.1)) t).size = 2 ^ n ∧
      (∀ k < 2 ^ n, t.getD k 0 ≤ (l.foldl (fun t x => t.modify x.2.has (max x.1)) t).getD k 0) ∧
      ∀ x ∈ l, x.2.has < 2 ^ n → x.1 ≤ (l.foldl (fun t x => t.modify x.2.has (max x.1)) t).getD x.2.has 0 := by
    induction l generalizing t with
    | nil => exact ⟨ht, fun _ _ => Int.le_refl _, by simp⟩
    | cons a l ih =>
      obtain ⟨h1, h2, h3⟩ := ih (t.modify a.2.has (max a.1)) (by simpa using ht)
      have get (k : Nat) (hk : k < 2 ^ n) : (t.modify a.2.has (max a.1)).getD k 0 = if a.2.has = k then max a.1 (t.getD k 0) else t.getD k 0 := by
        have hk : k < t.size := by omega
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hk]
        split <;> simp
      refine ⟨h1, fun k hk => Int.le_trans ?_ (h2 k hk), fun x hx hk => ?_⟩
      · rw [get k hk]; split <;> omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · have := h2 _ hk
          rw [get _ hk, ite_eq_left rfl] at this
          simp only [List.foldl_cons]; omega
        · exact h3 x hx hk
  obtain ⟨h1, -, h3⟩ := key l (Array.replicate (2 ^ n) none_) (by simp)
  exact ⟨h1, h3⟩

theorem chances_spec {order : List Stat} {none_ : Int} {top : Array Int} {slack : Int} {near : List (Want × Int)} {w : Want} {v : Int} (h : (w, v) ∈ near)
    (some_ : w.sockets ≠ 0) {k : Nat} (hk : k < 2 ^ order.length) (free : k &&& w.avoid = 0) :
    v + slack + Want.worth none_ (w.sockets - 1) (ways (2 ^ order.length) (w.sockets - 1) (w.needs - (w.needs &&& k))) (atLeast order.length top none_ w.avoid) ≤
      (chances order none_ top slack near).getD k 0 := by
  have most_ (l : List (Want × Int)) (s : Int) : s ≤ l.foldl (fun s x => if x.1 = w then max s x.2 else s) s ∧ ∀ x ∈ l, x.1 = w → x.2 ≤ l.foldl (fun s x => if x.1 = w then max s x.2 else s) s := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (if a.1 = w then max s a.2 else s)
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨Int.le_trans (by split <;> omega) h1, ?_⟩
      rintro x (rfl | hx) e
      · rw [ite_eq_left e] at h1; rw [ite_eq_left e]; omega
      · exact h2 x hx e
  have key {α : Type _} (l : List α) (skip : α → Bool) (f : α → Int) (s : Int) : s ≤ l.foldl (fun s x => if skip x then s else max s (f x)) s ∧
      ∀ x ∈ l, skip x = false → f x ≤ l.foldl (fun s x => if skip x then s else max s (f x)) s := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (if skip a then s else max s (f a))
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨Int.le_trans (by split <;> omega) h1, ?_⟩
      rintro x (rfl | hx) e
      · have e' : ¬ skip x = true := by rw [e]; exact Bool.false_ne_true
        rw [ite_eq_right e'] at h1; rw [ite_eq_right e']; omega
      · exact h2 x hx e
  have there := once_spec (l := (near.map (·.1)).toArray) (x := w) (by simpa using ⟨v, h⟩)
  have mem : w ∈ (once (near.map (·.1)).toArray).toList := by simpa using Array.mem_of_getElem? there
  have := (key ((once (near.map (·.1)).toArray).toList.map fun w => (w, atLeast order.length top none_ w.avoid, near.foldl (fun s x => if x.1 = w then max s x.2 else s) none_))
    (fun x => decide (x.1.sockets = 0) || decide (k &&& x.1.avoid ≠ 0))
    (fun x => x.2.2 + slack + Want.worth none_ (x.1.sockets - 1) (ways (2 ^ order.length) (x.1.sockets - 1) (x.1.needs - (x.1.needs &&& k))) x.2.1) none_).2 _
    (List.mem_map_of_mem mem) (by simp [some_, free])
  have h2 := (most_ near none_).2 _ h rfl
  unfold chances
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hk, ite_true, Option.map_some, Option.getD_some]
  refine Int.le_trans ?_ this
  dsimp only at h2 ⊢; omega

/-! ## A build as a choice -/

theorem numbered_spec {left : List (Make K)} {m : Make K} (h : m ∈ left) : ∃ i, i ≠ 0 ∧ (numbered left)[i]? = some m := by
  have : m ∈ [Kind.chest, .legs, .shield, .accessory].flatMap fun k => left.filter (·.kind = k) :=
    List.mem_flatMap.mpr ⟨m.kind, by cases m.kind <;> simp, List.mem_filter.mpr ⟨h, by simp⟩⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem this
  exact ⟨j + 1, by omega, by simpa [numbered] using hj⟩

theorem open_place {pieces : Array (Make K)} {i : Nat} {m : Make K} (h : pieces[i]? = some m) (n : Nat) {kind : Kind} (hk : i = 0 ∨ m.kind = kind) :
    ∃ q, q < (openSlot pieces n kind).ids.size ∧ (openSlot pieces n kind).at q = i := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  have : i ∈ (openSlot pieces n kind).ids := by
    simp only [openSlot, Array.mem_filter, Array.mem_range]
    refine ⟨lt, ?_⟩
    rw [h]
    rcases hk with hk | hk <;> simp [hk]
  obtain ⟨q, hq, e⟩ := Array.getElem_of_mem this
  exact ⟨q, hq, by simp [Slot.at, Array.getD_eq_getD_getElem?, hq, e]⟩

theorem start_good (shields : Bool) (pieces : Array (Make K)) : (start shields pieces).Good := by
  have one (n : Nat) (hn : 0 < n) (kind : Kind) : (openSlot pieces n kind).Good := by
    refine ⟨hn, ?_, by simp [openSlot], by simp [openSlot]⟩
    simp only [openSlot, Array.toList_filter]
    exact List.filter_sublist.nodup (by simpa using List.nodup_range)
  intro s hs
  simp only [start, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ((rfl | rfl) | hs) | rfl
  · exact one _ (by omega) _
  · exact one _ (by omega) _
  · split at hs
    · rw [List.mem_singleton.mp hs]; exact one _ (by omega) _
    · cases hs
  · exact one _ (by omega) _

/-- A number for each slot, 0 if it is empty. -/
def orZero (f : Worn → Int) (o : Option Worn) : Int := (o.map f).getD 0

theorem sum_options (l : List (Option Worn)) (f : Worn → Int) : ((l.filterMap id).map f).sum = (l.map (orZero f)).sum := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [orZero, ih]

/-- The key of what is in a slot. -/
def keyIn (d : Site) (o : Option Worn) : Nat := ((o.bind fun w => d.items[w.item]?).map keyOf).getD 0

theorem keys_differ {d : Site} {v w : Worn} (h : Together d v w) (hv : (d.items[v.item]?).isSome) (hw : (d.items[w.item]?).isSome) : keyIn d (some v) = keyIn d (some w) → keyIn d (some v) = 0 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨h1, h2⟩ := h
  simp only [familyOf, subOf, hx, hy, Option.map_some, Option.getD_some, ne_eq, Option.some.injEq] at h1 h2
  simp only [keyIn, hx, hy, Option.bind_some, Option.map_some, Option.getD_some, keyOf]
  by_cases ex : x.kind = .accessory <;> by_cases ey : y.kind = .accessory <;> simp only [ex, ey, ite_true, ite_false] <;>
    cases hs : x.sub <;> cases ht : y.sub <;> simp_all

theorem slots_le (d : Site) (cls : String) : (abilitySlots d cls).1 + (abilitySlots d cls).2 ≤ 2 := by
  unfold abilitySlots
  split
  · split
    · decide
    · split
      · decide
      · dsimp only; split <;> split <;> decide
  · decide

theorem value_sum (r : Rule) (l : List Worn) (f : Worn → Stat → Int) :
    r.value (fun s => (l.map fun w => f w s).sum) = (l.map fun w => r.value (f w)).sum := by
  unfold Rule.value
  induction l with
  | nil => simp; induction r.terms with
    | nil => rfl
    | cons x l ih => simp [ih]
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    induction r.terms with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, Int.mul_add] at *; omega

/-- What is brought by what is in a slot. -/
def rowIn (d : Site) (rules : Vector Rule K) (o : Option Worn) : Row K := (o.map (slotRow d rules)).getD .zero

theorem rows_sum (d : Site) (rules : Vector Rule K) (b : Build) (i : Fin K) : (b.worn.map fun w => (slotRow d rules w)[i]).sum =
    (rowIn d rules b.acc1)[i] + (rowIn d rules b.acc2)[i] + (rowIn d rules b.acc3)[i] + (rowIn d rules b.chest)[i] + (rowIn d rules b.legs)[i] + (rowIn d rules b.shield)[i] := by
  have one (o : Option Worn) : orZero (fun w => (slotRow d rules w)[i]) o = (rowIn d rules o)[i] := by
    cases o with
    | none => simp only [orZero, rowIn, Option.map_none, Option.getD_none]; exact (Row.zero_get i).symm
    | some w => rfl
  unfold Build.worn
  rw [sum_options]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one]; omega

theorem stones_sum (p : Row K) (l : List (Stone K)) : (l.map fun x => p.worth x.row).sum = p.worth (Row.sum (l.map (·.row))) := by
  rw [worth_sum, List.map_map]; rfl

theorem world_key (S : Setup K) (need : Row K) {pieces : Array (Make K)} {i : Nat} {m : Make K} (h : pieces[i]? = some m) : (S.world need pieces).key i = m.key := by
  simp [World.key, Setup.world, Array.getD_eq_getD_getElem?, h]

/-! ## The theorem -/

/-- What the first step shows about a piece that is worn. -/
structure Placed (S : Setup K) (pieces : Array (Make K)) (price : Row K) (top : Int) (slack : Int) (kind : Kind) (it : Item) (r : Row K) : Prop where
  worth : price.worth r ≤ top
  near : top - price.worth r ≤ slack → ∃ i m, pieces[i]? = some m ∧ m.kind = kind ∧ m.key = keyOf it ∧ m.ability = abilityOf it ∧ S.Holds pieces i r

/-- What one accepted part shows: an allowed build misses one of its rules. -/
theorem verifyPart_sound {d : Site} {a : Ask} {rules : Vector Rule K} {c : Piecework K} (h : verifyPart d a rules c = true) {b : Build} (legal : Legal d a b) :
    (∀ w ∈ b.worn, ∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
    ¬ ∀ i : Fin K, rules[i].need ≤ (b.worn.map fun w => (slotRow d rules w)[i]).sum := by
  unfold verifyPart at h
  dsimp only at h
  generalize hneed : rules.map (·.need) = need at *
  generalize hall : valued d.missingOrder rules c.price (allJewels d a) = all at h
  generalize hso : max 0 (most all) = socket at h
  generalize hslack : c.room a.shields (c.price.worth need) = slack at h
  have hev : (fun s : Stat => (Vector.ofFn fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0))[s]) = fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0) := by
    funext s; simp
  rw [hev] at h
  generalize heven : (fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0)) = even at h
  generalize htop : bestOf d.missingOrder.length never all = top at h
  generalize hfound : scan d (allowed a) even rules ⟨c.price, socket, jewelsWorth d.missingOrder never top (tablesOf d.missingOrder never top), c.top, slack⟩ = found at h
  generalize hmakes : found.filterMap id = makes at h
  generalize hchance : chances d.missingOrder never top slack (makes.map fun m => (m.want d.missingOrder, c.price.worth m.row - c.top m.kind m.key)) = chance at h
  generalize hst : (all.filter fun x => 0 ≤ x.1 + chance.getD x.2.has 0).map (·.2) = stones at h
  generalize hthere : bestOf d.missingOrder.length worst (stones.map (0, ·)) = there at h
  generalize hpieces : numbered (makes.filter fun m => m.needs.isEmpty || 0 ≤ jewelsWorth d.missingOrder worst there (tablesOf d.missingOrder worst there) m.sockets m.needs m.avoid) = pieces at h
  generalize hS : (⟨d, rules, stones, a.magics, a.styles⟩ : Setup K) = S at h
  have hstones : S.stones = stones := by rw [← hS]
  have hsite : S.site = d := by rw [← hS]
  have hrules : S.rules = rules := by rw [← hS]
  have horder : S.order = d.missingOrder := by rw [← hS]; rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, h7⟩, h8⟩, h9⟩ := h
  have hp : ∀ i : Fin K, 0 ≤ c.price[i] := fun i => h3 i (List.mem_finRange i)
  have slack0 : 0 ≤ slack := by rw [← hslack]; unfold Piecework.room; omega
  -- the jewels
  have stone (j : Jewel) (hj : JewelOk d a j) : (c.price.worth (jewelRow rules (.ofFn (jewelTenths d j))), (⟨j, .ofFn (jewelTenths d j), jewelRow rules (.ofFn (jewelTenths d j)),
      bits (fun s => (Vector.ofFn (jewelTenths d j) : Vector Int 12)[s] ≠ 0) d.missingOrder⟩ : Stone K)) ∈ all := by
    rw [← hall]
    exact List.mem_map.mpr ⟨_, jewel_there hj, rfl⟩
  have facts : ∀ x ∈ all, x.1 = c.price.worth x.2.row ∧ x.2.stats = .ofFn (jewelTenths d x.2.jewel) ∧ x.2.row = jewelRow rules x.2.stats ∧
      x.2.has = bits (fun s => x.2.stats[s] ≠ 0) d.missingOrder := fun x hx => by
    rw [← hall] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, jewel_eq hz, rfl, rfl⟩
  have small : ∀ j, JewelOk d a j → ∀ s, (-4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096) ∧ (even s = true → jewelTenths d j s % 5 = 0) ∧
      (s ∈ d.missingOrder → 0 ≤ jewelTenths d j s) := fun j hj s => by
    have there := jewel_there hj
    obtain ⟨h9, h10⟩ := h4 _ there
    refine ⟨jewelSmall_spec h9 s, fun e => ?_, fun hs => by simpa using h10 s hs⟩
    rw [← heven] at e
    simpa using List.all_eq_true.mp e _ there
  have kept : ∀ x ∈ stones, (c.price.worth x.row, x) ∈ all := fun x hx => by
    rw [← hst] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy := (List.mem_filter.mp hy).1
    rw [← (facts y hy).1]; exact hy
  have right : S.Right := by
    intro x hx
    rw [hstones] at hx
    rw [hsite, hrules, horder]
    exact (facts _ (kept x hx)).2
  obtain ⟨topSize, topLe⟩ := bestOf_spec (n := d.missingOrder.length) (none_ := never) (l := all)
  rw [htop] at topSize topLe
  -- what jewels are worth at most
  have jewels_le {l : List (Stone K)} {avoid : Option Stat} {n needs : Nat} (hl : ∀ x ∈ l, (c.price.worth x.row, x) ∈ all ∧ x.lacks avoid = true) (len : l.length ≤ n)
      (cover : Covered (·.has) l needs) (lt : needs < 2 ^ d.missingOrder.length) : (l.map fun x => c.price.worth x.row).sum ≤
        Want.worth never n (ways (2 ^ d.missingOrder.length) n needs) (atLeast d.missingOrder.length top never (bits (some · = avoid) d.missingOrder)) :=
    want_worth topSize never (fun x hx => by
      obtain ⟨h1, h2⟩ := hl x hx
      have e := (facts _ h1).2.2.2
      have lt : x.has < 2 ^ d.missingOrder.length := by rw [e]; exact bits_lt ..
      exact ⟨lt, lacks_has e h2, topLe _ h1 lt⟩) len cover lt
  have socket_le : ∀ x ∈ all, x.1 ≤ socket := fun x hx => by have := le_most hx; omega
  obtain ⟨kit, hkit⟩ := legal.kit
  have lens := slots_le d (classOf d kit.points)
  have able (w) (hw : w ∈ b.worn) (it) (hi : d.items[w.item]? = some it) : ∀ n ∈ abilityOf it, Able kit.magics kit.styles n := by
    intro n hn
    obtain ⟨⟨s1, s2, s3, s4⟩, -⟩ := hkit.suits w hw it hi
    unfold abilityOf at hn
    dsimp only at hn
    split at hn
    · simp at hn
    · simp only [Option.mem_def, Option.some.injEq] at hn
      subst hn
      exact ⟨fun h => s1 (by simp at h; exact h.1) (by simp at h; exact h.2), s2, fun h => s3 (by simp at h; exact h.1) (by simp at h; exact h.2), s4⟩
  have two : kit.magics.length + kit.styles.length ≤ 2 := by have := hkit.magics; have := hkit.styles; omega
  -- a piece for every slot of the build
  have piece (w) (hw : w ∈ b.worn) (kind : Kind) (ok : WornOk d a kind w) (shield : kind = .shield → a.shields = true) :
      (∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
      ∃ it, d.items[w.item]? = some it ∧ it.kind = kind ∧ Placed S pieces c.price (c.top kind (keyOf it)) slack kind it (slotRow d rules w) := by
    obtain ⟨it, m, hi, hkind, cover, there_⟩ := scan_spec (rules := rules) (even := even) (allowed := allowed a)
      (first := ⟨c.price, socket, jewelsWorth d.missingOrder never top (tablesOf d.missingOrder never top), c.top, slack⟩) hp h1 h2
      (fun hn => by rw [hfound] at hn; simpa using h5 _ hn) small ok (fun it hi => by
        obtain ⟨it', hi', hit⟩ := ok.item
        have e : some it' = some it := hi'.symm.trans hi
        cases e
        simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        refine ⟨⟨⟨hit.gear, hit.allowed⟩, ?_⟩, ?_⟩
        · by_cases h : it.kind = .shield
          · exact .inr (shield (by rw [← hit.kind, h]))
          · exact .inl h
        · match hab : abilityOf it with
          | none => rfl
          | some n =>
            simp only [Option.all_some, Bool.not_eq_true']
            match hc : clash a.magics a.styles [n] with
            | false => rfl
            | true => exact (clash_spec hc two hkit.ownMagics hkit.ownStyles fun x hx => by
                rw [List.mem_singleton.mp hx]; exact able w hw it hi n hab).elim)
    rw [hfound] at there_
    refine ⟨cover.size, it, hi, hkind, ?_⟩
    let l : List (Stone K) := w.jewels.map fun j => ⟨j, .ofFn (jewelTenths d j), jewelRow rules (.ofFn (jewelTenths d j)),
      bits (fun s => (Vector.ofFn (jewelTenths d j) : Vector Int 12)[s] ≠ 0) d.missingOrder⟩
    have hrow (i : Fin K) : (slotRow d rules w)[i] ≤ m.row[i] + (l.map (·.row[i])).sum := by
      have := cover.rows i
      simpa [l, List.map_map, Function.comp_def] using this
    have hl : ∀ x ∈ l, (c.price.worth x.row, x) ∈ all ∧ x.lacks m.avoid = true := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      refine ⟨stone j (ok.jewels j hj), ?_⟩
      unfold Stone.lacks
      match ha : m.avoid with
      | none => rfl
      | some s => simpa using cover.asks.2 s ha _ (List.mem_map_of_mem hj)
    have len : l.length ≤ m.sockets := by simpa [l] using cover.sockets
    have needs : ∀ s ∈ m.needs, ∃ x ∈ l, x.stats[s] ≠ 0 := fun s hs => by
      obtain ⟨k, hk, h0⟩ := cover.asks.1 s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      exact ⟨_, List.mem_map_of_mem hj, by simpa using h0⟩
    have covers := covered_has (fun x hx => (facts _ (hl x hx).1).2.2.2) needs
    have total : c.price.worth (slotRow d rules w) ≤ c.price.worth m.row + (l.map fun x => c.price.worth x.row).sum := by
      rw [stones_sum, ← worth_add]
      refine worth_mono hp fun i => ?_
      rw [Row.add_get, sum_get, List.map_map]; exact hrow i
    have most1 := jewels_le hl len covers (bits_lt ..)
    have most2 := sum_le (l := l) (f := fun x => c.price.worth x.row) (g := fun _ => socket) fun x hx => socket_le _ (hl x hx).1
    rw [sum_const] at most2
    have most3 : socket * l.length ≤ socket * m.sockets := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have worth_ : jewelsWorth d.missingOrder never top (tablesOf d.missingOrder never top) m.sockets m.needs m.avoid =
        Want.worth never m.sockets (ways (2 ^ d.missingOrder.length) m.sockets (bits (· ∈ m.needs) d.missingOrder)) (atLeast d.missingOrder.length top never (bits (some · = m.avoid) d.missingOrder)) := by
      unfold jewelsWorth; rw [tableFor_eq]
    unfold Close at there_
    dsimp only at there_
    rw [cover.kind, cover.key, hkind] at there_
    by_cases close : c.top kind (keyOf it) - slack ≤ c.price.worth (slotRow d rules w)
    case neg => exact ⟨by omega, fun h => absurd (by omega) close⟩
    have found_ : m ∈ makes := by
      rw [← hmakes]
      exact List.mem_filterMap.mpr ⟨_, there_ ⟨by omega, by rw [worth_]; omega⟩, rfl⟩
    have htop := h6 _ found_
    rw [worth_, cover.kind, cover.key, hkind] at htop
    refine ⟨by omega, fun _ => ?_⟩
    have inside : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks m.avoid = true := fun x hx => by
      refine ⟨?_, (hl x hx).2⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      have e := (facts _ (hl x hx).1).2.2.2
      have lt : x.has < 2 ^ d.missingOrder.length := by rw [e]; exact bits_lt ..
      have rest := jewels_le (l := l.eraseIdx j) (n := m.sockets - 1) (fun y hy => hl y (List.mem_of_mem_eraseIdx hy)) (by rw [List.length_eraseIdx, ite_eq_left hlt]; omega)
        (covered_less hj covers) (by have := bits_lt (· ∈ m.needs) d.missingOrder; omega)
      have ch := chances_spec (order := d.missingOrder) (none_ := never) (top := top) (slack := slack) (List.mem_map_of_mem (f := fun m : Make K => (m.want d.missingOrder, c.price.worth m.row - c.top m.kind m.key)) found_)
        (by dsimp only [Make.want]; omega) lt (lacks_has e (hl x hx).2)
      rw [hchance, cover.kind, cover.key, hkind] at ch
      dsimp only [Make.want] at ch
      rw [sum_eraseIdx (f := fun x : Stone K => c.price.worth x.row) hj] at total
      rw [hstones, ← hst]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨(hl x hx).1, by simp only [decide_eq_true_eq]; omega⟩, rfl⟩
    have possible : (m.needs.isEmpty || decide (0 ≤ jewelsWorth d.missingOrder worst there (tablesOf d.missingOrder worst there) m.sockets m.needs m.avoid)) = true := by
      rw [Bool.or_eq_true]
      refine .inr (decide_eq_true ?_)
      unfold jewelsWorth
      rw [tableFor_eq]
      obtain ⟨s1, s2⟩ := bestOf_spec (n := d.missingOrder.length) (none_ := worst) (l := stones.map (0, ·))
      rw [hthere] at s1 s2
      have := want_worth (g := fun _ : Stone K => 0) s1 worst (fun x hx => by
        have e := (facts _ (hl x hx).1).2.2.2
        have lt : x.has < 2 ^ d.missingOrder.length := by rw [e]; exact bits_lt ..
        exact ⟨lt, lacks_has e (hl x hx).2, s2 (0, x) (List.mem_map_of_mem (hstones ▸ (inside x hx).1)) lt⟩) len covers (bits_lt ..)
      rw [sum_const] at this
      omega
    obtain ⟨i, i0, hi'⟩ := numbered_spec (left := makes.filter fun m => m.needs.isEmpty || 0 ≤ jewelsWorth d.missingOrder worst there (tablesOf d.missingOrder worst there) m.sockets m.needs m.avoid)
      (List.mem_filter.mpr ⟨found_, possible⟩)
    rw [hpieces] at hi'
    refine ⟨i, m, hi', by rw [cover.kind, hkind], cover.key, cover.ability, m, l, hi', ⟨inside, len, hrow⟩, needs, ?_⟩
    rw [ite_eq_right i0, hsite, hrules]
    have : l.map (·.jewel) = w.jewels := by simp [l, List.map_map, Function.comp_def]
    rw [this]; exact cover.same.symm
  -- the same with empty slots, as a place in the list of the slot
  let snd := S.sound right need pieces
  have filled (count : Nat) (kind : Kind) (o : Option Worn) (ho : ∀ w ∈ o, w ∈ b.worn ∧ WornOk d a kind w ∧ (kind = .shield → a.shields = true)) :
      c.price.worth (rowIn d rules o) ≤ c.top kind (keyIn d o) ∧ (c.top kind (keyIn d o) - c.price.worth (rowIn d rules o) ≤ slack →
        ∃ p : Pick K, p.row = rowIn d rules o ∧ p.place < (openSlot pieces count kind).ids.size ∧ snd.holds ((openSlot pieces count kind).at p.place) p.row ∧
          (S.world need pieces).key ((openSlot pieces count kind).at p.place) = keyIn d o ∧
          ∀ m, pieces[(openSlot pieces count kind).at p.place]? = some m → ∀ n ∈ m.ability, Able kit.magics kit.styles n) := by
    have use {i : Nat} {m : Make K} (hi : pieces[i]? = some m) (hk : i = 0 ∨ m.kind = kind) (key : m.key = keyIn d o) (ab : ∀ n ∈ m.ability, Able kit.magics kit.styles n)
        (hold : S.Holds pieces i (rowIn d rules o)) : ∃ p : Pick K, p.row = rowIn d rules o ∧ p.place < (openSlot pieces count kind).ids.size ∧ snd.holds ((openSlot pieces count kind).at p.place) p.row ∧
          (S.world need pieces).key ((openSlot pieces count kind).at p.place) = keyIn d o ∧
          ∀ m, pieces[(openSlot pieces count kind).at p.place]? = some m → ∀ n ∈ m.ability, Able kit.magics kit.styles n := by
      obtain ⟨q, q1, q2⟩ := open_place hi count hk
      refine ⟨⟨q, rowIn d rules o⟩, rfl, q1, ?_, ?_, fun m' hm' => ?_⟩
      · dsimp only; rw [q2]; exact hold
      · dsimp only; rw [q2, world_key S need hi, key]
      · dsimp only at hm'; rw [q2, hi] at hm'; cases hm'; exact ab
    match o with
    | none =>
      have first : pieces[0]? = some nothing := by rw [← hpieces]; simp [numbered]
      refine ⟨?_, fun _ => use first (.inl rfl) rfl (by simp [nothing]) ⟨nothing, [], first, ⟨by simp, by simp, fun i => ?_⟩, by simp [nothing], rfl⟩⟩
      · simp only [rowIn, Option.map_none, Option.getD_none, worth_zero, keyIn, Option.bind_none]
        match kind with
        | .chest => exact t1
        | .legs => exact t2
        | .shield => exact t3
        | .accessory => simpa [Piecework.top, Caps.get] using t4
      · simp [rowIn, nothing]
    | some w =>
      obtain ⟨hw, ok, shield⟩ := ho w rfl
      obtain ⟨-, it, hi, -, worth, near⟩ := piece w hw kind ok shield
      have key : keyIn d (some w) = keyOf it := by simp [keyIn, hi]
      rw [key]
      refine ⟨worth, fun h => ?_⟩
      obtain ⟨i, m, m1, m2, m3, m4, m5⟩ := near h
      exact key ▸ use m1 (.inr m2) (by rw [m3, key]) (fun n hn => able w hw it hi n (m4 ▸ hn)) m5
  have inBuild (o : Option Worn) (ho : o ∈ [b.acc1, b.acc2, b.acc3, b.chest, b.legs, b.shield]) (w) (hw : w ∈ o) : w ∈ b.worn := List.mem_filterMap.mpr ⟨o, ho, hw⟩
  have wornOk : ∀ w ∈ b.worn, ∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true) := fun w hw => by
    simp only [Build.worn, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hw
    obtain ⟨o, rfl | rfl | rfl | rfl | rfl | rfl, hw⟩ := hw
    · exact ⟨_, legal.acc1 w hw, by simp⟩
    · exact ⟨_, legal.acc2 w hw, by simp⟩
    · exact ⟨_, legal.acc3 w hw, by simp⟩
    · exact ⟨_, legal.chest w hw, by simp⟩
    · exact ⟨_, legal.legs w hw, by simp⟩
    · exact ⟨_, (legal.shield w hw).1, fun _ => (legal.shield w hw).2⟩
  refine ⟨fun w hw => ?_, fun meets => ?_⟩
  · obtain ⟨kind, ok, shield⟩ := wornOk w hw
    exact (piece w hw kind ok shield).1
  have need_le (i : Fin K) := meets i
  simp only [rows_sum] at need_le
  obtain ⟨c1, c2⟩ := filled 1 .chest b.chest fun w hw => ⟨inBuild _ (by simp) w hw, legal.chest w hw, by simp⟩
  obtain ⟨l1, l2⟩ := filled 1 .legs b.legs fun w hw => ⟨inBuild _ (by simp) w hw, legal.legs w hw, by simp⟩
  obtain ⟨s1, s2⟩ := filled 1 .shield b.shield fun w hw => ⟨inBuild _ (by simp) w hw, (legal.shield w hw).1, fun _ => (legal.shield w hw).2⟩
  obtain ⟨x1, x2⟩ := filled 3 .accessory b.acc1 fun w hw => ⟨inBuild _ (by simp) w hw, legal.acc1 w hw, by simp⟩
  obtain ⟨y1, y2⟩ := filled 3 .accessory b.acc2 fun w hw => ⟨inBuild _ (by simp) w hw, legal.acc2 w hw, by simp⟩
  obtain ⟨z1, z2⟩ := filled 3 .accessory b.acc3 fun w hw => ⟨inBuild _ (by simp) w hw, legal.acc3 w hw, by simp⟩
  -- no two accessories have the same key
  have keys : [b.acc1, b.acc2, b.acc3].Pairwise fun o p => keyIn d o = keyIn d p → keyIn d o = 0 := by
    have there (o) (ho : o ∈ [b.acc1, b.acc2, b.acc3]) (w) (hw : o = some w) : (d.items[w.item]?).isSome := by
      have ok : WornOk d a .accessory w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact legal.acc1 w hw
        · exact legal.acc2 w hw
        · exact legal.acc3 w hw
      obtain ⟨it, hi, -⟩ := ok.item
      exact Option.isSome_iff_exists.mpr ⟨it, hi⟩
    have h := legal.together
    unfold Build.accessories at h
    rw [List.pairwise_filterMap] at h
    refine h.imp_of_mem fun {o p} ho hp h => ?_
    match o, p with
    | none, _ => exact fun _ => rfl
    | some _, none => exact id
    | some v, some w => exact keys_differ (h v rfl w rfl) (there _ ho v rfl) (there _ hp w rfl)
  have caps := total_spec t5 (ks := [keyIn d b.acc1, keyIn d b.acc2, keyIn d b.acc3]) (show ([b.acc1, b.acc2, b.acc3].map (keyIn d)).Pairwise _ from List.pairwise_map.mpr keys)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at caps
  -- together the pieces are worth enough, so no one falls short by more than the slack
  have total := worth_mono hp (x := need) (y := (((((rowIn d rules b.acc1).add (rowIn d rules b.acc2)).add (rowIn d rules b.acc3)).add (rowIn d rules b.chest)).add (rowIn d rules b.legs)).add (rowIn d rules b.shield)) fun i => by
    have := need_le i
    simp only [Row.add_get]
    rw [← hneed]; simpa using this
  simp only [worth_add] at total
  have closed := check_sound snd (lanes := c.prices.map fun p => Thunk.mk fun _ => (S.world need pieces).lane p) (fun x hx => by
    obtain ⟨p, hp', rfl⟩ := Array.mem_map.mp hx
    exact ⟨fun i => h7 p hp' i (List.mem_finRange i), rfl⟩) (known := (c.jewels.map (·.1)).toArray) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
    exact checkGems_sound snd.whole (h8 y hy)) (j := .case (start a.shields pieces)) (start_good a.shields pieces) (.inl h9)
  unfold Piecework.room at hslack
  dsimp only [Piecework.top] at c1 c2 l1 l2 s1 s2 x1 x2 y1 y2 z1 z2
  have none_ (h : a.shields = false) : b.shield = none := by
    match hb : b.shield with
    | none => rfl
    | some w => have := (legal.shield w hb).2; rw [h] at this; cases this
  have s0 : c.price.worth (rowIn d rules b.shield) ≤ if a.shields then c.shield else 0 := by
    split
    · exact s1
    · next h => rw [none_ (by simpa using h)]; simp [rowIn, worth_zero]
  have gap : c.chest + c.legs + (if a.shields then c.shield else 0) + c.accessories.total 3 - c.price.worth need ≤ slack := by rw [← hslack]; exact Int.le_max_right ..
  clear hslack
  generalize hsum : (if a.shields then c.shield else 0) = sh at gap s0
  have n1 : c.chest - c.price.worth (rowIn d rules b.chest) ≤ slack := by omega
  have n2 : c.legs - c.price.worth (rowIn d rules b.legs) ≤ slack := by omega
  have n3 : sh - c.price.worth (rowIn d rules b.shield) ≤ slack := by omega
  have n4 : c.accessories.get (keyIn d b.acc1) - c.price.worth (rowIn d rules b.acc1) ≤ slack := by omega
  have n5 : c.accessories.get (keyIn d b.acc2) - c.price.worth (rowIn d rules b.acc2) ≤ slack := by omega
  have n6 : c.accessories.get (keyIn d b.acc3) - c.price.worth (rowIn d rules b.acc3) ≤ slack := by omega
  have single {count : Nat} {kind : Kind} {p : Pick K} (hc : count = 1) (h1 : p.place < (openSlot pieces count kind).ids.size) (h2 : snd.holds ((openSlot pieces count kind).at p.place) p.row) :
      Fills snd (openSlot pieces count kind) [p] :=
    ⟨hc.symm, fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨h1, h2⟩, List.pairwise_singleton ..⟩
  have hmagics : S.magics = a.magics := by rw [← hS]
  have hstyles : S.styles = a.styles := by rw [← hS]
  have agree (l : List Nat) (hl : ∀ i ∈ l, ∀ m, pieces[i]? = some m → ∀ n ∈ m.ability, Able kit.magics kit.styles n) : S.Agree pieces l :=
    ⟨kit.magics, kit.styles, two, by rw [hmagics]; exact hkit.ownMagics, by rw [hstyles]; exact hkit.ownStyles, hl⟩
  obtain ⟨p1, r1, f1, g1, -, a1⟩ := c2 n1
  obtain ⟨p2, r2, f2, g2, -, a2⟩ := l2 n2
  obtain ⟨p4, r4, f4, g4, k4, a4⟩ := x2 n4
  obtain ⟨p5, r5, f5, g5, k5, a5⟩ := y2 n5
  obtain ⟨p6, r6, f6, g6, k6, a6⟩ := z2 n6
  have triple : Fills snd (openSlot pieces 3 .accessory) [p4, p5, p6] := by
    refine ⟨rfl, fun q hq => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨f4, g4⟩
      · exact ⟨f5, g5⟩
      · exact ⟨f6, g6⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true] at keys ⊢
      simp only [Apart, k4, k5, k6]
      exact keys
  match hsh : a.shields with
  | true =>
    rw [hsh] at closed
    obtain ⟨p3, r3, f3, g3, -, a3⟩ := s2 (by rw [hsh] at hsum; rw [← hsum] at n3; exact n3)
    refine closed [] [(openSlot pieces 1 .chest, [p1]), (openSlot pieces 1 .legs, [p2]), (openSlot pieces 1 .shield, [p3]), (openSlot pieces 3 .accessory, [p4, p5, p6])]
      ⟨rfl, by simp, rfl, fun x hx => ?_, agree _ fun i hi => ?_, by simp [start], fun k => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact single rfl f1 g1
      · exact single rfl f2 g2
      · exact single rfl f3 g3
      · exact triple
    · simp only [names, start, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact a3
      · exact a4
      · exact a5
      · exact a6
    · have := need_le k
      have e : (S.world need pieces).need[k] = rules[k].need := by show need[k] = _; rw [← hneed]; simp
      simp only [e, brought, extra, start, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, r2, r3, r4, r5, r6, Row.zero_get]
      omega
  | false =>
    rw [hsh] at closed
    refine closed [] [(openSlot pieces 1 .chest, [p1]), (openSlot pieces 1 .legs, [p2]), (openSlot pieces 3 .accessory, [p4, p5, p6])]
      ⟨rfl, by simp, rfl, fun x hx => ?_, agree _ fun i hi => ?_, by simp [start], fun k => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact single rfl f1 g1
      · exact single rfl f2 g2
      · exact triple
    · simp only [names, start, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact a4
      · exact a5
      · exact a6
    · have := need_le k
      have e : (S.world need pieces).need[k] = rules[k].need := by show need[k] = _; rw [← hneed]; simp
      have z : (rowIn d rules b.shield)[k] = 0 := by rw [none_ hsh]; exact Row.zero_get k
      simp only [e, brought, extra, start, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, r2, r4, r5, r6, Row.zero_get]
      omega

theorem verifyParts_sound {d : Site} {a : Ask} {b : Build} (legal : Legal d a b) : ∀ {sets : List (List Rule)} {c : Parts sets}, verifyParts d a sets c = true →
    (sets ≠ [] → ∀ w ∈ b.worn, ∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
    ∀ rs ∈ sets, ¬ ∀ r ∈ rs, r.need ≤ (b.worn.map fun w => r.value (slotTenths d w d.spiritMax) + r.count w.item).sum
  | [], _, _ => ⟨by simp, by simp⟩
  | r :: l, (c, cs), h => by
    simp only [verifyParts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h2⟩, h3⟩ := h
    obtain ⟨s1, s2⟩ := verifyPart_sound h2 legal
    refine ⟨fun _ => s1, fun rs hrs => ?_⟩
    rcases List.mem_cons.mp hrs with rfl | hrs
    · intro all
      refine s2 fun i => ?_
      have := all (rs[i.val]) (List.getElem_mem _)
      simpa [slotRow, ruleVector] using this
    · exact (verifyParts_sound legal h3).2 rs hrs

/-- **The theorem.** If the checker accepts a certificate, then no allowed build has a goal above `top`. Without a number:
there is no allowed build. -/
theorem verify_sound {d : Site} {a : Ask} {top : Option Rat} {c : Certificate d a top} (h : verify d a top c = true) {b : Build}
    (legal : Legal d a b) (more : ∀ v ∈ top, v < goalOf d a b) : False := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨sizes, none_⟩ := verifyParts_sound legal h.2
  have sizes := sizes (ruleSets_some d a top c.always)
  -- the total is the sum of the slots
  have raw : ∀ s, b.rawTenths d d.spiritMax s = (b.worn.map fun w => slotTenths d w d.spiritMax s).sum := fun s => by
    have := raw_eq (ts := b.worn.map fun w => slotTenths d w d.spiritMax s) (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      exact sizes w hw s) (by rw [List.length_map]; exact List.length_filterMap_le ..)
    rw [List.map_map] at this
    exact this
  obtain ⟨rs, h1, h2⟩ := rules_hold h.1 legal more raw
  refine none_ rs h1 fun r hr => ?_
  have := h2 r hr
  unfold Rule.Met at this
  rw [show b.rawTenths d d.spiritMax = _ from funext raw, value_sum, List.map_map] at this
  rw [sum_add]; exact this

end BuildProof
