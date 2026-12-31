import BuildProof.Wants
import BuildProof.Closed
/-!
# Filling the sockets

This makes a `World` out of pieces and jewels, and proves that it is `Sound`. Jewels matter in two ways. For the prices
it is enough to know how good they can be. But when a case can only just not be closed, the checker has to go through all
ways to fill the sockets of a piece. That can be done with the bounds from `Rows.lean`, or with the exact stats that the
site shows.
-/

namespace BuildProof

variable {K : Nat}

/-- A jewel with its stats in tenths and with what it brings for each rule. `has`: which of the stats that Atlantean can
give it has, one bit for each. -/
structure Stone (K : Nat) where
  jewel : Jewel
  stats : Vector Int 12
  row : Row K
  has : Nat

/-- What the fills depend on. `stones`: the jewels that can be part of a build that is good enough. -/
structure Setup (K : Nat) where
  site : Site
  rules : Vector Rule K
  stones : List (Stone K)
  magics : Option (List Nat)
  styles : Option (List Nat)

def Stone.lacks (x : Stone K) (avoid : Option Stat) : Bool := avoid.all fun s => x.stats[s] = 0

/-- `l` are jewels that can be on this piece, at most `n` of them, and together with `row` they bring `r`. -/
def Fits (stones : List (Stone K)) (avoid : Option Stat) (r row : Row K) (n : Nat) (l : List (Stone K)) : Prop :=
  (∀ x ∈ l, x ∈ stones ∧ x.lacks avoid = true) ∧ l.length ≤ n ∧ ∀ i : Fin K, r[i] ≤ row[i] + (l.map (·.row[i])).sum

/-! ## All ways to fill the sockets, with the bounds -/

/-- `row` with `n` more from `l`, in every way that isn't hopeless on the way there. -/
def combos (prune : Row K → Nat → Bool) : Nat → List (Row K) → Row K → List (Row K)
  | 0, _, r => [r]
  | _ + 1, [], _ => []
  | n + 1, x :: l, r => (let r := r.add x; if prune r n then [] else combos prune n (x :: l) r) ++ combos prune (n + 1) l r
  termination_by n l => (n, l.length)

theorem combos_spec {prune : Row K → Nat → Bool} {n : Nat} {l : List (Row K)} {row : Row K} {xs : List (Row K)} (hx : ∀ x ∈ xs, x ∈ l) (len : xs.length = n) :
    ∃ (q : Row K) (ys : List (Row K)), (∀ y ∈ ys, y ∈ l) ∧ (∀ i : Fin K, row[i] + (xs.map (·[i])).sum = q[i] + (ys.map (·[i])).sum) ∧
      (ys = [] ∧ q ∈ combos prune n l row ∨ prune q ys.length = true) := by
  fun_induction combos prune n l row generalizing xs with
  | case1 l r =>
    have : xs = [] := List.eq_nil_of_length_eq_zero len
    subst this
    exact ⟨r, [], by simp, by simp, .inl ⟨rfl, by simp⟩⟩
  | case2 n r =>
    match xs with
    | [] => simp at len
    | x :: _ => exact absurd (hx x (by simp)) (by simp)
  | case3 n x l r ih1 ih2 =>
    by_cases h : x ∈ xs
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem h
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      have hlen : (xs.eraseIdx k).length = n := by rw [List.length_eraseIdx, ite_eq_left hlt]; omega
      have same (i : Fin K) : r[i] + (xs.map (·[i])).sum = (r.add x)[i] + ((xs.eraseIdx k).map (·[i])).sum := by
        rw [sum_eraseIdx (f := (·[i])) hk, Row.add_get]; omega
      by_cases hp : prune (r.add x) n = true
      · exact ⟨r.add x, xs.eraseIdx k, fun y hy => hx y (List.mem_of_mem_eraseIdx hy), same, .inr (by rw [hlen]; exact hp)⟩
      · obtain ⟨q, ys, h1, h2, h3⟩ := ih1 (fun y hy => hx y (List.mem_of_mem_eraseIdx hy)) hlen
        refine ⟨q, ys, h1, fun i => (same i).trans (h2 i), h3.imp (fun h => ⟨h.1, List.mem_append_left _ ?_⟩) id⟩
        dsimp only; rw [ite_eq_right hp]; exact h.2
    · obtain ⟨q, ys, h1, h2, h3⟩ := ih2 (fun y hy => (List.mem_cons.mp (hx y hy)).resolve_left fun e => h (e ▸ hy)) len
      exact ⟨q, ys, fun y hy => by simp [h1 y hy], h2, h3.imp (fun h => ⟨h.1, List.mem_append_right _ h.2⟩) id⟩

/-- First jewels that have the stats a piece needs, and then any. `l`: the best jewels by their stats. -/
def covers (l : List (Nat × Row K)) (rest : List (Row K)) (prune : Row K → Nat → Nat → Bool) : Nat → Nat → Row K → List (Row K)
  | n, 0, r => combos (fun r n => prune r n 0) n rest r
  | 0, _ + 1, _ => []
  | n + 1, needs@(_ + 1), r =>
    let first := needs &&& (needs ^^^ (needs - 1))
    l.flatMap fun x => if x.1 &&& first = 0 then [] else
      let r := r.add x.2
      let needs := needs - (needs &&& x.1)
      if prune r n needs then [] else covers l rest prune n needs r

/-! ## All ways to fill the sockets, exactly -/

/-- One jewel for each combination of stats. -/
def distinctStats (l : List (Stone K)) : List (Stone K) := l.foldr (fun x o => if o.any (·.stats = x.stats) then o else x :: o) []

/-- All lists of jewels in every order, because the order can matter when doubles are added up. `make`: what the piece
brings with jewels that have these stats. -/
def orders (prune : Row K → Nat → Bool) (l : List (Stone K)) (make : List (Vector Int 12) → Row K) : Nat → List (Vector Int 12) → Row K → List (Row K)
  | 0, js, r => if prune r 0 then [] else [make js]
  | n + 1, js, r => (if prune r 0 then [] else [make js]) ++
      l.flatMap fun x => let r := r.add x.row; if prune r n then [] else orders prune l make n (js ++ [x.stats]) r

/-- What does not depend on the jewels of a slot, worked out once for many lists of jewels. `idle`: the stats that no jewel
has, by the number of jewels. -/
structure Frame where
  base : Vector Rat 12
  imbued : Vector Rat 12
  enchant : Vector Rat 12
  after : Vector (List Rat) 12
  gives : Bool
  idle : Array (Vector Int 12)

def frame (d : Site) (w : Worn) (sockets : Nat) (it : Item) : Frame :=
  let base := Vector.ofFn (itemStat d it w.level d.spiritMax)
  let imbued := Vector.ofFn fun s : Stat => if w.modifier = some d.imbued then imbuedStat d (fun s => base[s]) w.level s else 0
  let after := Vector.ofFn (afterJewels d w none)
  { base, imbued, after
    enchant := Vector.ofFn (enchantPart d w)
    gives := w.modifier = some d.atlantean ∧ ¬ (enchantOf d w).any (·.removesAtlantean)
    idle := (Array.range (sockets + 1)).map fun n => Vector.ofFn fun s : Stat => tenthsOf (fsum (base[s] :: imbued[s] :: List.replicate n 0 ++ after[s])) }

/-- The slot with jewels that have these stats. -/
def Frame.slot (f : Frame) (d : Site) (w : Worn) (js : List (Vector Int 12)) : Vector Int 12 :=
  let before (s : Stat) : List Rat := f.base[s] :: f.imbued[s] :: js.map fun k => shown k[s]
  if f.gives then
    let gift := (d.missingOrder.find? fun s => fsum (before s) +ᶠ f.enchant[s] = 0).getD Stat.power
    .ofFn fun s => tenthsOf (fsum (before s ++ afterJewels d w (some gift) s))
  else .ofFn fun s => match f.idle[js.length]? with
    | some v => if js.all (·[s] = 0) then v[s] else tenthsOf (fsum (before s ++ f.after[s]))
    | none => tenthsOf (fsum (before s ++ f.after[s]))

def slotWith (d : Site) (w : Worn) (f : Option Frame) (js : List (Vector Int 12)) : Vector Int 12 := match f with
  | none => .replicate 12 0
  | some f => f.slot d w js

theorem slotWith_eq (d : Site) (w : Worn) (sockets : Nat) (js : List Jewel) :
    slotWith d w (d.items[w.item]?.map (frame d w sockets)) (js.map fun j => .ofFn (jewelTenths d j)) = .ofFn (slotTenths d { w with jewels := js } d.spiritMax) := by
  unfold slotWith slotTenths
  dsimp only
  match hi : d.items[w.item]? with
  | none => ext i h; simp
  | some it =>
    dsimp only [Option.map_some]
    unfold Frame.slot frame
    dsimp only
    have before (s : Stat) : beforeEnchant d it { w with jewels := js } d.spiritMax s = (Vector.ofFn (itemStat d it w.level d.spiritMax))[s] ::
        (Vector.ofFn fun s : Stat => if w.modifier = some d.imbued then imbuedStat d (fun s => (Vector.ofFn (itemStat d it w.level d.spiritMax))[s]) w.level s else 0)[s] ::
        (js.map fun j => (Vector.ofFn (jewelTenths d j) : Vector Int 12)).map fun k => shown k[s] := by
      simp [beforeEnchant, List.map_map, Function.comp_def]
    split
    · next h =>
      have : atlanteanGives d it { w with jewels := js } d.spiritMax = some ((d.missingOrder.find? fun s =>
          fsum (beforeEnchant d it { w with jewels := js } d.spiritMax s) +ᶠ (Vector.ofFn (enchantPart d w))[s] = 0).getD Stat.power) := by
        unfold atlanteanGives
        rw [ite_eq_left (by exact of_decide_eq_true h)]
        simp only [enchantPart, enchantOf, Vector.getElem_ofFn, Fin.getElem_fin]
        rfl
      rw [this]
      simp only [before]
      rfl
    · next h =>
      have : atlanteanGives d it { w with jewels := js } d.spiritMax = none := by
        unfold atlanteanGives
        rw [ite_eq_right (by exact fun c => h (decide_eq_true c))]
      rw [this]
      have after (s : Stat) : afterJewels d { w with jewels := js } none s = (Vector.ofFn (afterJewels d w none))[s] := by simp [afterJewels, enchantPart, enchantOf]
      congr 1
      funext s
      rw [before, after]
      split
      · next v hv =>
        split
        · next h0 =>
          have zeros : ((js.map fun j => (Vector.ofFn (jewelTenths d j) : Vector Int 12)).map fun k => shown k[s]) = List.replicate js.length 0 := by
            rw [List.eq_replicate_iff]
            refine ⟨by simp, fun x hx => ?_⟩
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
            have := of_decide_eq_true (List.all_eq_true.mp h0 k hk)
            rw [this, shown_zero]
          rw [zeros]
          simp only [List.length_map, Array.getElem?_map, Option.map_eq_some_iff] at hv
          obtain ⟨n, hn, rfl⟩ := hv
          have : n = js.length := by
            obtain ⟨_, e⟩ := Array.getElem?_eq_some_iff.mp hn
            simpa using e.symm
          subst this
          simp
        · rfl
      · rfl

def fillExactly (d : Site) (rules : Vector Rule K) (stones : List (Stone K)) (prune : Row K → Nat → Bool) (m : Make K) : List (Row K) :=
  let l := stones.filter fun x => x.lacks m.avoid && !prune (m.row.add x.row) (m.sockets - 1)
  let f := d.items[m.item]?.map (frame d (m.worn []) m.sockets)
  orders prune (distinctStats l) (fun js => let v := slotWith d (m.worn []) f js; rules.map fun r => r.value (fun s => v[s]) + r.count m.item) m.sockets [] m.row

theorem distinct_spec {l : List (Stone K)} {x : Stone K} (h : x ∈ l) : ∃ y ∈ distinctStats l, y.stats = x.stats := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [distinctStats, List.foldr_cons] at *
    split
    · next he =>
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨y, h1, h2⟩ := List.any_eq_true.mp he
        exact ⟨y, h1, of_decide_eq_true h2⟩
      · exact ih h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨x, by simp, rfl⟩
      · obtain ⟨y, h1, h2⟩ := ih h
        exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem distinct_sub {l : List (Stone K)} {x : Stone K} (h : x ∈ distinctStats l) : x ∈ l := by
  induction l with
  | nil => simp [distinctStats] at h
  | cons a l ih =>
    simp only [distinctStats, List.foldr_cons] at *
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem orders_first {prune : Row K → Nat → Bool} {l : List (Stone K)} {make : List (Vector Int 12) → Row K} {n : Nat} {js : List (Vector Int 12)} {r : Row K}
    (h : ¬ prune r 0 = true) : make js ∈ orders prune l make n js r := by
  cases n <;> unfold orders <;> simp [h]

theorem orders_spec {prune : Row K → Nat → Bool} {l : List (Stone K)} {make : List (Vector Int 12) → Row K} {xs : List (Stone K)}
    (hl : ∀ x ∈ xs, ∃ y ∈ l, y.stats = x.stats ∧ y.row = x.row) {n : Nat} (len : xs.length ≤ n) {js : List (Vector Int 12)} {row : Row K} :
    (∃ zs : List (Stone K), (∀ z ∈ zs, z ∈ l) ∧ zs.map (·.stats) = xs.map (·.stats) ∧ make (js ++ zs.map (·.stats)) ∈ orders prune l make n js row) ∨
    ∃ (q : Row K) (m : Nat) (ys : List (Stone K)), prune q m = true ∧ (∀ y ∈ ys, y ∈ xs) ∧ ys.length ≤ m ∧
      ∀ i : Fin K, row[i] + (xs.map (·.row[i])).sum = q[i] + (ys.map (·.row[i])).sum := by
  induction xs generalizing n js row with
  | nil =>
    by_cases h : prune row 0 = true
    · exact .inr ⟨row, 0, [], h, by simp, by simp, by simp⟩
    · exact .inl ⟨[], by simp, rfl, by simpa using orders_first h⟩
  | cons x xs ih =>
    match n with
    | 0 => simp at len
    | n + 1 =>
      obtain ⟨y, y1, y2, y3⟩ := hl x (by simp)
      by_cases h : prune (row.add y.row) n = true
      · refine .inr ⟨_, n, xs, h, fun z hz => by simp [hz], by simpa using len, fun i => ?_⟩
        rw [Row.add_get, y3, List.map_cons, List.sum_cons]; omega
      · rcases ih (fun z hz => hl z (by simp [hz])) (n := n) (by simpa using len) (js := js ++ [y.stats]) (row := row.add y.row) with
          ⟨zs, z1, z2, z3⟩ | ⟨q, m, ys, h1, h2, h3, h4⟩
        · refine .inl ⟨y :: zs, fun z hz => ?_, by simp [y2, z2], ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact y1
            · exact z1 z hz
          · unfold orders
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, y1, ?_⟩)
            dsimp only
            rw [ite_eq_right h]
            simpa using z3
        · refine .inr ⟨q, m, ys, h1, fun z hz => by simp [h2 z hz], h3, fun i => ?_⟩
          rw [← h4 i, Row.add_get, y3, List.map_cons, List.sum_cons]; omega

theorem rowWith_eq (d : Site) (rules : Vector Rule K) (m : Make K) (js : List Jewel) :
    (rules.map fun r => r.value (fun s => (slotWith d (m.worn []) (d.items[m.item]?.map (frame d (m.worn []) m.sockets)) (js.map fun j => .ofFn (jewelTenths d j)))[s]) + r.count m.item) =
      slotRow d rules (m.worn js) := by
  have := slotWith_eq d (m.worn []) m.sockets js
  dsimp only [Make.worn] at this ⊢
  rw [this]
  unfold slotRow
  simp

/-! ## Class gear -/

def distinct (l : List Nat) : List Nat := l.foldr (fun x o => if o.contains x then o else x :: o) []

theorem distinct_le {l m : List Nat} (h : ∀ x ∈ l, x ∈ m) : (distinct l).length ≤ m.length := by
  have key : (distinct l).Nodup ∧ ∀ x ∈ distinct l, x ∈ l := by
    clear h
    induction l with
    | nil => simp [distinct]
    | cons a l ih =>
      simp only [distinct, List.foldr_cons] at *
      split
      · exact ⟨ih.1, fun x hx => List.mem_cons_of_mem _ (ih.2 x hx)⟩
      · next h =>
        refine ⟨List.nodup_cons.mpr ⟨by simpa using h, ih.1⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (ih.2 x hx)
  exact key.1.length_le_of_subset fun x hx => h x (key.2 x hx)

/-- How many of one kind the player needs at least, and whether that is possible. `own`: what they have, if that is given.
`no`: does something ask for none? -/
def demand (own : Option (List Nat)) (used : List Nat) (no : Bool) : Nat × Bool := match own with
  | some x => (x.length, used.all (x.contains ·) && (!no || x.isEmpty))
  | none => ((distinct used).length, !no || used.isEmpty)

/-- No class has more than two magics and fighting styles together. -/
def clash (magics styles : Option (List Nat)) (all : List Ability) : Bool :=
  let a := demand magics (all.filterMap (·.magic)) (all.any (·.noMagic))
  let b := demand styles (all.filterMap (·.style)) (all.any (·.noStyle))
  !(a.2 && b.2 && a.1 + b.1 ≤ 2)

/-- Can someone with these magics and styles wear this? -/
structure Able (magics styles : List Nat) (n : Ability) : Prop where
  noMagic : n.noMagic = true → magics = []
  magic : ∀ m ∈ n.magic, m ∈ magics
  noStyle : n.noStyle = true → styles = []
  style : ∀ s ∈ n.style, s ∈ styles

theorem demand_spec {own : Option (List Nat)} {used : List Nat} {no : Bool} {x : List Nat} (h1 : ∀ o ∈ own, x = o) (h2 : ∀ u ∈ used, u ∈ x)
    (h3 : no = true → x = []) : (demand own used no).2 = true ∧ (demand own used no).1 ≤ x.length := by
  unfold demand
  match own with
  | some o =>
    obtain rfl := h1 o rfl
    refine ⟨?_, Nat.le_refl _⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff]
    exact ⟨h2, by cases no <;> simp_all⟩
  | none =>
    refine ⟨?_, distinct_le h2⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff]
    cases no with
    | false => exact .inl rfl
    | true =>
      have := h3 rfl; subst this
      exact .inr (List.eq_nil_iff_forall_not_mem.mpr fun u hu => by simpa using h2 u hu)

theorem clash_spec {magics styles : Option (List Nat)} {all : List Ability} (h : clash magics styles all = true) {x y : List Nat} (len : x.length + y.length ≤ 2)
    (hx : ∀ o ∈ magics, x = o) (hy : ∀ o ∈ styles, y = o) (able : ∀ a ∈ all, Able x y a) : False := by
  unfold clash at h
  obtain ⟨a1, a2⟩ := demand_spec (used := all.filterMap (·.magic)) (no := all.any (·.noMagic)) hx (fun u hu => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hu
    exact (able a ha).magic u e) fun e => by
    obtain ⟨a, ha, e⟩ := List.any_eq_true.mp e
    exact (able a ha).noMagic e
  obtain ⟨b1, b2⟩ := demand_spec (used := all.filterMap (·.style)) (no := all.any (·.noStyle)) hy (fun u hu => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hu
    exact (able a ha).style u e) fun e => by
    obtain ⟨a, ha, e⟩ := List.any_eq_true.mp e
    exact (able a ha).noStyle e
  simp only [a1, b1, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-! ## The world -/

/-- The rows of the jewels that don't bring this stat, and one for a socket that stays empty. -/
def Setup.without (S : Setup K) (avoid : Option Stat) : List (Row K) := topRows (.zero :: (S.stones.filter (·.lacks avoid)).map (·.row))

/-- The stats that Atlantean can give, which is what sets of stats are made of. -/
def Setup.order (S : Setup K) : List Stat := S.site.missingOrder

/-- The best jewels for each set of stats that they can have. -/
def Setup.classes (S : Setup K) : Array (List (Row K)) :=
  (Array.range (2 ^ S.order.length)).map fun k => topRows ((S.stones.filter (·.has = k)).map (·.row))

/-- The best jewel with each set of stats. -/
def tops (classes : Array (List (Row K))) (none_ : Int) (p : Row K) : Array Int := classes.map fun l => l.foldl (fun s r => max s (p.worth r)) none_

/-- What the jewels of each kind of piece are worth. `plans`: the number of its table, the sockets, and the ways to share out what it needs. -/
def jewelWorths (n : Nat) (classes : Array (List (Row K))) (none_ : Int) (avoids : Array Nat) (plans : Array (Nat × Nat × List (List Nat))) (p : Row K) : Array Int :=
  let top := tops classes none_ p
  let tables := avoids.map (atLeast n top none_)
  plans.map fun x => Want.worth none_ x.2.1 x.2.2 (tables.getD x.1 #[])

/-- The largest number that divides everything these bring for a rule. -/
def commonStep (l : List (Row K)) : Row K := Vector.ofFn fun i => (l.foldl (fun g r => Nat.gcd g r[i].natAbs) 0 : Nat)

/-- Everything in `l`, once. -/
def once [BEq α] (l : Array α) : Array α := l.foldl (fun o x => if o.contains x then o else o.push x) #[]

/-- `free`: what is `without` the stat that the piece avoids. -/
def Setup.fill (S : Setup K) (classes : Array (List (Row K))) (gems free : List (Row K)) (m : Make K) (exact : Bool) (lanes : List (Int × Lane K)) : List (Row K) :=
  topRows <| if exact then
      let lanes := lanes.map fun x => (x.1, x.2.price, max 0 (most (gems.map fun g => (x.2.price.worth g, ()))))
      fillExactly S.site S.rules S.stones (fun r n => lanes.any fun x => x.1 + x.2.1.worth r + x.2.2 * n < 0) m
    else
      let n := S.order.length
      let want := m.want S.order
      let lanes := lanes.map fun x => (x.1, x.2.price, atLeast n (tops classes worst x.2.price) worst want.avoid)
      let l := classes.toList.zipIdx.flatMap fun x => if x.2 &&& want.avoid = 0 then x.1.map fun r => (x.2, r) else []
      covers l free (fun r k needs => let w := ways (2 ^ n) k needs; lanes.any fun x => x.1 + x.2.1.worth r + Want.worth worst k w x.2.2 < 0) want.sockets want.needs m.row

/-- `pieces`: the first one stands for an empty slot. -/
def Setup.world (S : Setup K) (need : Row K) (pieces : Array (Make K)) : World K :=
  let gems := topRows (S.stones.map (·.row))
  let classes := S.classes
  let n := S.order.length
  let asked := pieces.map (·.want S.order)
  let wants := once asked
  let avoids := once (wants.map (·.avoid))
  let plans := wants.map fun w => (avoids.idxOf w.avoid, w.sockets, ways (2 ^ n) w.sockets w.needs)
  let given := once (pieces.map (·.avoid))
  let free := given.map S.without
  let abilities := pieces.map (·.ability)
  let demands := once (abilities.filterMap id)
  let numbers := abilities.map (·.map (demands.idxOf ·))
  { need, gems
    unit := commonStep (gems ++ classes.toList.flatMap id)
    rows := pieces.map (·.row)
    keys := pieces.map (·.key)
    kinds := asked.map wants.idxOf
    sockets := pieces.map (·.sockets)
    jewels := jewelWorths n classes worst avoids plans
    clash := fun worn => match worn.filterMap (abilities.getD · none) with
      | [] => none
      | l =>
        let bad := demands.map fun a => clash S.magics S.styles (a :: l)
        some fun i => match numbers.getD i none with
          | none => false
          | some k => bad.getD k false
    fill := fun exact i lanes => if i = 0 then [.zero] else match pieces[i]? with
      | none => []
      | some m => S.fill classes gems (free.getD (given.idxOf m.avoid) []) m exact lanes }

/-- With the right jewels, the piece `i` brings exactly `r`. -/
def Setup.Holds (S : Setup K) (pieces : Array (Make K)) (i : Nat) (r : Row K) : Prop :=
  ∃ m l, pieces[i]? = some m ∧ Fits S.stones m.avoid r m.row m.sockets l ∧ (∀ s ∈ m.needs, ∃ x ∈ l, x.stats[s] ≠ 0) ∧
    if i = 0 then r = .zero else r = slotRow S.site S.rules (m.worn (l.map (·.jewel)))

/-- Is there a player who can wear all of these? -/
def Setup.Agree (S : Setup K) (pieces : Array (Make K)) (l : List Nat) : Prop :=
  ∃ x y : List Nat, x.length + y.length ≤ 2 ∧ (∀ o ∈ S.magics, x = o) ∧ (∀ o ∈ S.styles, y = o) ∧ ∀ i ∈ l, ∀ m, pieces[i]? = some m → ∀ a ∈ m.ability, Able x y a

theorem lift {S : Setup K} {l : List (Stone K)} (h : ∀ x ∈ l, x ∈ S.stones) : ∃ G : List (Row K), (∀ g ∈ G, g ∈ topRows (S.stones.map (·.row))) ∧
    G.length = l.length ∧ ∀ i : Fin K, (l.map (·.row[i])).sum ≤ (G.map (·[i])).sum := by
  induction l with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨G, h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨y, h4, h5⟩ := top_spec (List.mem_map_of_mem (f := (·.row)) (h x (by simp)))
    refine ⟨y :: G, fun g hg => ?_, by simp [h2], fun i => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h4
      · exact h1 g hg
    · have := h3 i
      have := h5 i
      simp only [List.map_cons, List.sum_cons]; omega

/-- The same for `without`, with something in every socket. -/
theorem lift_without {S : Setup K} {avoid : Option Stat} {l : List (Stone K)} (h : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true) {n : Nat} (len : l.length ≤ n) :
    ∃ G : List (Row K), (∀ g ∈ G, g ∈ S.without avoid) ∧ G.length = n ∧ ∀ i : Fin K, (l.map (·.row[i])).sum ≤ (G.map (·[i])).sum := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact ⟨[], by simp, rfl, by simp⟩
  | succ n ih =>
    have one (x : Row K) (hx : x ∈ Row.zero :: (S.stones.filter (·.lacks avoid)).map (·.row)) (l : List (Stone K)) (hl : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true)
        (len : l.length ≤ n) : ∃ G : List (Row K), (∀ g ∈ G, g ∈ S.without avoid) ∧ G.length = n + 1 ∧ ∀ i : Fin K, x[i] + (l.map (·.row[i])).sum ≤ (G.map (·[i])).sum := by
      obtain ⟨G, h1, h2, h3⟩ := ih hl len
      obtain ⟨y, h4, h5⟩ := top_spec hx
      refine ⟨y :: G, fun g hg => ?_, by simp [h2], fun i => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact h4
        · exact h1 g hg
      · have := h3 i
        have := h5 i
        simp only [List.map_cons, List.sum_cons]; omega
    match l, h, len with
    | [], _, _ =>
      obtain ⟨G, h1, h2, h3⟩ := one .zero (by simp) [] (by simp) (by simp)
      exact ⟨G, h1, h2, fun i => by have := h3 i; rw [Row.zero_get] at this; omega⟩
    | x :: l, h, len =>
      obtain ⟨h1, h2⟩ := h x (by simp)
      obtain ⟨G, h3, h4, h5⟩ := one x.row (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨h1, h2⟩))) l (fun y hy => h y (by simp [hy])) (by simpa using len)
      exact ⟨G, h3, h4, fun i => by simpa using h5 i⟩

/-- Rows from `without` as jewels: an empty socket needs none. -/
theorem lower_without {S : Setup K} {avoid : Option Stat} {G : List (Row K)} (h : ∀ g ∈ G, g ∈ S.without avoid) :
    ∃ l : List (Stone K), (∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true) ∧ l.length ≤ G.length ∧ ∀ i : Fin K, (G.map (·[i])).sum = (l.map (·.row[i])).sum := by
  induction G with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons g G ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    rcases List.mem_cons.mp (thin_sub (h g (by simp))) with rfl | hg
    · exact ⟨l, h1, by simp only [List.length_cons]; omega, fun i => by simp only [List.map_cons, List.sum_cons, Row.zero_get, h3]; omega⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      refine ⟨x :: l, fun y hy => ?_, by simpa using h2, fun i => by simp only [List.map_cons, List.sum_cons, h3]⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using List.mem_filter.mp hx
      · exact h1 y hy

/-- Do the jewels have the stats and the rows they are said to have? -/
def Setup.Right (S : Setup K) : Prop := ∀ x ∈ S.stones, x.stats = .ofFn (jewelTenths S.site x.jewel) ∧ x.row = jewelRow S.rules x.stats ∧
  x.has = bits (fun s => x.stats[s] ≠ 0) S.order

/-! ## What the jewels of a piece are worth -/

theorem class_there {S : Setup K} (right : S.Right) {x : Stone K} (hx : x ∈ S.stones) : x.has < 2 ^ S.order.length ∧
    ∃ y ∈ S.classes.getD x.has [], ∀ i : Fin K, x.row[i] ≤ y[i] := by
  have lt : x.has < 2 ^ S.order.length := by rw [(right x hx).2.2]; exact bits_lt ..
  refine ⟨lt, ?_⟩
  obtain ⟨y, h1, h2⟩ := top_spec (l := (S.stones.filter (·.has = x.has)).map (·.row)) (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, by simp⟩))
  exact ⟨y, by simpa [Setup.classes, Array.getD_eq_getD_getElem?, lt] using h1, h2⟩

theorem tops_spec {classes : Array (List (Row K))} {k : Nat} {y : Row K} (h : y ∈ classes.getD k []) (none_ : Int) (p : Row K) : p.worth y ≤ (tops classes none_ p).getD k 0 := by
  rw [Array.getD_eq_getD_getElem?] at h
  match hk : classes[k]? with
  | none => rw [hk] at h; simp at h
  | some l =>
    rw [hk] at h
    have e : (tops classes none_ p).getD k 0 = l.foldl (fun s r => max s (p.worth r)) none_ := by simp [tops, Array.getD_eq_getD_getElem?, hk]
    rw [e]
    have key (l : List (Row K)) (s : Int) : s ≤ l.foldl (fun s r => max s (p.worth r)) s ∧ ∀ y ∈ l, p.worth y ≤ l.foldl (fun s r => max s (p.worth r)) s := by
      induction l generalizing s with
      | nil => simp
      | cons a l ih =>
        obtain ⟨h1, h2⟩ := ih (max s (p.worth a))
        simp only [List.foldl_cons, List.mem_cons]
        refine ⟨by omega, ?_⟩
        rintro x (rfl | hx)
        · omega
        · exact h2 x hx
    exact (key l none_).2 y h

theorem lacks_has {order : List Stat} {x : Stone K} (hx : x.has = bits (fun s => x.stats[s] ≠ 0) order) {avoid : Option Stat} (h : x.lacks avoid = true) :
    x.has &&& bits (some · = avoid) order = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, hx, bits_testBit, bits_testBit, Nat.zero_testBit]
  match order[i]? with
  | none => rfl
  | some s =>
    match avoid with
    | none => simp
    | some t =>
      have := of_decide_eq_true h
      by_cases e : s = t
      · subst e; simpa using this
      · simp [e]

theorem covered_has {order : List Stat} {l : List (Stone K)} (hl : ∀ x ∈ l, x.has = bits (fun s => x.stats[s] ≠ 0) order) {needs : List Stat}
    (h : ∀ s ∈ needs, ∃ x ∈ l, x.stats[s] ≠ 0) : Covered (·.has) l (bits (· ∈ needs) order) := fun i hi => by
  rw [bits_testBit] at hi
  match hs : order[i]? with
  | none => rw [hs] at hi; simp at hi
  | some s =>
    rw [hs] at hi
    obtain ⟨x, hx, h0⟩ := h s (by simpa using hi)
    exact ⟨x, hx, by dsimp only; rw [hl x hx, bits_testBit, hs]; simpa using h0⟩

theorem lacks_bits {S : Setup K} (right : S.Right) {x : Stone K} (hx : x ∈ S.stones) {avoid : Option Stat} (h : x.lacks avoid = true) :
    x.has &&& bits (some · = avoid) S.order = 0 := lacks_has (right x hx).2.2 h

theorem covered {S : Setup K} (right : S.Right) {l : List (Stone K)} (hl : ∀ x ∈ l, x ∈ S.stones) {needs : List Stat} (h : ∀ s ∈ needs, ∃ x ∈ l, x.stats[s] ≠ 0) :
    Covered (·.has) l (bits (· ∈ needs) S.order) := covered_has (fun x hx => (right x (hl x hx)).2.2) h

theorem classes_size (S : Setup K) (none_ : Int) (p : Row K) : (tops S.classes none_ p).size = 2 ^ S.order.length := by simp [tops, Setup.classes]

theorem stones_worth {S : Setup K} (right : S.Right) {p : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i]) (none_ : Int) {avoid : Option Stat} {l : List (Stone K)}
    (hl : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true) {n needs : Nat} (len : l.length ≤ n) (cover : Covered (·.has) l needs) (lt : needs < 2 ^ S.order.length) :
    (l.map fun x => p.worth x.row).sum ≤
      Want.worth none_ n (ways (2 ^ S.order.length) n needs) (atLeast S.order.length (tops S.classes none_ p) none_ (bits (some · = avoid) S.order)) :=
  want_worth (classes_size ..) none_ (fun x hx => by
    obtain ⟨h1, h2⟩ := hl x hx
    obtain ⟨h3, y, h4, h5⟩ := class_there right h1
    exact ⟨h3, lacks_bits right h1 h2, Int.le_trans (worth_mono hp h5) (tops_spec h4 none_ p)⟩) len cover lt

/-! ## Every way to fill a piece is there -/

theorem lowest_bit {n : Nat} (h : n ≠ 0) : ∃ i, (n &&& (n ^^^ (n - 1))).testBit i = true := by
  refine Nat.exists_testBit_of_ne_zero fun e => ?_
  have : n ≤ n - 1 := Nat.le_of_testBit fun i hi => by
    have := congrArg (·.testBit i) e
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.true_and] at this
    cases h : (n - 1).testBit i <;> simp_all
  omega

/-- Something that `prune` says is hopeless, with the jewels that would still come. -/
def Pruned (S : Setup K) (avoid : Option Stat) (prune : Row K → Nat → Nat → Bool) (r : Row K) : Prop :=
  ∃ (q : Row K) (n needs : Nat) (l : List (Stone K)), prune q n needs = true ∧ (∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true) ∧ l.length ≤ n ∧
    Covered (·.has) l needs ∧ needs < 2 ^ S.order.length ∧ ∀ i : Fin K, r[i] ≤ q[i] + (l.map (·.row[i])).sum

theorem covers_spec {S : Setup K} {avoid : Option Stat} {prune : Row K → Nat → Nat → Bool} {best : List (Nat × Row K)}
    (hb : ∀ x ∈ S.stones, x.lacks avoid = true → ∃ y ∈ best, y.1 = x.has ∧ ∀ i : Fin K, x.row[i] ≤ y.2[i]) {n needs : Nat} {row r : Row K} {l : List (Stone K)}
    (fits : Fits S.stones avoid r row n l) (cover : Covered (·.has) l needs) (lt : needs < 2 ^ S.order.length) :
    (∃ q ∈ covers best (S.without avoid) prune n needs row, ∀ i : Fin K, r[i] ≤ q[i]) ∨ Pruned S avoid prune r := by
  obtain ⟨hl, len, hr⟩ := fits
  -- no more needs
  have free {n : Nat} {row : Row K} {l : List (Stone K)} (hl : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks avoid = true) (len : l.length ≤ n)
      (hr : ∀ i : Fin K, r[i] ≤ row[i] + (l.map (·.row[i])).sum) :
      (∃ q ∈ combos (fun r n => prune r n 0) n (S.without avoid) row, ∀ i : Fin K, r[i] ≤ q[i]) ∨ Pruned S avoid prune r := by
    obtain ⟨G, g1, g2, g3⟩ := lift_without hl len
    obtain ⟨q, ys, y1, y2, y3⟩ := combos_spec (prune := fun r n => prune r n 0) (row := row) g1 g2
    rcases y3 with ⟨rfl, y3⟩ | y3
    · refine .inl ⟨q, y3, fun i => ?_⟩
      have := y2 i; have := g3 i; have := hr i
      simp only [List.map_nil, List.sum_nil] at *; omega
    · obtain ⟨z, z1, z2, z3⟩ := lower_without y1
      refine .inr ⟨q, _, 0, z, y3, z1, z2, fun i hi => by simp at hi, Nat.two_pow_pos _, fun i => ?_⟩
      have := y2 i; have := g3 i; have := hr i; have := z3 i; omega
  induction n generalizing needs row l with
  | zero =>
    match needs with
    | 0 => simpa only [covers] using free hl len hr
    | m + 1 =>
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.succ_ne_zero m)
      obtain ⟨x, hx, -⟩ := cover i hi
      have := List.length_pos_of_mem hx; omega
  | succ n ih =>
    match hn : needs with
    | 0 => simpa only [covers] using free hl len hr
    | m + 1 =>
      obtain ⟨i, hi⟩ := lowest_bit (Nat.succ_ne_zero m)
      have h1 : (m + 1).testBit i = true := by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1
      obtain ⟨x, hx, h2⟩ := cover i h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨y, y1, y2, y3⟩ := hb x (hl x hx).1 (hl x hx).2
      have hl' : ∀ z ∈ l.eraseIdx k, z ∈ S.stones ∧ z.lacks avoid = true := fun z hz => hl z (List.mem_of_mem_eraseIdx hz)
      have len' : (l.eraseIdx k).length ≤ n := by rw [List.length_eraseIdx, ite_eq_left hlt]; omega
      have hr' (i : Fin K) : r[i] ≤ (row.add y.2)[i] + ((l.eraseIdx k).map (·.row[i])).sum := by
        have := hr i
        rw [sum_eraseIdx (f := (·.row[i])) hk] at this
        have := y3 i
        rw [Row.add_get]; omega
      have cover' := covered_less hk cover
      have lt' : m + 1 - ((m + 1) &&& x.has) < 2 ^ S.order.length := by omega
      by_cases hp : prune (row.add y.2) n (m + 1 - ((m + 1) &&& x.has)) = true
      · exact .inr ⟨_, _, _, _, hp, hl', len', cover', lt', hr'⟩
      · refine (ih cover' lt' hl' len' hr' free).imp (fun ⟨q, q1, q2⟩ => ⟨q, ?_, q2⟩) id
        unfold covers
        refine List.mem_flatMap.mpr ⟨y, y1, ?_⟩
        dsimp only
        rw [y2, ite_eq_right fun e => ?_, ite_eq_right hp]
        · exact q1
        · have := congrArg (·.testBit i) e
          simp only [Nat.testBit_and x.has, h2, Bool.true_and, Nat.zero_testBit] at this
          rw [hi] at this; cases this

theorem exact_spec {S : Setup K} (right : S.Right) {m : Make K} {prune : Row K → Nat → Bool} {l : List (Stone K)} {r : Row K}
    (h1 : r = slotRow S.site S.rules (m.worn (l.map (·.jewel)))) (h2 : Fits S.stones m.avoid r m.row m.sockets l) :
    (∃ q ∈ fillExactly S.site S.rules S.stones prune m, r = q) ∨ ∃ (q : Row K) (n : Nat) (G : List (Row K)), prune q n = true ∧ (∀ g ∈ G, g ∈ topRows (S.stones.map (·.row))) ∧
      G.length ≤ n ∧ ∀ i : Fin K, r[i] ≤ q[i] + (G.map (·[i])).sum := by
  -- a jewel that is hopeless as the first one
  by_cases bad : ∃ x ∈ l, prune (m.row.add x.row) (m.sockets - 1) = true
  · obtain ⟨x, hx, hb⟩ := bad
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have hlt := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨G, g1, g2, g3⟩ := lift (l := l.eraseIdx j) fun y hy => (h2.1 y (List.mem_of_mem_eraseIdx hy)).1
    refine .inr ⟨_, _, G, hb, g1, ?_, fun i => ?_⟩
    · rw [g2, List.length_eraseIdx, ite_eq_left hlt]; have := h2.2.1; omega
    · have := h2.2.2 i
      rw [sum_eraseIdx (f := (·.row[i])) hj] at this
      have := g3 i
      rw [Row.add_get]; omega
  · have there : ∀ x ∈ l, ∃ y ∈ distinctStats (S.stones.filter fun x => x.lacks m.avoid && !prune (m.row.add x.row) (m.sockets - 1)),
        y.stats = x.stats ∧ y.row = x.row := fun x hx => by
      obtain ⟨h4, h5⟩ := h2.1 x hx
      obtain ⟨y, y1, y2⟩ := distinct_spec (l := S.stones.filter fun x => x.lacks m.avoid && !prune (m.row.add x.row) (m.sockets - 1)) (x := x)
        (List.mem_filter.mpr ⟨h4, by simpa [h5] using fun e => bad ⟨x, hx, e⟩⟩)
      have := (right y (List.mem_filter.mp (distinct_sub y1)).1).2.1
      exact ⟨y, y1, y2, by rw [this, (right x h4).2.1, y2]⟩
    rcases orders_spec (prune := prune) (make := fun js => S.rules.map fun r => r.value (fun s => (slotWith S.site (m.worn []) (S.site.items[m.item]?.map (frame S.site (m.worn []) m.sockets)) js)[s]) + r.count m.item) there h2.2.1 (js := []) (row := m.row) with
      ⟨zs, z1, z2, z3⟩ | ⟨q, n, ys, y1, y2, y3, y4⟩
    · refine .inl ⟨_, z3, ?_⟩
      have same : l.map (·.stats) = (l.map (·.jewel)).map fun j => .ofFn (jewelTenths S.site j) := by
        rw [List.map_map]
        exact List.map_congr_left fun x hx => (right x (h2.1 x hx).1).1
      rw [h1, List.nil_append, z2, same, rowWith_eq]
    · obtain ⟨G, g1, g2, g3⟩ := lift (l := ys) fun y hy => (h2.1 y (y2 y hy)).1
      refine .inr ⟨q, n, G, y1, g1, by omega, fun i => ?_⟩
      have := y4 i
      have := h2.2.2 i
      have := g3 i
      omega

theorem setup_fill {S : Setup K} (right : S.Right) {m : Make K} {exact : Bool} {lanes : List (Int × Lane K)} (hx : ∀ x ∈ lanes, ∀ i : Fin K, 0 ≤ x.2.price[i])
    {l : List (Stone K)} {r : Row K} (h1 : r = slotRow S.site S.rules (m.worn (l.map (·.jewel)))) (h2 : Fits S.stones m.avoid r m.row m.sockets l)
    (h3 : ∀ s ∈ m.needs, ∃ x ∈ l, x.stats[s] ≠ 0) :
    (∃ q ∈ S.fill S.classes (topRows (S.stones.map (·.row))) (S.without m.avoid) m exact lanes, ∀ i : Fin K, r[i] ≤ q[i]) ∨ ∃ x ∈ lanes, x.1 + x.2.price.worth r < 0 := by
  have top {l : List (Row K)} (h : ∃ q ∈ l, ∀ i : Fin K, r[i] ≤ q[i]) : ∃ q ∈ topRows l, ∀ i : Fin K, r[i] ≤ q[i] := by
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨t, t1, t2⟩ := top_spec h1
    exact ⟨t, t1, fun i => Int.le_trans (h2 i) (t2 i)⟩
  unfold Setup.fill
  cases exact with
  | true =>
    simp only [ite_true]
    refine (exact_spec right h1 h2).imp (fun ⟨q, q1, q2⟩ => top ⟨q, q1, fun i => by rw [q2]; exact Int.le_refl _⟩) fun ⟨q, n, G, p1, p2, p3, p4⟩ => ?_
    obtain ⟨y, hy, hlt⟩ := List.any_eq_true.mp p1
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
    refine ⟨x, hx', ?_⟩
    have hlt := of_decide_eq_true hlt
    dsimp only at hlt
    generalize hs : max 0 (most ((topRows (S.stones.map (·.row))).map fun g => (x.2.price.worth g, ()))) = socket at hlt
    have h4 := worth_mono (hx x hx') (x := r) (y := q.add (Row.sum G)) fun i => by rw [Row.add_get, sum_get]; exact p4 i
    rw [worth_add, worth_sum] at h4
    have h5 := sum_le (l := G) (f := x.2.price.worth) (g := fun _ => socket) fun g hg => by
      have := le_most (List.mem_map_of_mem (f := fun g => (x.2.price.worth g, ())) (p2 g hg))
      dsimp only at this; omega
    rw [sum_const] at h5
    have : socket * G.length ≤ socket * n := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine (covers_spec (avoid := m.avoid) ?_ h2 (covered right (fun x hx => (h2.1 x hx).1) h3) (bits_lt ..)).imp top fun ⟨q, n, needs, ks, p1, p2, p3, p4, p5, p6⟩ => ?_
    · intro x hx ha
      obtain ⟨lt, y, y1, y2⟩ := class_there right hx
      refine ⟨(x.has, y), List.mem_flatMap.mpr ⟨(S.classes.getD x.has [], x.has), ?_, ?_⟩, rfl, y2⟩
      · rw [List.mk_mem_zipIdx_iff_getElem?]
        have : x.has < S.classes.size := by simpa [Setup.classes] using lt
        simp [Array.getD_eq_getD_getElem?, this]
      · dsimp only
        split
        · exact List.mem_map_of_mem y1
        · next h => exact absurd (lacks_bits right hx ha) h
    · obtain ⟨y, hy, hlt⟩ := List.any_eq_true.mp p1
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
      refine ⟨x, hx', ?_⟩
      have hlt := of_decide_eq_true hlt
      dsimp only [Make.want] at hlt
      have h4 := worth_mono (hx x hx') (x := r) (y := q.add (Row.sum (ks.map (·.row)))) fun i => by
        rw [Row.add_get, sum_get, List.map_map]; exact p6 i
      rw [worth_add, worth_sum, List.map_map] at h4
      have h5 := stones_worth right (hx x hx') worst p2 p3 p4 p5
      simp only [Function.comp_def] at h4
      omega

/-! ## The world is sound -/

theorem once_spec [BEq α] [LawfulBEq α] {l : Array α} {x : α} (h : x ∈ l) : (once l)[(once l).idxOf x]? = some x := by
  have key (l : List α) (o : Array α) : (∀ y ∈ o, y ∈ l.foldl (fun o x => if o.contains x then o else o.push x) o) ∧ ∀ y ∈ l, y ∈ l.foldl (fun o x => if o.contains x then o else o.push x) o := by
    induction l generalizing o with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (if o.contains a then o else o.push a)
      refine ⟨fun y hy => h1 y ?_, fun y hy => ?_⟩
      · split
        · exact hy
        · exact Array.mem_push_of_mem _ hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · refine h1 y ?_
          split
          · next h => simpa using h
          · exact Array.mem_push_self
        · exact h2 y hy
  have : x ∈ once l := by
    unfold once
    rw [← Array.foldl_toList]
    exact (key l.toList #[]).2 x (by simpa using h)
  obtain ⟨o, ho⟩ : ∃ o : List α, once l = o.toArray := ⟨(once l).toList, by simp⟩
  rw [ho] at this ⊢
  have lt := List.idxOf_lt_length_of_mem (List.mem_toArray.mp this)
  rw [List.getElem?_toArray, List.idxOf_toArray, List.getElem?_eq_getElem lt, List.getElem_idxOf]

theorem step_divides {l : List (Row K)} {y : Row K} (h : y ∈ l) (k : Fin K) : (commonStep l)[k] ∣ y[k] := by
  have key (l : List (Row K)) (g : Nat) : l.foldl (fun g r => Nat.gcd g r[k].natAbs) g ∣ g ∧ ∀ y ∈ l, l.foldl (fun g r => Nat.gcd g r[k].natAbs) g ∣ y[k].natAbs := by
    induction l generalizing g with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.gcd g a[k].natAbs)
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨Nat.dvd_trans h1 (Nat.gcd_dvd_left ..), ?_⟩
      rintro x (rfl | hx)
      · exact Nat.dvd_trans h1 (Nat.gcd_dvd_right ..)
      · exact h2 x hx
  have := (key l 0).2 y h
  have e : (commonStep l)[k] = ((l.foldl (fun g r => Nat.gcd g r[k].natAbs) 0 : Nat) : Int) := by simp [commonStep]
  rw [e]
  exact Int.ofNat_dvd_left.mpr this

theorem lift_class {S : Setup K} (right : S.Right) {l : List (Stone K)} (h : ∀ x ∈ l, x ∈ S.stones) :
    ∃ L : List (Stone K × Row K), L.map (·.1) = l ∧ ∀ y ∈ L, y.2 ∈ S.classes.getD y.1.has [] ∧ ∀ i : Fin K, y.1.row[i] ≤ y.2[i] := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨L, h1, h2⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨-, y, h3⟩ := class_there right (h x (by simp))
    exact ⟨(x, y) :: L, by simp [h1], fun z hz => (List.mem_cons.mp hz).elim (fun e => by rw [e]; exact h3) (h2 z)⟩

theorem world_row (S : Setup K) (need : Row K) {pieces : Array (Make K)} {i : Nat} {m : Make K} (h : pieces[i]? = some m) : (S.world need pieces).row i = m.row := by
  simp [World.row, Setup.world, Array.getD_eq_getD_getElem?, h]

theorem world_sockets (S : Setup K) (need : Row K) {pieces : Array (Make K)} {i : Nat} {m : Make K} (h : pieces[i]? = some m) : (S.world need pieces).sockets.getD i 0 = m.sockets := by
  simp [Setup.world, Array.getD_eq_getD_getElem?, h]

theorem world_filling (S : Setup K) (need : Row K) {pieces : Array (Make K)} {i : Nat} {m : Make K} (h : pieces[i]? = some m) (p : Row K) :
    ((S.world need pieces).lane p).filling (S.world need pieces) i = Want.worth worst m.sockets (ways (2 ^ S.order.length) m.sockets (bits (· ∈ m.needs) S.order))
      (atLeast S.order.length (tops S.classes worst p) worst (bits (some · = m.avoid) S.order)) := by
  have h1 := once_spec (l := pieces.map (·.want S.order)) (x := m.want S.order) (Array.mem_map_of_mem (Array.mem_of_getElem? h))
  have h2 := once_spec (l := (once (pieces.map (·.want S.order))).map (·.avoid)) (x := (m.want S.order).avoid) (Array.mem_map_of_mem (Array.mem_of_getElem? h1))
  simp only [Lane.filling, World.lane, Setup.world, jewelWorths, Array.getD_eq_getD_getElem?, Array.getElem?_map, h, h1, h2, Option.map_some, Option.getD_some]
  rfl

theorem world_clash {S : Setup K} {need : Row K} {pieces : Array (Make K)} {l : List Nat} {f : Nat → Bool} {i : Nat} (hf : (S.world need pieces).clash l = some f) (hi : f i = true) :
    ¬ S.Agree pieces (i :: l) := by
  rintro ⟨x, y, len, hx, hy, all⟩
  simp only [Setup.world] at hf
  split at hf
  · cases hf
  cases hf
  dsimp only at hi
  split at hi
  · cases hi
  next k hk =>
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hk hi
  match hm : pieces[i]? with
  | none => rw [hm] at hk; simp at hk
  | some m =>
    rw [hm] at hk
    simp only [Option.map_some, Option.getD_some] at hk
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
    have there := once_spec (l := (pieces.map (·.ability)).filterMap id) (x := a) (Array.mem_filterMap.mpr ⟨some a, by rw [← ha]; exact Array.mem_map_of_mem (Array.mem_of_getElem? hm), rfl⟩)
    rw [there] at hi
    refine clash_spec hi len hx hy fun b hb => ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact all i (by simp) m hm b ha
    · obtain ⟨j, hj, e⟩ := List.mem_filterMap.mp hb
      match hn : pieces[j]? with
      | none => simp [hn] at e
      | some n => exact all j (by simp [hj]) n hn b (by simpa [hn] using e)

/-- Everything `Closed.lean` asks for. -/
def Setup.sound (S : Setup K) (right : S.Right) (need : Row K) (pieces : Array (Make K)) : Sound (S.world need pieces) where
  holds := S.Holds pieces
  fit := S.Agree pieces
  covered {i r} h := by
    obtain ⟨m, l, h1, h2, h3, -⟩ := h
    have there := fun x hx => (h2.1 x hx).1
    obtain ⟨L, l1, l2⟩ := lift_class right there
    refine ⟨Row.sum (L.map (·.2)), fun k => ?_, fun k => ?_, fun p hp => ?_⟩
    · rw [world_row S need h1, sum_get, List.map_map]
      have := h2.2.2 k
      rw [← l1, List.map_map] at this
      have := sum_le (l := L) (f := fun y => y.1.row[k]) (g := fun y => y.2[k]) fun y hy => (l2 y hy).2 k
      simp only [Function.comp_def] at *; omega
    · rw [sum_get, List.map_map]
      clear l1
      induction L with
      | nil => simp
      | cons y L ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Int.dvd_add ?_ (ih fun z hz => l2 z (by simp [hz]))
        refine step_divides (l := topRows (S.stones.map (·.row)) ++ S.classes.toList.flatMap id) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨S.classes.getD y.1.has [], ?_, (l2 y (by simp)).1⟩)) k
        have := (l2 y (by simp)).1
        rw [Array.getD_eq_getD_getElem?] at this ⊢
        match hc : S.classes[y.1.has]? with
        | none => rw [hc] at this; simp at this
        | some c => simpa using Array.mem_of_getElem? hc
    · rw [world_filling S need h1, worth_sum, List.map_map]
      refine want_worth (has := fun y : Stone K × Row K => y.1.has) (g := fun y => p.worth y.2) (classes_size ..) worst (fun y hy => ?_) ?_ (fun i hi => ?_) (bits_lt ..)
      · have hx : y.1 ∈ l := by rw [← l1]; exact List.mem_map_of_mem hy
        exact ⟨(class_there right (there _ hx)).1, lacks_bits right (there _ hx) (h2.1 _ hx).2, tops_spec (l2 y hy).1 worst p⟩
      · have := h2.2.1; rw [← l1, List.length_map] at this; exact this
      · obtain ⟨x, hx, e⟩ := covered right there h3 i hi
        rw [← l1] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨y, hy, e⟩
  jewels {i r} h := by
    obtain ⟨m, l, h1, h2, -, -⟩ := h
    obtain ⟨G, g1, g2, g3⟩ := lift fun x hx => (h2.1 x hx).1
    refine ⟨G, g1, by rw [g2, world_sockets S need h1]; exact h2.2.1, fun k => ?_⟩
    rw [world_row S need h1]
    have := g3 k; have := h2.2.2 k; omega
  whole _ hg k := step_divides (List.mem_append_left _ hg) k
  fewer h sub := by
    obtain ⟨x, y, h1, h2, h3, h4⟩ := h
    exact ⟨x, y, h1, h2, h3, fun i hi => h4 i (sub i hi)⟩
  clash := world_clash
  fill {exact i r lanes} hx h := by
    obtain ⟨m, l, h1, h2, h3, h4⟩ := h
    simp only [Setup.world]
    split at h4
    · next h0 => exact .inl ⟨.zero, by rw [ite_eq_left h0]; exact List.mem_singleton.mpr rfl, fun k => by rw [h4]; exact Int.le_refl _⟩
    · next h0 =>
      rw [ite_eq_right h0, h1]
      have there := once_spec (l := pieces.map (·.avoid)) (x := m.avoid) (Array.mem_map_of_mem (Array.mem_of_getElem? h1))
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, there, Option.map_some, Option.getD_some]
      exact setup_fill right (fun x hx' => (hx x hx').1) h4 h2 h3

end BuildProof
