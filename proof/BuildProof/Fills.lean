import BuildProof.Pieces
/-!
# Filling the sockets

This makes a `World` out of pieces and jewels, and proves that it is `Sound`. Jewels matter in two ways. For the prices
it is enough to know how good they can be. But when a case can only just not be closed, the checker has to go through all
ways to fill the sockets of a piece. That can be done with the bounds from `Rows.lean`, or with the exact stats that the
site shows.
-/

namespace BuildProof

variable {K : Nat}

/-- A jewel with its stats in tenths and with what it brings for each rule. -/
structure Stone (K : Nat) where
  jewel : Jewel
  stats : Vector Int 12
  row : Row K

/-- What the fills depend on. `stones`: the jewels that can be part of a build that is good enough. -/
structure Setup (K : Nat) where
  site : Site
  rules : Vector Rule K
  stones : List (Stone K)
  magics : Option (List Nat)
  styles : Option (List Nat)

def Stone.lacks (x : Stone K) (avoid : Option Stat) : Bool := avoid.all fun s => x.stats[s] = 0

/-! ## Jewels that a piece needs -/

/-- The jewels that bring some of these stats, without those that others beat. -/
def picks (stones : List (Stone K)) (needs : List Stat) (avoid : Option Stat) : List (Stone K) :=
  thin (fun y x => needs.all (fun s => x.stats[s] = 0 || y.stats[s] ≠ 0) && x.row.atMost y.row)
    (stones.filter fun x => x.lacks avoid && needs.any fun s => x.stats[s] ≠ 0)

/-- All ways to get the stats `needs` from jewels: how many sockets are left, and what the piece brings then. `far`: is
this hopeless? -/
def expand (l : List (Stone K)) (far : Row K → Nat → Bool) : Nat → List Stat → Row K → List (Nat × Row K)
  | n, [], r => [(n, r)]
  | 0, _ :: _, _ => []
  | n + 1, s :: needs, r => l.flatMap fun x =>
    if x.stats[s] = 0 then [] else
    let r := r.add x.row
    if far r n then [] else expand l far n (needs.filter fun t => x.stats[t] = 0) r

/-- The candidates that a piece makes. `chosen`: the jewels that can get it what it needs, which is what `picks` gives. -/
def Make.cands (chosen : List (Stone K)) (far : Row K → Nat → Bool) (m : Make K) : List (Cand K) :=
  let cand (x : Nat × Row K) : Cand K := ⟨some m.family, m.ability, x.1, x.2, some m⟩
  match m.needs with
  | [] => [cand (m.sockets, m.row)]
  | needs => (thin (fun y x => x.1 ≤ y.1 && x.2.atMost y.2) (expand chosen far m.sockets needs m.row)).map cand

/-- `l` are jewels that can be on this piece, at most `n` of them, and together with `row` they bring `r`. -/
def Fits (stones : List (Stone K)) (avoid : Option Stat) (r row : Row K) (n : Nat) (l : List (Stone K)) : Prop :=
  (∀ x ∈ l, x ∈ stones ∧ x.lacks avoid = true) ∧ l.length ≤ n ∧ ∀ i : Fin K, r[i] ≤ row[i] + (l.map (·.row[i])).sum

theorem pick_spec {stones : List (Stone K)} {needs : List Stat} {avoid : Option Stat} {x : Stone K} (hx : x ∈ stones) (ha : x.lacks avoid = true)
    {s : Stat} (hs : s ∈ needs) (h0 : x.stats[s] ≠ 0) :
    ∃ y ∈ picks stones needs avoid, (∀ t ∈ needs, x.stats[t] ≠ 0 → y.stats[t] ≠ 0) ∧ ∀ i : Fin K, x.row[i] ≤ y.row[i] := by
  obtain ⟨y, h1, h2⟩ := thin_spec (better := fun y x : Stone K => needs.all (fun s => x.stats[s] = 0 || y.stats[s] ≠ 0) && x.row.atMost y.row)
    (fun x => by
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨fun s _ => Decidable.em _, atMost_iff.mpr fun _ => Int.le_refl _⟩)
    (fun x y z h1 h2 => by
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
      refine ⟨fun s hs => ?_, atMost_iff.mpr fun i => Int.le_trans (atMost_iff.mp h2.2 i) (atMost_iff.mp h1.2 i)⟩
      rcases h2.1 s hs with h | h
      · exact .inl h
      · rcases h1.1 s hs with h' | h'
        · exact absurd h' h
        · exact .inr h')
    (stones.filter fun x => x.lacks avoid && needs.any fun s => x.stats[s] ≠ 0)
    (List.mem_filter.mpr ⟨hx, by simp only [ha, Bool.true_and, List.any_eq_true, decide_eq_true_eq]; exact ⟨s, hs, h0⟩⟩)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  exact ⟨y, h1, fun t ht h => (h2.1 t ht).resolve_left h, atMost_iff.mp h2.2⟩

theorem expand_spec {stones : List (Stone K)} {all : List Stat} {avoid : Option Stat} {far : Row K → Nat → Bool} {r : Row K}
    (hf : ∀ row n, far row n = true → ∀ l, ¬ Fits stones avoid r row n l) {n : Nat} {needs : List Stat} (sub : ∀ s ∈ needs, s ∈ all)
    {row : Row K} {l : List (Stone K)} (h : Fits stones avoid r row n l) (hn : ∀ s ∈ needs, ∃ x ∈ l, x.stats[s] ≠ 0) :
    ∃ y ∈ expand (picks stones all avoid) far n needs row, ∃ l, Fits stones avoid r y.2 y.1 l := by
  induction n generalizing needs row l with
  | zero =>
    match needs with
    | [] => exact ⟨_, by unfold expand; exact List.mem_cons_self, l, h⟩
    | s :: _ =>
      obtain ⟨x, hx, -⟩ := hn s (by simp)
      have := List.length_pos_of_mem hx
      have := h.2.1; omega
  | succ n ih =>
    match needs with
    | [] => exact ⟨_, by unfold expand; exact List.mem_cons_self, l, h⟩
    | s :: needs =>
      obtain ⟨x, hx, h0⟩ := hn s (by simp)
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      obtain ⟨h1, h2⟩ := h.1 x hx
      obtain ⟨y, y1, y2, y3⟩ := pick_spec h1 h2 (sub s (by simp)) h0
      have less : Fits stones avoid r (row.add y.row) n (l.eraseIdx k) := by
        refine ⟨fun z hz => h.1 z (List.mem_of_mem_eraseIdx hz), ?_, fun i => ?_⟩
        · have := h.2.1
          have hlt := (List.getElem?_eq_some_iff.mp hk).1
          rw [List.length_eraseIdx, ite_eq_left hlt]; omega
        · have := h.2.2 i
          rw [sum_eraseIdx (f := (·.row[i])) hk] at this
          have := y3 i
          rw [Row.add_get]; omega
      obtain ⟨z, z1, z2⟩ := ih (needs := needs.filter fun t => y.stats[t] = 0) (fun t ht => sub t (by simp [(List.mem_filter.mp ht).1])) less fun t ht => by
        obtain ⟨t1, t2⟩ := List.mem_filter.mp ht
        have t2 := of_decide_eq_true t2
        obtain ⟨u, u1, u2⟩ := hn t (by simp [t1])
        rcases mem_eraseIdx hk u1 with rfl | u1
        · exact absurd t2 (y2 t (sub t (by simp [t1])) u2)
        · exact ⟨u, u1, u2⟩
      refine ⟨z, ?_, z2⟩
      unfold expand
      refine List.mem_flatMap.mpr ⟨y, y1, ?_⟩
      rw [ite_eq_right (y2 s (sub s (by simp)) h0)]
      dsimp only
      rw [ite_eq_right fun e => hf _ _ e _ less]
      exact z1

/-- Every way to fill a piece is a way to fill one of its candidates. -/
theorem cands_spec {stones : List (Stone K)} {far : Row K → Nat → Bool} {r : Row K} {m : Make K}
    (hf : ∀ row n, far row n = true → ∀ l, ¬ Fits stones m.avoid r row n l) {l : List (Stone K)} (h : Fits stones m.avoid r m.row m.sockets l)
    (hn : ∀ s ∈ m.needs, ∃ x ∈ l, x.stats[s] ≠ 0) :
    ∃ c ∈ m.cands (picks stones m.needs m.avoid) far, c.family = some m.family ∧ c.ability = m.ability ∧ c.make = some m ∧ ∃ l, Fits stones m.avoid r c.row c.sockets l := by
  unfold Make.cands
  dsimp only
  split
  · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, l, h⟩
  · obtain ⟨y, h1, k, h2⟩ := expand_spec (all := m.needs) hf (fun _ h => h) h hn
    obtain ⟨z, h3, h4⟩ := thin_spec (better := fun y x : Nat × Row K => x.1 ≤ y.1 && x.2.atMost y.2)
      (fun x => by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_refl _, atMost_iff.mpr fun _ => Int.le_refl _⟩)
      (fun x y z h1 h2 => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at *
        exact ⟨by omega, atMost_iff.mpr fun i => Int.le_trans (atMost_iff.mp h2.2 i) (atMost_iff.mp h1.2 i)⟩) _ h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    refine ⟨_, List.mem_map_of_mem h3, rfl, rfl, rfl, k, h2.1, Nat.le_trans h2.2.1 h4.1, fun i => ?_⟩
    have := h2.2.2 i
    have := atMost_iff.mp h4.2 i
    dsimp only; omega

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
def clash (magics styles : Option (List Nat)) (l : List (Cand K)) (p : Cand K) : Bool := match p.ability with
  | none => false
  | some n =>
    let all := n :: l.filterMap (·.ability)
    let a := demand magics (all.filterMap (·.magic)) (all.any (·.noMagic))
    let b := demand styles (all.filterMap (·.style)) (all.any (·.noStyle))
    !(a.2 && b.2 && a.1 + b.1 ≤ 2)

/-- Can someone with these magics and styles wear this? -/
structure Able (magics styles : List Nat) (n : Ability) : Prop where
  noMagic : n.noMagic = true → magics = []
  magic : ∀ m ∈ n.magic, m ∈ magics
  noStyle : n.noStyle = true → styles = []
  style : ∀ s ∈ n.style, s ∈ styles

/-- Is there a player who can wear all of these? -/
def Agree (magics styles : Option (List Nat)) (l : List (Cand K)) : Prop :=
  ∃ x y : List Nat, x.length + y.length ≤ 2 ∧ (∀ o ∈ magics, x = o) ∧ (∀ o ∈ styles, y = o) ∧ ∀ p ∈ l, ∀ n ∈ p.ability, Able x y n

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

theorem clash_spec {magics styles : Option (List Nat)} {l : List (Cand K)} {p : Cand K} (h : clash magics styles l p = true) : ¬ Agree magics styles (p :: l) := by
  rintro ⟨x, y, len, hx, hy, all⟩
  unfold clash at h
  split at h
  · simp at h
  next n hn =>
  have able : ∀ a ∈ n :: l.filterMap (·.ability), Able x y a := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact all p (by simp) a hn
    · obtain ⟨q, hq, e⟩ := List.mem_filterMap.mp ha
      exact all q (by simp [hq]) a e
  generalize n :: l.filterMap (·.ability) = as at *
  obtain ⟨a1, a2⟩ := demand_spec (used := as.filterMap (·.magic)) (no := as.any (·.noMagic)) hx (fun u hu => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hu
    exact (able a ha).magic u e) fun e => by
    obtain ⟨a, ha, e⟩ := List.any_eq_true.mp e
    exact (able a ha).noMagic e
  obtain ⟨b1, b2⟩ := demand_spec (used := as.filterMap (·.style)) (no := as.any (·.noStyle)) hy (fun u hu => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hu
    exact (able a ha).style u e) fun e => by
    obtain ⟨a, ha, e⟩ := List.any_eq_true.mp e
    exact (able a ha).noStyle e
  simp only [a1, b1, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-! ## The world -/

/-- The rows of the jewels that don't bring this stat, and one for a socket that stays empty. -/
def Setup.without (S : Setup K) (avoid : Option Stat) : List (Row K) := topRows (.zero :: (S.stones.filter (·.lacks avoid)).map (·.row))

def Setup.world (S : Setup K) (need : Row K) (entries : Group → List (Entry K)) : World K :=
  let any := Thunk.mk fun _ => S.without none
  let one := Vector.ofFn fun s : Stat => Thunk.mk fun _ => S.without (some s)
  { need, entries
    gems := topRows (S.stones.map (·.row))
    clash := clash S.magics S.styles
    fill := fun exact c prune => match c.make with
      | none => [c.row]
      | some m => topRows <|
        if exact then fillExactly S.site S.rules S.stones prune m
        else combos prune c.sockets (match m.avoid with | none => any.get | some s => one[s].get) c.row }

/-- With the right jewels, `c` brings exactly `r`. -/
def Setup.Holds (S : Setup K) (c : Cand K) (r : Row K) : Prop := match c.make with
  | none => r = c.row
  | some m => ∃ l : List (Stone K), r = slotRow S.site S.rules (m.worn (l.map (·.jewel))) ∧ Fits S.stones m.avoid r m.row m.sockets l ∧
      ∃ k, Fits S.stones m.avoid r c.row c.sockets k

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
    ∃ l : List (Stone K), (∀ x ∈ l, x ∈ S.stones) ∧ l.length ≤ G.length ∧ ∀ i : Fin K, (G.map (·[i])).sum = (l.map (·.row[i])).sum := by
  induction G with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons g G ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    rcases List.mem_cons.mp (thin_sub (h g (by simp))) with rfl | hg
    · exact ⟨l, h1, by simp only [List.length_cons]; omega, fun i => by simp only [List.map_cons, List.sum_cons, Row.zero_get, h3]; omega⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      refine ⟨x :: l, fun y hy => ?_, by simpa using h2, fun i => by simp only [List.map_cons, List.sum_cons, h3]⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (List.mem_filter.mp hx).1
      · exact h1 y hy

/-- Do the jewels have the stats and the rows they are said to have? -/
def Setup.Right (S : Setup K) : Prop := ∀ x ∈ S.stones, x.stats = .ofFn (jewelTenths S.site x.jewel) ∧ x.row = jewelRow S.rules x.stats

theorem fill_spec {S : Setup K} (right : S.Right) {need : Row K} {entries : Group → List (Entry K)} {exact : Bool} {p : Cand K} {prune : Row K → Nat → Bool} {r : Row K}
    (h : S.Holds p r) : (∃ q ∈ (S.world need entries).fill exact p prune, ∀ i : Fin K, r[i] ≤ q[i]) ∨
    ∃ (q : Row K) (n : Nat) (G : List (Row K)), prune q n = true ∧ (∀ g ∈ G, g ∈ (S.world need entries).gems) ∧ G.length ≤ n ∧
      ∀ i : Fin K, r[i] ≤ q[i] + (G.map (·[i])).sum := by
  unfold Setup.Holds at h
  match hm : p.make with
  | none =>
    rw [hm] at h; dsimp only at h
    exact .inl ⟨p.row, by simp [Setup.world, hm], fun i => by rw [h]; exact Int.le_refl _⟩
  | some m =>
    rw [hm] at h; dsimp only at h
    obtain ⟨l, h1, h2, k, h3⟩ := h
    have gemsEq : (S.world need entries).gems = topRows (S.stones.map (·.row)) := rfl
    rw [gemsEq]
    cases exact with
    | false =>
      have list : (S.world need entries).fill false p prune = topRows (combos prune p.sockets (S.without m.avoid) p.row) := by
        simp only [Setup.world, hm, Bool.false_eq_true, ite_false]
        congr 2
        match m.avoid with
        | none => rfl
        | some s => simp [Thunk.get]
      rw [list]
      obtain ⟨xs, x1, x2, x3⟩ := lift_without h3.1 h3.2.1
      obtain ⟨q, ys, y1, y2, y3⟩ := combos_spec (prune := prune) (row := p.row) x1 x2
      rcases y3 with ⟨rfl, y3⟩ | y3
      · obtain ⟨t, t1, t2⟩ := top_spec y3
        refine .inl ⟨t, t1, fun i => Int.le_trans ?_ (t2 i)⟩
        have := y2 i
        have := x3 i
        have := h3.2.2 i
        simp only [List.map_nil, List.sum_nil] at *; omega
      · obtain ⟨z, z1, z2, z3⟩ := lower_without y1
        obtain ⟨G, g1, g2, g3⟩ := lift z1
        refine .inr ⟨q, _, G, y3, g1, by omega, fun i => ?_⟩
        have := y2 i
        have := x3 i
        have := h3.2.2 i
        have := z3 i
        have := g3 i
        omega
    | true =>
      have list : (S.world need entries).fill true p prune = topRows (fillExactly S.site S.rules S.stones prune m) := by
        simp only [Setup.world, hm, ite_true]
      rw [list]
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
          have := (right y (List.mem_filter.mp (distinct_sub y1)).1).2
          exact ⟨y, y1, y2, by rw [this, (right x h4).2, y2]⟩
        rcases orders_spec (prune := prune) (make := fun js => S.rules.map fun r => r.value (fun s => (slotWith S.site (m.worn []) (S.site.items[m.item]?.map (frame S.site (m.worn []) m.sockets)) js)[s]) + r.count m.item) there h2.2.1 (js := []) (row := m.row) with
          ⟨zs, z1, z2, z3⟩ | ⟨q, n, ys, y1, y2, y3, y4⟩
        · obtain ⟨t, t1, t2⟩ := top_spec z3
          refine .inl ⟨t, t1, fun i => Int.le_trans ?_ (t2 i)⟩
          have same : l.map (·.stats) = (l.map (·.jewel)).map fun j => .ofFn (jewelTenths S.site j) := by
            rw [List.map_map]
            exact List.map_congr_left fun x hx => (right x (h2.1 x hx).1).1
          rw [h1, List.nil_append, z2, same, rowWith_eq]
          exact Int.le_refl _
        · obtain ⟨G, g1, g2, g3⟩ := lift (l := ys) fun y hy => (h2.1 y (y2 y hy)).1
          refine .inr ⟨q, n, G, y1, g1, by omega, fun i => ?_⟩
          have := y4 i
          have := h2.2.2 i
          have := g3 i
          omega

/-- Everything `Cases.lean` asks for. -/
def Setup.sound (S : Setup K) (right : S.Right) (need : Row K) (entries : Group → List (Entry K)) : Sound (S.world need entries) where
  holds := S.Holds
  agree := Agree S.magics S.styles
  covered {p r} h := by
    unfold Setup.Holds at h
    match hm : p.make with
    | none =>
      rw [hm] at h; dsimp only at h
      exact ⟨[], by simp, by simp, fun i => by rw [h]; simp⟩
    | some m =>
      rw [hm] at h; dsimp only at h
      obtain ⟨-, -, -, k, h3⟩ := h
      obtain ⟨G, g1, g2, g3⟩ := lift fun x hx => (h3.1 x hx).1
      exact ⟨G, g1, by rw [g2]; exact h3.2.1, fun i => Int.le_trans (h3.2.2 i) (by have := g3 i; omega)⟩
  fewer sub := fun ⟨x, y, h1, h2, h3, h4⟩ => ⟨x, y, h1, h2, h3, fun p hp => h4 p (sub p hp)⟩
  clash := clash_spec
  fill h := fill_spec right h
  whole _ := rfl
  whole_agree := fun ⟨x, y, h1, h2, h3, h4⟩ => ⟨x, y, h1, h2, h3, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · intro n hn; exact absurd hn (by simp [full, bare])
    · exact h4 p hp⟩

end BuildProof
