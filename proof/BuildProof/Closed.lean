import BuildProof.Rows
/-!
# The case analysis is right

`Closed` says what a closed case is: nobody can wear pieces from its open slots, with any jewels, and get what is needed.
`check_sound` proves that this is so for the case at the root of a tree if `check` says yes.
-/

namespace BuildProof

variable {K : Nat}

/-- What the numbers in a `World` have to do with the pieces. `holds i r`: with some jewels, the piece `i` brings `r`.
`fit`: can somebody wear all of these? -/
structure Sound (W : World K) where
  holds : Nat → Row K → Prop
  fit : List Nat → Prop
  covered : ∀ {i r}, holds i r → ∃ J : Row K, (∀ k : Fin K, r[k] ≤ (W.row i)[k] + J[k]) ∧ (∀ k : Fin K, W.unit[k] ∣ J[k]) ∧
    ∀ p : Row K, (∀ k : Fin K, 0 ≤ p[k]) → p.worth J ≤ (W.lane p).filling W i
  jewels : ∀ {i r}, holds i r → ∃ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) ∧ G.length ≤ W.sockets.getD i 0 ∧
    ∀ k : Fin K, r[k] ≤ (W.row i)[k] + (G.map (·[k])).sum
  whole : ∀ g ∈ W.gems, ∀ k : Fin K, W.unit[k] ∣ g[k]
  fewer : ∀ {l m}, fit l → (∀ x ∈ m, x ∈ l) → fit m
  clash : ∀ {l f i}, W.clash l = some f → f i = true → ¬ fit (i :: l)
  fill : ∀ {exact i r} {lanes : List (Int × Lane K)}, (∀ x ∈ lanes, (∀ k : Fin K, 0 ≤ x.2.price[k]) ∧ x.2 = W.lane x.2.price) → holds i r →
    (∃ q ∈ W.fill exact i lanes, ∀ k : Fin K, r[k] ≤ q[k]) ∨ ∃ x ∈ lanes, x.1 + x.2.price.worth r < 0

/-! ## Solutions of a case -/

/-- What is worn in an open slot: its place in the list there, and what it brings with its jewels. -/
structure Pick (K : Nat) where
  place : Nat
  row : Row K

def Slot.at (s : Slot) (q : Nat) : Nat := s.ids.getD q 0
def lossAt (l : List (Array Int)) (j q : Nat) : Int := (l.getD j #[]).getD q 0

/-- These can't both be worn if their keys are the same. -/
def Apart (W : World K) (i j : Nat) : Prop := W.key i = W.key j → W.key i = 0

variable {W : World K}

/-- These pieces fill the slot. -/
structure Fills (S : Sound W) (s : Slot) (ps : List (Pick K)) : Prop where
  count : ps.length = s.count
  there : ∀ p ∈ ps, p.place < s.ids.size ∧ S.holds (s.at p.place) p.row
  apart : ps.Pairwise fun p q => Apart W (s.at p.place) (s.at q.place)

def shorts (j : Nat) (l : List (Slot × List (Pick K))) : Int := (l.map fun x => (x.2.map fun p => lossAt x.1.loss j p.place).sum).sum
def brought (k : Fin K) (l : List (Slot × List (Pick K))) : Int := (l.map fun x => (x.2.map (·.row[k])).sum).sum
def names (l : List (Slot × List (Pick K))) : List Nat := l.flatMap fun x => x.2.map fun p => x.1.at p.place
def extra (W : World K) (k : Fin K) (w : List (Nat × Row K)) : Int := (w.map fun x => x.2[k] - (W.row x.1)[k]).sum

/-- A way to get everything that is needed. `w`: what is worn already. `l`: what is worn in the open slots. -/
structure Solves (S : Sound W) (c : Case K) (w : List (Nat × Row K)) (l : List (Slot × List (Pick K))) : Prop where
  worn : w.map (·.1) = c.worn
  holds : ∀ x ∈ w, S.holds x.1 x.2
  slots : l.map (·.1) = c.slots
  fills : ∀ x ∈ l, Fills S x.1 x.2
  fit : S.fit (names l ++ c.worn)
  room : ∀ (j : Nat) (a : Int), c.room[j]? = some a → shorts j l ≤ a
  enough : ∀ k : Fin K, W.need[k] ≤ c.base[k] + extra W k w + brought k l

def Closed (S : Sound W) (c : Case K) : Prop := ∀ w l, ¬ Solves S c w l

/-- This is so in every case on the way. -/
structure Slot.Good (s : Slot) : Prop where
  count : 0 < s.count
  nodup : s.ids.toList.Nodup
  sizes : ∀ a ∈ s.loss, a.size = s.ids.size
  low : ∀ (j : Nat) (a : Int), s.low[j]? = some a → ∀ q < s.ids.size, a ≤ lossAt s.loss j q

def Case.Good (c : Case K) : Prop := ∀ s ∈ c.slots, s.Good

theorem flatMap_congr {α β : Type _} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-! ## The same pieces in other places -/

/-- What was in place `q` of `s` is in place `t q` of `s'`. -/
structure Moves (s s' : Slot) (t : Nat → Nat) (ps : List (Pick K)) : Prop where
  there : ∀ p ∈ ps, t p.place < s'.ids.size
  same : ∀ p ∈ ps, s'.at (t p.place) = s.at p.place
  loss : ∀ p ∈ ps, ∀ j, lossAt s'.loss j (t p.place) = lossAt s.loss j p.place

def move (t : Nat → Nat) (ps : List (Pick K)) : List (Pick K) := ps.map fun p => ⟨t p.place, p.row⟩

theorem Moves.names {s s' : Slot} {t : Nat → Nat} {ps : List (Pick K)} (h : Moves s s' t ps) :
    ((move t ps).map fun p => s'.at p.place) = ps.map fun p => s.at p.place := by
  unfold move; rw [List.map_map]; exact List.map_congr_left fun p hp => h.same p hp

theorem Moves.shorts {s s' : Slot} {t : Nat → Nat} {ps : List (Pick K)} (h : Moves s s' t ps) (j : Nat) :
    ((move t ps).map fun p => lossAt s'.loss j p.place) = ps.map fun p => lossAt s.loss j p.place := by
  unfold move; rw [List.map_map]; exact List.map_congr_left fun p hp => h.loss p hp j

theorem move_rows (t : Nat → Nat) (ps : List (Pick K)) (k : Fin K) : ((move t ps).map (·.row[k])) = ps.map (·.row[k]) := by
  unfold move; rw [List.map_map]; rfl

theorem Moves.fills {S : Sound W} {s s' : Slot} {t : Nat → Nat} {ps : List (Pick K)} (h : Moves s s' t ps) (hc : ps.length = s'.count)
    (there : ∀ p ∈ ps, S.holds (s.at p.place) p.row) (apart : ps.Pairwise fun p q => Apart W (s.at p.place) (s.at q.place)) : Fills S s' (move t ps) where
  count := by simpa [move] using hc
  there := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨h.there q hq, by rw [h.same q hq]; exact there q hq⟩
  apart := by
    unfold move
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {p q} hp hq h' => by rw [h.same p hp, h.same q hq]; exact h') apart

/-- Every slot changes, but what the solution wears stays. -/
theorem Solves.map {S : Sound W} {c : Case K} {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    (g : Slot → Slot) (t : Slot → Nat → Nat) (hg : ∀ s, (g s).count = s.count) (hm : ∀ x ∈ l, Moves x.1 (g x.1) (t x.1) x.2) :
    Solves S { c with slots := c.slots.map g } w (l.map fun x => (g x.1, move (t x.1) x.2)) where
  worn := h.worn
  holds := h.holds
  slots := by dsimp only; rw [← h.slots, List.map_map, List.map_map]; rfl
  fills := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have f := h.fills y hy
    exact (hm y hy).fills (by rw [hg]; exact f.count) (fun p hp => (f.there p hp).2) f.apart
  fit := by
    have : BuildProof.names (l.map fun x => (g x.1, move (t x.1) x.2)) = BuildProof.names l := by
      unfold BuildProof.names
      rw [List.flatMap_map]
      exact flatMap_congr fun x hx => (hm x hx).names
    rw [this]; exact h.fit
  room := fun j a ha => by
    have : BuildProof.shorts j (l.map fun x => (g x.1, move (t x.1) x.2)) = BuildProof.shorts j l := by
      unfold BuildProof.shorts
      rw [List.map_map]
      exact congrArg _ (List.map_congr_left fun x hx => congrArg _ ((hm x hx).shorts j))
    rw [this]; exact h.room j a ha
  enough := fun k => by
    have : brought k (l.map fun x => (g x.1, move (t x.1) x.2)) = brought k l := by
      unfold brought
      rw [List.map_map]
      exact congrArg _ (List.map_congr_left fun x _ => congrArg _ (move_rows _ _ k))
    rw [this]; exact h.enough k

/-! ## Taking out what falls short -/

theorem lossAt_map (l : List (Array Int)) (keep : Array Nat) (j : Nat) {q : Nat} (hq : q < keep.size) :
    lossAt (l.map fun a => keep.map (a.getD · 0)) j q = lossAt l j keep[q] := by
  unfold lossAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? with
  | none => simp
  | some a => simp [hq]

theorem select_moves {s : Slot} {keep : Array Nat} {ps : List (Pick K)} (h : ∀ p ∈ ps, p.place < s.ids.size) (hk : ∀ p ∈ ps, p.place ∈ keep) :
    Moves s (s.select keep) (if keep.size = s.ids.size then id else fun q => keep.toList.idxOf q) ps := by
  unfold Slot.select
  split
  · exact ⟨h, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · have lt (p) (hp : p ∈ ps) : keep.toList.idxOf p.place < keep.size := by
      simpa using List.idxOf_lt_length_of_mem (Array.mem_toList_iff.mpr (hk p hp))
    have get (p) (hp : p ∈ ps) : keep[keep.toList.idxOf p.place]'(lt p hp) = p.place := by
      rw [← Array.getElem_toList]; exact List.getElem_idxOf _
    refine ⟨fun p hp => by simpa using lt p hp, fun p hp => ?_, fun p hp j => ?_⟩
    · simp only [Slot.at, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (lt p hp), get p hp, Option.map_some, Option.getD_some]
    · dsimp only
      rw [lossAt_map _ _ _ (lt p hp), get p hp]

theorem select_good {s : Slot} (h : s.Good) {keep : Array Nat} (nodup : keep.toList.Nodup) (sub : ∀ q ∈ keep, q < s.ids.size) : (s.select keep).Good := by
  unfold Slot.select
  split
  · exact h
  · refine ⟨h.count, ?_, fun a ha => ?_, fun j a ha q hq => ?_⟩
    rotate_left
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      simp
    rotate_left
    · simp only [Array.toList_map]
      refine List.Pairwise.map _ (R := fun a b => a ≠ b ∧ a < s.ids.size ∧ b < s.ids.size) (fun a b ⟨h1, h2, h3⟩ => ?_) ?_
      · intro e
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Array.getElem?_eq_getElem h3, Option.getD_some] at e
        exact h1 (h.nodup.eq_of_getElem_eq (by simpa using h2) (by simpa using h3) (by simpa using e))
      · exact List.Pairwise.imp_of_mem (fun ha hb h => ⟨h, sub _ (by simpa using ha), sub _ (by simpa using hb)⟩) nodup
    · have hq : q < keep.size := by simpa using hq
      dsimp only
      rw [lossAt_map _ _ _ hq]
      exact h.low j a ha _ (sub _ (by simp))

theorem within_sub (ls : List (Array Int)) (ms : List Int) (keep : Array Nat) : (within ls ms keep).toList.Sublist keep.toList := by
  induction ls generalizing ms keep with
  | nil => cases ms <;> exact List.Sublist.refl _
  | cons l ls ih => cases ms with
    | nil => exact List.Sublist.refl _
    | cons m ms =>
      refine (ih ms _).trans ?_
      rw [Array.toList_filter]; exact List.filter_sublist

theorem within_mem {ls : List (Array Int)} {ms : List Int} {keep : Array Nat} {q : Nat} (h : q ∈ keep)
    (hq : ∀ (j : Nat) (m : Int), ms[j]? = some m → lossAt ls j q ≤ m) : q ∈ within ls ms keep := by
  induction ls generalizing ms keep with
  | nil => cases ms <;> exact h
  | cons l ls ih => cases ms with
    | nil => exact h
    | cons m ms =>
      refine ih (Array.mem_filter.mpr ⟨h, ?_⟩) fun j m' hm => ?_
      · have := hq 0 m rfl
        simpa [lossAt] using this
      · have := hq (j + 1) m' (by simpa using hm)
        simpa [lossAt] using this

theorem left_spec {l : List Slot} {r : List Int} {j : Nat} {b : Int}
    (h : (l.foldl (fun r s => r.zipWith (fun a b => a - s.count * b) s.low) r)[j]? = some b) :
    ∃ a, r[j]? = some a ∧ (∀ s ∈ l, ∃ m, s.low[j]? = some m) ∧ b = a - (l.map fun s => (s.count : Int) * s.low.getD j 0).sum := by
  induction l generalizing r with
  | nil => exact ⟨b, h, by simp, by simp⟩
  | cons s l ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih h
    rw [List.getElem?_zipWith] at h1
    match hr : r[j]?, hm : s.low[j]? with
    | some x, some m =>
      simp only [hr, hm, Option.some.injEq] at h1
      refine ⟨x, rfl, fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨m, hm⟩
        · exact h2 t ht
      · simp only [List.map_cons, List.sum_cons, List.getD_eq_getElem?_getD, hm, Option.getD_some]
        simp only [List.getD_eq_getElem?_getD] at h3
        omega
    | none, _ => simp [hr] at h1
    | some _, none => simp [hr, hm] at h1

/-- What an open slot falls short by leaves room for what the others fall short by at least. -/
theorem short_le {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    {x : Slot × List (Pick K)} (hx : x ∈ l) {p : Pick K} (hp : p ∈ x.2) {j : Nat} {m : Int} (hm : (c.left.zipWith (· + ·) x.1.low)[j]? = some m) :
    lossAt x.1.loss j p.place ≤ m := by
  rw [List.getElem?_zipWith] at hm
  match hb : c.left[j]?, ho : x.1.low[j]? with
  | none, _ => simp [hb] at hm
  | some _, none => simp [hb, ho] at hm
  | some b, some o =>
    simp only [hb, ho, Option.some.injEq] at hm
    obtain ⟨a, h1, h2, h3⟩ := left_spec hb
    have room := h.room j a h1
    have least (y : Slot × List (Pick K)) (hy : y ∈ l) : ∃ m, y.1.low[j]? = some m ∧ ∀ q ∈ y.2, m ≤ lossAt y.1.loss j q.place := by
      have hs : y.1 ∈ c.slots := by rw [← h.slots]; exact List.mem_map_of_mem hy
      obtain ⟨m, hm⟩ := h2 y.1 hs
      exact ⟨m, hm, fun q hq => (good _ hs).low j m hm _ ((h.fills y hy).there q hq).1⟩
    have all (y : Slot × List (Pick K)) (hy : y ∈ l) : (y.1.count : Int) * y.1.low.getD j 0 ≤ (y.2.map fun q => lossAt y.1.loss j q.place).sum := by
      obtain ⟨m, h1, h2⟩ := least y hy
      have := sum_le (f := fun _ => m) h2
      rw [sum_const, (h.fills y hy).count] at this
      rw [List.getD_eq_getElem?_getD, h1, Option.getD_some, Int.mul_comm]; exact this
    have g1 := gap_le all hx
    obtain ⟨o', o1, o2⟩ := least x hx
    rw [ho, Option.some.injEq] at o1; subst o1
    have g2 := gap_le o2 hp
    rw [sum_const, (h.fills x hx).count, Int.mul_comm] at g2
    have e : (c.slots.map fun s => (s.count : Int) * s.low.getD j 0) = l.map fun y => (y.1.count : Int) * y.1.low.getD j 0 := by
      rw [← h.slots, List.map_map]; rfl
    rw [e] at h3
    unfold shorts at room
    rw [List.getD_eq_getElem?_getD, ho, Option.getD_some] at g1
    omega

theorem keep_good {s : Slot} (h : s.Good) {keep : Array Nat} (sub : keep.toList.Sublist (Array.range s.ids.size).toList) : (s.select keep).Good := by
  refine select_good h (sub.nodup (by simpa using List.nodup_range)) fun q hq => ?_
  have := sub.subset (Array.mem_toList_iff.mpr hq)
  simpa using this

theorem near_sub (s : Slot) (left : List Int) (f : Option (Nat → Bool)) : (s.near left f).toList.Sublist (Array.range s.ids.size).toList := by
  unfold Slot.near
  cases f with
  | none => exact within_sub ..
  | some f => dsimp only; rw [Array.toList_filter]; exact List.filter_sublist.trans (within_sub ..)

theorem tighten_good {c : Case K} (good : c.Good) (f : Option (Nat → Bool)) : (c.tighten f).Good := fun s hs => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact keep_good (good t ht) (near_sub ..)

theorem select_count (s : Slot) (keep : Array Nat) : (s.select keep).count = s.count := by unfold Slot.select; split <;> rfl

theorem tighten_spec {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    {f : Option (Nat → Bool)} (hf : ∀ g ∈ f, ∀ i ∈ names l, g i = false) : ∃ l', Solves S (c.tighten f) w l' := by
  refine ⟨_, h.map (fun s => s.select (s.near c.left f)) (fun s => if (s.near c.left f).size = s.ids.size then id else fun q => (s.near c.left f).toList.idxOf q)
    (fun s => select_count ..) fun x hx => select_moves (fun p hp => ((h.fills x hx).there p hp).1) fun p hp => ?_⟩
  have inside : p.place ∈ within x.1.loss (c.left.zipWith (· + ·) x.1.low) (.range x.1.ids.size) :=
    within_mem (by simpa using ((h.fills x hx).there p hp).1) fun j m hm => short_le good h hx hp hm
  cases f with
  | none => exact inside
  | some g =>
    refine Array.mem_filter.mpr ⟨inside, ?_⟩
    have := hf g rfl (x.1.at p.place) (List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem (f := fun p => x.1.at p.place) hp⟩)
    unfold Slot.at at this
    rw [this]; rfl

/-! ## Settling -/

theorem least_le {l : Array Int} {q : Nat} (hq : q < l.size) : least l ≤ l.getD q 0 := by
  have key (l : List Int) (x : Int) : l.foldl min x ≤ x ∧ ∀ y ∈ l, l.foldl min x ≤ y := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (min x a)
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro y (rfl | hy)
      · omega
      · exact h2 y hy
  unfold least
  rw [← Array.foldl_toList]
  refine (key l.toList _).2 _ ?_
  simp [hq]

/-- No solution leaves a slot empty. -/
theorem Solves.some {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l) :
    c.slots.any (·.ids.isEmpty) = false := by
  rw [List.any_eq_false]
  intro s hs e
  have pos := (good s hs).count
  rw [← h.slots] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have f := h.fills x hx
  match hp : x.2 with
  | [] => have := f.count; rw [hp] at this; simp at this; omega
  | p :: _ =>
    have := (f.there p (by simp [hp])).1
    simp only [Array.isEmpty_iff] at e
    rw [e] at this; simp at this

theorem settle_spec {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l) :
    ∃ c' l', c.settle = some c' ∧ c'.Good ∧ Solves S c' w l' := by
  unfold Case.settle
  rw [ite_eq_right (by rw [h.some good]; exact Bool.false_ne_true)]
  split
  · exact ⟨c, l, rfl, good, h⟩
  · dsimp only
    have good' : ({ c with slots := c.slots.map Slot.relow } : Case K).Good := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      have g := good t ht
      refine ⟨g.count, g.nodup, g.sizes, fun j a ha q hq => ?_⟩
      simp only [Slot.relow, List.getElem?_map, Option.map_eq_some_iff] at ha hq ⊢
      obtain ⟨b, hb, rfl⟩ := ha
      unfold lossAt
      rw [List.getD_eq_getElem?_getD, hb, Option.getD_some]
      exact least_le (by rw [g.sizes b (List.mem_of_getElem? hb)]; exact hq)
    obtain ⟨l', h'⟩ := tighten_spec (f := none) good' (h.map Slot.relow (fun _ => id) (fun _ => rfl) fun x hx =>
      ⟨fun p hp => ((h.fills x hx).there p hp).1, fun _ _ => rfl, fun _ _ _ => rfl⟩) (by simp)
    have g := tighten_good good' none
    rw [ite_eq_right (by rw [h'.some g]; exact Bool.false_ne_true)]
    exact ⟨_, l', rfl, g, h'⟩

/-! ## Prices -/

/-- Prices that are not negative, with the right numbers next to them. -/
def Lane.Good (W : World K) (x : Lane K) : Prop := (∀ k : Fin K, 0 ≤ x.price[k]) ∧ x = W.lane x.price

theorem fine_iff {c : Caps} : c.fine = true ↔ c.m2 ≤ c.m1 ∧ c.m3 ≤ c.m2 ∧ (c.f1 ≠ c.f2 ∨ c.f1 = 0) := by
  simp only [Caps.fine, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem of_fine (n : Nat) (c : Caps) : (c.of n).fine = true := by
  unfold Caps.of
  dsimp only
  generalize (if c.f1 = 0 ∨ n = 1 then ({ c with m2 := c.m1, m3 := c.m1 } : Caps) else if c.f2 = 0 ∨ n = 2 then { c with m3 := c.m2 } else c) = d
  split
  · assumption
  · exact fine_iff.mpr ⟨Int.le_refl _, Int.le_refl _, .inr rfl⟩

/-- No choice of pieces with different keys is worth more than the total. -/
theorem total_spec {c : Caps} (fine : c.fine = true) {ks : List Nat} (h : ks.Pairwise fun a b => a = b → a = 0) : (ks.map c.get).sum ≤ c.total ks.length := by
  obtain ⟨h1, h2, h3⟩ := fine_iff.mp fine
  have get (k : Nat) : c.get k = (if k ≠ 0 ∧ k = c.f1 then c.m1 - c.m3 else 0) + (if k ≠ 0 ∧ k = c.f2 then c.m2 - c.m3 else 0) + c.m3 := by
    unfold Caps.get
    by_cases a : k ≠ 0 ∧ k = c.f1
    · have : ¬ (k ≠ 0 ∧ k = c.f2) := by omega
      rw [ite_eq_left a, ite_eq_left a, ite_eq_right this]; omega
    · rw [ite_eq_right a, ite_eq_right a]; split <;> omega
  have key : ∀ ks : List Nat, (ks.Pairwise fun a b => a = b → a = 0) → (ks.map c.get).sum ≤
      (if c.f1 ∈ ks ∧ c.f1 ≠ 0 then c.m1 - c.m3 else 0) + (if c.f2 ∈ ks ∧ c.f2 ≠ 0 then c.m2 - c.m3 else 0) + ks.length * c.m3 := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      intro h
      obtain ⟨p1, p2⟩ := List.pairwise_cons.mp h
      have ih := ih p2
      have out (f : Nat) (hf : k ≠ 0 ∧ k = f) : ¬ (f ∈ ks ∧ f ≠ 0) := fun h' => hf.1 (p1 f h'.1 hf.2)
      have e (f : Nat) (z : Int) (hz : 0 ≤ z) : (if k ≠ 0 ∧ k = f then z else 0) + (if f ∈ ks ∧ f ≠ 0 then z else 0) ≤ if f ∈ k :: ks ∧ f ≠ 0 then z else 0 := by
        by_cases a : k ≠ 0 ∧ k = f
        · have b := out f a
          have : f ∈ k :: ks ∧ f ≠ 0 := by obtain ⟨a, rfl⟩ := a; exact ⟨by simp, a⟩
          simp only [ite_eq_left a, ite_eq_right b, ite_eq_left this]; omega
        · rw [ite_eq_right a]
          by_cases b : f ∈ ks ∧ f ≠ 0
          · rw [ite_eq_left b, ite_eq_left ⟨by simp [b.1], b.2⟩]; omega
          · rw [ite_eq_right b]; split <;> omega
      have e1 := e c.f1 (c.m1 - c.m3) (by omega)
      have e2 := e c.f2 (c.m2 - c.m3) (by omega)
      simp only [List.map_cons, List.sum_cons, List.length_cons, get k]
      have : ((ks.length + 1 : Nat) : Int) * c.m3 = ks.length * c.m3 + c.m3 := by rw [Int.natCast_add, Int.add_mul]; simp
      omega
  have low (f : Nat) (z : Int) (hz : 0 ≤ z) : (if f ∈ ks ∧ f ≠ 0 then z else 0) ≤ z := by split <;> omega
  have k0 := key ks h
  have l1 := low c.f1 (c.m1 - c.m3) (by omega)
  have l2 := low c.f2 (c.m2 - c.m3) (by omega)
  match ks with
  | [] => simp [Caps.total]
  | [k] =>
    have := get k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Caps.total, Caps.get]
    split
    · omega
    · split <;> omega
  | [a, b] =>
    show _ ≤ c.m1 + c.m2
    simp only [List.length_cons, List.length_nil] at k0
    omega
  | _ :: _ :: _ :: ks =>
    show _ ≤ c.m1 + c.m2 + c.m3 + ks.length * c.m1
    simp only [List.length_cons] at k0
    have : (ks.length : Int) * c.m3 ≤ ks.length * c.m1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : ((ks.length + 1 + 1 + 1 : Nat) : Int) * c.m3 = ks.length * c.m3 + 3 * c.m3 := by rw [← Int.add_mul]; congr 1
    omega

theorem filling_le {S : Sound W} {x : Lane K} (hx : x.Good W) {i : Nat} {r : Row K} (h : S.holds i r) : x.price.worth r ≤ x.worth W i := by
  obtain ⟨J, h1, -, h2⟩ := S.covered h
  have := worth_mono hx.1 (x := r) (y := (W.row i).add J) fun k => by rw [Row.add_get]; exact h1 k
  rw [worth_add] at this
  have := h2 x.price hx.1
  rw [← hx.2] at this
  unfold Lane.worth; omega

theorem over_eq (x : Lane K) (base : Row K) (worn : List Nat) : x.over W base worn = x.price.worth base - x.need + (worn.map (x.filling W)).sum := by
  have key (l : List Nat) (s : Int) : l.foldl (fun s i => s + x.filling W i) s = s + (l.map (x.filling W)).sum := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  exact key ..

theorem sum_flat {α β : Type _} (l : List α) (f : α → List β) (g : β → Int) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- What is worn and what the open slots can bring at most is worth no less than what is needed. -/
theorem over_spec {S : Sound W} {c : Case K} {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l) {x : Lane K} (hx : x.Good W) :
    0 ≤ x.over W c.base c.worn + (l.map fun y => (y.2.map fun p => x.worth W (y.1.at p.place)).sum).sum := by
  have need : x.need = x.price.worth W.need := by rw [hx.2]; rfl
  have m := worth_mono hx.1 (x := W.need) (y := (c.base.add (Row.sum (w.map fun y => y.2.sub (W.row y.1)))).add (Row.sum (l.flatMap fun y => y.2.map (·.row)))) fun k => by
    have := h.enough k
    simp only [Row.add_get, sum_get, List.map_map, sum_flat, Function.comp_def, Row.sub_get]
    exact this
  rw [worth_add, worth_add, worth_sum, worth_sum, List.map_map, sum_flat] at m
  have h1 : (w.map (x.price.worth ∘ fun y => y.2.sub (W.row y.1))).sum ≤ (c.worn.map (x.filling W)).sum := by
    rw [← h.worn, List.map_map]
    refine sum_le fun y hy => ?_
    have := filling_le hx (h.holds y hy)
    simp only [Function.comp_apply, worth_sub]
    unfold Lane.worth at this; omega
  have h2 : (l.map fun y => ((y.2.map (·.row)).map x.price.worth).sum).sum ≤ (l.map fun y => (y.2.map fun p => x.worth W (y.1.at p.place)).sum).sum := by
    refine sum_le fun y hy => ?_
    rw [List.map_map]
    exact sum_le fun p hp => filling_le hx ((h.fills y hy).there p hp).2
  rw [over_eq, need]; omega

theorem lossAt_take {a : Array Int} {l : List (Array Int)} {j q : Nat} (h : j + 1 < memory) : lossAt ((a :: l).take memory) (j + 1) q = lossAt l j q := by
  unfold lossAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_cons_succ]

theorem lossAt_new {a : Array Int} {l : List (Array Int)} {q : Nat} : lossAt ((a :: l).take memory) 0 q = a.getD q 0 := rfl

theorem take_get {a b : Int} {l : List Int} {j : Nat} (h : ((a :: l).take memory)[j]? = some b) : (j = 0 ∧ b = a) ∨ ∃ i, j = i + 1 ∧ i + 1 < memory ∧ l[i]? = some b := by
  rw [List.getElem?_take] at h
  split at h
  · cases j with
    | zero => exact .inl ⟨rfl, by simpa using h.symm⟩
    | succ i => exact .inr ⟨i, rfl, by assumption, by simpa using h⟩
  · simp at h

/-- The slot after new prices: the pieces stay where they are, and together they are worth at most `t` less what they fall short by. -/
theorem slot_price {S : Sound W} {s : Slot} (good : s.Good) {ps : List (Pick K)} (h : Fills S s ps) (x : Lane K) :
    ∃ t s', s.price W x = some (t, s') ∧ s'.Good ∧ s'.count = s.count ∧ s'.ids = s.ids ∧
      (∀ j q, j + 1 < memory → lossAt s'.loss (j + 1) q = lossAt s.loss j q) ∧
      (ps.map fun p => x.worth W (s.at p.place)).sum + (ps.map fun p => lossAt s'.loss 0 p.place).sum ≤ t := by
  unfold Slot.price
  dsimp only
  generalize Caps.best _ _ _ _ _ _ _ _ = best
  have keys : (ps.map fun p => W.key (s.at p.place)).Pairwise fun a b => a = b → a = 0 := by
    rw [List.pairwise_map]; exact h.apart
  rw [ite_eq_right]
  · refine ⟨_, _, rfl, ⟨good.count, good.nodup, fun a ha => ?_, fun j a ha q hq => ?_⟩, rfl, rfl, fun j q hj => lossAt_take hj, ?_⟩
    · rcases List.mem_cons.mp (List.mem_of_mem_take ha) with rfl | ha
      · simp
      · exact good.sizes a ha
    · dsimp only at ha hq ⊢
      rcases take_get ha with ⟨rfl, rfl⟩ | ⟨i, rfl, hi, ha⟩
      · rw [lossAt_new]; exact least_le (by simpa using hq)
      · rw [lossAt_take hi]; exact good.low i a ha q hq
    · dsimp only
      rw [← sum_add]
      have e : (ps.map fun p => x.worth W (s.at p.place) + lossAt ((s.ids.zipWith (fun i y => (best.of s.count).get (W.key i) - y) (s.ids.map (x.worth W)) :: s.loss).take memory) 0 p.place)
          = (ps.map fun p => W.key (s.at p.place)).map (best.of s.count).get := by
        rw [List.map_map]
        refine List.map_congr_left fun p hp => ?_
        have lt := (h.there p hp).1
        rw [lossAt_new]
        simp only [Function.comp_apply, Slot.at, Array.getD_eq_getD_getElem?, Array.getElem?_zipWith, Array.getElem?_map, Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
        omega
      rw [e, ← h.count]
      have := total_spec (of_fine s.count best) keys
      simpa [h.count] using this
  · intro all
    have all (p : Pick K) (hp : p ∈ ps) : W.key (s.at p.place) ≠ 0 ∧ (1 < s.count ∧ W.key (s.at p.place) = best.f1 ∨ 2 < s.count ∧ W.key (s.at p.place) = best.f2) := by
      have lt := (h.there p hp).1
      have := Array.all_eq_true.mp all p.place lt
      simp only [Slot.at, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt, Option.getD_some]
      simpa using this
    have pos := good.count
    have count := h.count
    clear h
    rcases ps with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩
    · simp at count; omega
    · have := all p (by simp); simp at count; omega
    · have := all p (by simp); have := all q (by simp)
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at keys
      have := keys.1 _ (.inl rfl)
      simp at count; omega
    · have := all p (by simp); have := all q (by simp); have := all r (by simp)
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at keys
      have := keys.1 _ (.inl rfl); have := keys.1 _ (.inr (.inl rfl)); have := keys.2.1 _ (.inl rfl)
      omega

theorem mapM_some {α β : Type _} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]; rfl

theorem price_spec {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    {x : Lane K} (hx : x.Good W) : ∃ c' l', c.price W x = some c' ∧ c'.Good ∧ Solves S c' w l' := by
  have slot (y : Slot × List (Pick K)) (hy : y ∈ l) := slot_price (good y.1 (by rw [← h.slots]; exact List.mem_map_of_mem hy)) (h.fills y hy) x
  let g (s : Slot) : Int × Slot := (s.price W x).getD (0, s)
  have each (y : Slot × List (Pick K)) (hy : y ∈ l) : y.1.price W x = some (g y.1) ∧ (g y.1).2.Good ∧ (g y.1).2.count = y.1.count ∧ (g y.1).2.ids = y.1.ids ∧
      (∀ j q, j + 1 < memory → lossAt (g y.1).2.loss (j + 1) q = lossAt y.1.loss j q) ∧
      (y.2.map fun p => x.worth W (y.1.at p.place)).sum + (y.2.map fun p => lossAt (g y.1).2.loss 0 p.place).sum ≤ (g y.1).1 := by
    obtain ⟨t, s', h1, h2⟩ := slot y hy
    have : g y.1 = (t, s') := by simp only [g, h1, Option.getD_some]
    rw [this]; exact ⟨h1, h2⟩
  have all : c.slots.mapM (Slot.price W x) = some (c.slots.map g) := mapM_some fun s hs => by
    rw [← h.slots] at hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    exact (each y hy).1
  refine ⟨_, l.map fun y => ((g y.1).2, y.2), by unfold Case.price; rw [all]; rfl, fun s hs => ?_, ?_⟩
  · dsimp only at hs
    rw [List.map_map, ← h.slots, List.map_map] at hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    exact (each y hy).2.1
  · have at_ (y : Slot × List (Pick K)) (hy : y ∈ l) (q : Nat) : (g y.1).2.at q = y.1.at q := by unfold Slot.at; rw [(each y hy).2.2.2.1]
    refine ⟨h.worn, h.holds, ?_, fun z hz => ?_, ?_, fun j a ha => ?_, fun k => ?_⟩
    · dsimp only; rw [← h.slots, List.map_map, List.map_map, List.map_map]; rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have f := h.fills y hy
      obtain ⟨-, -, e1, e2, -⟩ := each y hy
      refine ⟨f.count.trans e1.symm, fun p hp => ?_, ?_⟩
      · dsimp only; rw [at_ y hy, e2]; exact f.there p hp
      · simp only [at_ y hy]; exact f.apart
    · have : names (l.map fun y => ((g y.1).2, y.2)) = names l := by
        unfold names; rw [List.flatMap_map]
        exact flatMap_congr fun y hy => by simp only [at_ y hy]
      rw [this]; exact h.fit
    · rcases take_get ha with ⟨rfl, rfl⟩ | ⟨i, rfl, hi, ha⟩
      · have o := over_spec h hx
        have := sum_le (l := l) fun y hy => (each y hy).2.2.2.2.2
        rw [sum_add] at this
        have e : ((c.slots.map g).map (·.1)).sum = (l.map fun y => (g y.1).1).sum := by rw [← h.slots, List.map_map, List.map_map]; rfl
        unfold shorts
        rw [List.map_map, e]
        simp only [Function.comp_def]; omega
      · have : shorts (i + 1) (l.map fun y => ((g y.1).2, y.2)) = shorts i l := by
          unfold shorts
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp_apply]
          congr 1
          exact List.map_congr_left fun p _ => (each y hy).2.2.2.2.1 i p.place hi
        rw [this]; exact h.room i a ha
    · have : brought k (l.map fun y => ((g y.1).2, y.2)) = brought k l := by unfold brought; rw [List.map_map]; rfl
      rw [this]; exact h.enough k

/-! ## One more piece -/

theorem findPlace_spec {l : Array Nat} {i q p : Nat} (h : p < l.size) (e : l[p] = i) (hq : q ≤ p) : ∃ r, findPlace l i q = some r ∧ ∃ h : r < l.size, l[r] = i := by
  fun_induction findPlace l i q with
  | case1 q lt e' => exact ⟨q, rfl, lt, e'⟩
  | case2 q lt ne ih => exact ih (by
      have : q ≠ p := fun h' => ne (by subst h'; exact e)
      omega)
  | case3 q lt => omega

theorem sum_set {α : Type _} {f : α → Int} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) (z : α) :
    ((l.set k z).map f).sum = f z + ((l.eraseIdx k).map f).sum := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, ih h]; omega

theorem map_eraseIdx {α β : Type _} (f : α → β) (l : List α) (k : Nat) : (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => simp only [List.eraseIdx_cons_succ, List.map_cons, ih]

theorem perm_eraseIdx {α : Type _} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : (x :: l.eraseIdx k).Perm l := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp at h; subst h; exact List.Perm.refl _
    | succ k => exact (List.Perm.swap ..).trans ((ih (by simpa using h)).cons a)

theorem keep_filter (s : Slot) (ok : Nat → Bool) : ((Array.range s.ids.size).filter ok).toList.Sublist (Array.range s.ids.size).toList := by
  rw [Array.toList_filter]; exact List.filter_sublist

theorem set_good {c : Case K} (good : c.Good) {k : Nat} {s : Slot} (h : s.Good) : ({ c with slots := c.slots.set k s } : Case K).Good := fun t ht => by
  rcases List.mem_or_eq_of_mem_set ht with ht | rfl
  · exact good t ht
  · exact h

theorem put_good {c : Case K} (good : c.Good) {k : Nat} {s : Slot} (hs : c.slots[k]? = some s) (i q : Nat) : (c.put W k s i q).Good := fun t ht => by
  dsimp only [Case.put] at ht
  split at ht
  · exact good t (List.mem_of_mem_eraseIdx ht)
  · rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact good t ht
    · have g := keep_good (good s (List.mem_of_getElem? hs)) (keep_filter s fun r => W.key i = 0 || W.key (s.ids.getD r 0) ≠ W.key i)
      exact ⟨by dsimp only; omega, g.nodup, g.sizes, g.low⟩

theorem wear_good {c : Case K} (good : c.Good) {k : Nat} {s : Slot} (hs : c.slots[k]? = some s) (i q : Nat) : (c.wear W k s i q).Good :=
  tighten_good (put_good good hs i q) _

theorem wear_spec {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    {k : Nat} {s : Slot} (hs : c.slots[k]? = some s) {ps : List (Pick K)} (hl : l[k]? = some (s, ps)) {p : Pick K} (hp : p ∈ ps) {i q : Nat}
    (hi : s.at p.place = i) (hq : findPlace s.ids i 0 = some q) : ∃ w' l', Solves S (c.wear W k s i q) w' l' := by
  have gs := good s (List.mem_of_getElem? hs)
  have f := h.fills _ (List.mem_of_getElem? hl)
  dsimp only at f
  have lt := (f.there p hp).1
  -- the piece is where it was found
  have place : q = p.place := by
    have e : s.ids[p.place] = i := by rw [← hi]; simp [Slot.at, lt]
    obtain ⟨r, h1, h2, h3⟩ := findPlace_spec lt e (Nat.zero_le _)
    rw [hq, Option.some.injEq] at h1; subst h1
    exact gs.nodup.eq_of_getElem_eq (by simpa using h2) (by simpa using lt) (by simpa using h3.trans e.symm)
  subst place
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hp
  let ps' := ps.eraseIdx m
  have sub : ∀ r ∈ ps', r ∈ ps := fun r hr => List.mem_of_mem_eraseIdx hr
  have len : ps'.length + 1 = s.count := by
    have := (perm_eraseIdx hm).length_eq
    rw [List.length_cons, f.count] at this; exact this
  have far : ∀ r ∈ ps', Apart W (s.at p.place) (s.at r.place) := by
    have := ((perm_eraseIdx hm).pairwise_iff (R := fun p q => Apart W (s.at p.place) (s.at q.place)) (fun {x y} h e => by
      have := h e.symm; unfold Apart at h; omega)).mpr f.apart
    exact (List.pairwise_cons.mp this).1
  let keep := (Array.range s.ids.size).filter fun r => W.key i = 0 || W.key (s.ids.getD r 0) ≠ W.key i
  let t := if keep.size = s.ids.size then id else fun q => keep.toList.idxOf q
  have mv : Moves s (s.select keep) t ps' := select_moves (fun r hr => (f.there r (sub r hr)).1) fun r hr => by
    refine Array.mem_filter.mpr ⟨by simpa using (f.there r (sub r hr)).1, ?_⟩
    have := far r hr
    unfold Apart Slot.at at this
    rw [show s.ids.getD p.place 0 = i from hi] at this
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq]
    omega
  let s' : Slot := { s.select keep with count := s.count - 1 }
  let l0 := if s.count ≤ 1 then l.eraseIdx k else l.set k (s', move t ps')
  -- sums over the slots
  have sums (F : Slot × List (Pick K) → Int) (z : Int) (h1 : F (s, ps) = z + F (s', move t ps')) (h0 : ps' = [] → F (s, ps) = z) :
      (l.map F).sum = z + (l0.map F).sum := by
    have e := sum_eraseIdx (f := F) hl
    by_cases one : s.count ≤ 1
    · have : ps' = [] := List.eq_nil_of_length_eq_zero (by omega)
      have := h0 this
      simp only [l0, one, ite_true]; omega
    · simp only [l0, one, ite_false]; rw [sum_set hl]; omega
  have there : ∀ y ∈ l0, y ∈ l ∨ y = (s', move t ps') ∧ ¬ s.count ≤ 1 := fun y hy => by
    by_cases one : s.count ≤ 1
    · simp only [l0, one, ite_true] at hy; exact .inl (List.mem_of_mem_eraseIdx hy)
    · simp only [l0, one, ite_false] at hy
      exact (List.mem_or_eq_of_mem_set hy).imp id fun h => ⟨h, one⟩
  have mem_names : i ∈ names l := List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hl, List.mem_map.mpr ⟨p, hp, hi⟩⟩
  have some_names : ∀ x ∈ names l0, x ∈ names l := fun x hx => by
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    rcases there y hy with hy | ⟨rfl, -⟩
    · exact List.mem_flatMap.mpr ⟨y, hy, hx⟩
    · have : x ∈ (move t ps').map fun p => (s.select keep).at p.place := hx
      rw [mv.names] at this
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp this
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hl, List.mem_map.mpr ⟨r, sub r hr, rfl⟩⟩
  have fit : S.fit (names l0 ++ i :: c.worn) := S.fewer h.fit fun x hx => by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | rfl | hx
    · exact .inl (some_names x hx)
    · exact .inl mem_names
    · exact .inr hx
  have sol : Solves S (c.put W k s i p.place) ((i, p.row) :: w) l0 := by
    unfold Case.put
    refine ⟨by simp only [List.map_cons, h.worn], fun x hx => ?_, ?_, fun y hy => ?_, fit, fun j a ha => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · dsimp only; rw [← hi]; exact (f.there p hp).2
      · exact h.holds x hx
    · by_cases one : s.count ≤ 1
      · simp only [l0, one, ite_true, map_eraseIdx, h.slots]
      · simp only [l0, one, ite_false, List.map_set, h.slots]; rfl
    · rcases there y hy with hy | ⟨rfl, -⟩
      · exact h.fills y hy
      · have : Moves s s' t ps' := ⟨mv.there, mv.same, mv.loss⟩
        exact this.fills (by show ps'.length = s.count - 1; omega) (fun r hr => (f.there r (sub r hr)).2) (f.apart.sublist (List.eraseIdx_sublist _ _))
    · dsimp only at ha
      rw [List.getElem?_zipWith] at ha
      match hr : c.room[j]?, ho : s.loss[j]? with
      | none, _ => simp [hr] at ha
      | some _, none => simp [hr, ho] at ha
      | some r, some o =>
        simp only [hr, ho, Option.some.injEq] at ha
        have := h.room j r hr
        have e : lossAt s.loss j p.place = o.getD p.place 0 := by unfold lossAt; rw [List.getD_eq_getElem?_getD, ho, Option.getD_some]
        have s0 := sum_eraseIdx (f := fun p : Pick K => lossAt s.loss j p.place) hm
        have := sums (fun x => (x.2.map fun p => lossAt x.1.loss j p.place).sum) (lossAt s.loss j p.place) (by
          have := mv.shorts j
          dsimp only
          rw [s0]; congr 1; exact (congrArg _ this).symm) fun hn => by
            dsimp only; rw [s0, show ps.eraseIdx m = [] from hn]; simp
        unfold shorts at *; omega
    · have := h.enough x
      have s0 := sum_eraseIdx (f := fun p : Pick K => p.row[x]) hm
      have := sums (fun y => (y.2.map (·.row[x])).sum) p.row[x] (by
        dsimp only
        rw [s0, move_rows]) fun hn => by dsimp only; rw [s0, show ps.eraseIdx m = [] from hn]; simp
      simp only [extra, List.map_cons, List.sum_cons, Row.add_get]
      unfold brought at *; unfold extra at *; omega
  obtain ⟨l', h'⟩ := tighten_spec (put_good good hs i p.place) sol (f := W.clash (i :: c.worn)) fun g hg j hj => by
    cases e : g j with
    | false => rfl
    | true =>
      refine absurd (S.fewer fit fun x hx => ?_) (S.clash hg e)
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx
      · exact .inl hj
      · exact .inr (.inl rfl)
      · exact .inr (.inr hx)
  exact ⟨_, l', h'⟩

theorem skip_good {c : Case K} (good : c.Good) {k : Nat} {s : Slot} (hs : c.slots[k]? = some s) (i : Nat) : (c.skip k s i).Good :=
  set_good good (keep_good (good s (List.mem_of_getElem? hs)) (keep_filter s _))

theorem skip_spec {S : Sound W} {c : Case K} {w : List (Nat × Row K)} {l : List (Slot × List (Pick K))} (h : Solves S c w l)
    {k : Nat} {s : Slot} {ps : List (Pick K)} (hl : l[k]? = some (s, ps)) {i : Nat}
    (hi : ∀ p ∈ ps, s.at p.place ≠ i) : ∃ l', Solves S (c.skip k s i) w l' := by
  have f := h.fills _ (List.mem_of_getElem? hl)
  dsimp only at f
  let keep := (Array.range s.ids.size).filter fun r => s.ids.getD r 0 ≠ i
  let t := if keep.size = s.ids.size then id else fun q => keep.toList.idxOf q
  have mv : Moves s (s.select keep) t ps := select_moves (fun r hr => (f.there r hr).1) fun r hr =>
    Array.mem_filter.mpr ⟨by simpa using (f.there r hr).1, decide_eq_true (hi r hr)⟩
  have sums (F : Slot × List (Pick K) → Int) (h1 : F (s, ps) = F (s.select keep, move t ps)) :
      ((l.set k (s.select keep, move t ps)).map F).sum = (l.map F).sum := by
    rw [sum_set hl, sum_eraseIdx hl, h1]
  refine ⟨l.set k (s.select keep, move t ps), h.worn, h.holds, ?_, fun y hy => ?_, S.fewer h.fit fun x hx => ?_, fun j a ha => ?_, fun x => ?_⟩
  · rw [List.map_set, h.slots]; rfl
  · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact h.fills y hy
    · exact mv.fills (by rw [select_count]; exact f.count) (fun r hr => (f.there r hr).2) f.apart
  · simp only [List.mem_append] at hx ⊢
    refine hx.imp (fun hx => ?_) id
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact List.mem_flatMap.mpr ⟨y, hy, hx⟩
    · dsimp only at hx
      rw [mv.names] at hx
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hl, hx⟩
  · have := h.room j a ha
    unfold shorts at *
    rw [sums _ (congrArg _ (mv.shorts j)).symm]; exact this
  · have := h.enough x
    unfold brought at *
    rw [sums _ (by dsimp only; rw [move_rows])]; exact this

/-! ## When everything is worn -/

/-- What the jewels of the worn pieces bring, in whole steps. -/
theorem extra_spec {S : Sound W} {w : List (Nat × Row K)} (h : ∀ x ∈ w, S.holds x.1 x.2) :
    ∃ J : Row K, (∀ k : Fin K, extra W k w ≤ J[k]) ∧ (∀ k : Fin K, W.unit[k] ∣ J[k]) ∧
      ∀ x : Lane K, x.Good W → x.price.worth J ≤ ((w.map (·.1)).map (x.filling W)).sum := by
  induction w with
  | nil => exact ⟨.zero, fun k => by rw [Row.zero_get]; exact Int.le_refl _, fun k => by rw [Row.zero_get]; exact Int.dvd_zero _, fun x _ => by simp [worth_zero]⟩
  | cons a w ih =>
    obtain ⟨J, h1, h2, h3⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨I, i1, i2, i3⟩ := S.covered (h a (by simp))
    refine ⟨I.add J, fun k => ?_, fun k => ?_, fun x hx => ?_⟩
    · have := h1 k; have := i1 k
      simp only [extra, List.map_cons, List.sum_cons, Row.add_get] at *; omega
    · rw [Row.add_get]; exact Int.dvd_add (i2 k) (h2 k)
    · have := h3 x hx
      have := i3 x.price hx.1
      rw [← hx.2] at this
      rw [worth_add]; simp only [List.map_cons, List.sum_cons]; omega

theorem round_spec {base J : Row K} (h : ∀ k : Fin K, W.need[k] ≤ base[k] + J[k]) (dvd : ∀ k : Fin K, W.unit[k] ∣ J[k]) (k : Fin K) :
    W.need[k] ≤ (W.round base)[k] + J[k] := by
  have e : (W.round base)[k] = if W.unit[k] ≤ 0 ∨ W.need[k] - base[k] ≤ 0 then base[k] else W.need[k] + (-(W.need[k] - base[k])) / W.unit[k] * W.unit[k] := by
    simp [World.round]
  rw [e]
  split
  · exact h k
  · next pos =>
    obtain ⟨q, hq⟩ := dvd k
    have := h k
    have : -q ≤ (-(W.need[k] - base[k])) / W.unit[k] := by
      rw [Int.le_ediv_iff_mul_le (by omega), Int.neg_mul, Int.mul_comm q]; omega
    have := Int.mul_le_mul_of_nonneg_right this (show 0 ≤ W.unit[k] by omega)
    rw [Int.neg_mul, Int.mul_comm q] at this; omega

theorem Solves.full {S : Sound W} {c : Case K} {w : List (Nat × Row K)} (h : Solves S c w []) (k : Fin K) : W.need[k] ≤ c.base[k] + extra W k w := by
  have := h.enough k
  simpa [brought] using this

theorem closes_spec {S : Sound W} {c : Case K} {w : List (Nat × Row K)} (h : Solves S c w []) {lanes : List (Lane K)} (hx : ∀ x ∈ lanes, x.Good W) :
    closes W lanes c.base c.worn = false := by
  obtain ⟨J, h1, h2, h3⟩ := extra_spec h.holds
  unfold closes
  rw [List.any_eq_false]
  intro x hm e
  have good := hx x hm
  have e := of_decide_eq_true e
  have := h3 x good
  rw [h.worn] at this
  have m := worth_mono good.1 (x := W.need) (y := (W.round c.base).add J) fun k => by
    rw [Row.add_get]
    exact round_spec (fun k => by have := h.full k; have := h1 k; omega) h2 k
  rw [worth_add] at m
  have need : x.need = x.price.worth W.need := by rw [good.2]; rfl
  rw [over_eq, need] at e; omega

theorem perm_pairs {α β : Type _} {f : α → β} {l : List α} {m : List β} (h : (l.map f).Perm m) : ∃ l' : List α, l'.Perm l ∧ l'.map f = m := by
  generalize hn : l.map f = n at h
  induction h generalizing l with
  | nil => exact ⟨l, .refl _, hn⟩
  | cons a _ ih =>
    match l with
    | [] => simp at hn
    | b :: l =>
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨l', h1, h2⟩ := ih hn.2
      exact ⟨b :: l', h1.cons b, by simp [h2, hn.1]⟩
  | swap a b _ =>
    match l with
    | [] => simp at hn
    | [_] => simp at hn
    | x :: y :: l =>
      simp only [List.map_cons, List.cons.injEq] at hn
      exact ⟨y :: x :: l, .swap .., by simp [hn]⟩
  | trans _ _ h1 h2 =>
    obtain ⟨l1, a1, a2⟩ := h1 hn
    obtain ⟨l2, b1, b2⟩ := h2 a2
    exact ⟨l2, b1.trans a1, b2⟩

theorem leaf_base (W : World K) (ids : List Nat) (b : Row K) (k : Fin K) : (ids.foldl (fun b i => b.add (W.row i)) b)[k] = b[k] + (ids.map fun i => (W.row i)[k]).sum := by
  induction ids generalizing b with
  | nil => simp
  | cons i ids ih => simp only [List.foldl_cons, ih, Row.add_get, List.map_cons, List.sum_cons]; omega

/-- With the last slot filled, in any order. -/
theorem leaf_solves {S : Sound W} {c : Case K} {w : List (Nat × Row K)} {s : Slot} {ps : List (Pick K)} (h : Solves S c w [(s, ps)])
    {ids : List Nat} (hi : ids.Perm (ps.map fun p => s.at p.place)) : ∃ w', Solves S (c.leaf W ids) w' [] := by
  have f := h.fills _ (List.mem_singleton.mpr rfl)
  dsimp only at f
  obtain ⟨u, h1, h2⟩ := perm_pairs (l := ps.map fun p => (s.at p.place, p.row)) (f := (·.1)) (m := ids) (by rw [List.map_map]; exact hi.symm)
  refine ⟨u ++ w, by simp [h2, h.worn, Case.leaf], fun x hx => ?_, rfl, by simp, S.fewer h.fit fun x hx => ?_, by simp [Case.leaf], fun k => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h1.mem_iff.mp hx)
      exact (f.there p hp).2
    · exact h.holds x hx
  · simp only [names, List.flatMap_nil, List.nil_append, Case.leaf, List.mem_append] at hx
    simp only [names, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact hx.imp hi.mem_iff.mp id
  · have := h.enough k
    have e1 : extra W k (u ++ w) = extra W k u + extra W k w := by simp [extra]
    have e2 : extra W k u = (ps.map (·.row[k])).sum - (ids.map fun i => (W.row i)[k]).sum := by
      unfold extra
      rw [sum_sub, ← h2, List.map_map]
      congr 1
      rw [perm_sum (h1.map fun x => x.2[k]), List.map_map]; rfl
    simp only [Case.leaf]
    rw [leaf_base, e1, e2]
    simp only [brought, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    omega

/-! ## The search tree for the last slot -/

section Piles
variable {key : Nat → Nat} {val : Nat → Nat → Int} {L : Nat}

/-- Are the numbers in a pile right? `key`, `val`: of each piece. -/
def Pile.Right (key : Nat → Nat) (val : Nat → Nat → Int) (L : Nat) : Pile → Prop
  | .one i k v => k = key i ∧ v.size = L ∧ ∀ c < L, v.getD c 0 = val i c
  | .two n k v a b => a.Right key val L ∧ b.Right key val L ∧ n = a.size + b.size ∧ (k ≠ 0 → k = a.key ∧ k = b.key) ∧ v.size = L ∧
      ∀ c < L, a.v.getD c 0 ≤ v.getD c 0 ∧ b.v.getD c 0 ≤ v.getD c 0

def Pile.has (i : Nat) : Pile → Prop
  | .one j _ _ => i = j
  | .two _ _ _ a b => a.has i ∨ b.has i

theorem Pile.size_v {p : Pile} (h : p.Right key val L) : p.v.size = L := by
  cases p with
  | one => exact h.2.1
  | two => exact h.2.2.2.2.1

theorem Pile.size_pos : ∀ {p : Pile}, p.Right key val L → 0 < p.size
  | .one .., _ => Nat.one_pos
  | .two _ _ _ a b, h => by
    have := size_pos h.1
    have := h.2.2.1
    simp only [Pile.size]; omega

theorem Pile.has_spec {i : Nat} : ∀ {p : Pile}, p.Right key val L → p.has i → (∀ c < L, val i c ≤ p.v.getD c 0) ∧ (p.key ≠ 0 → key i = p.key)
  | .one j k v, h, hi => by
    cases hi
    exact ⟨fun c hc => by rw [← h.2.2 c hc]; exact Int.le_refl _, fun _ => h.1.symm⟩
  | .two n k v a b, h, hi => by
    obtain ⟨h1, h2, -, h3, -, h4⟩ := h
    rcases hi with hi | hi
    · obtain ⟨i1, i2⟩ := has_spec h1 hi
      exact ⟨fun c hc => Int.le_trans (i1 c hc) (h4 c hc).1, fun hk => by
        have := h3 hk; simp only [Pile.key] at hk ⊢; rw [this.1]; exact i2 (this.1 ▸ hk)⟩
    · obtain ⟨i1, i2⟩ := has_spec h2 hi
      exact ⟨fun c hc => Int.le_trans (i1 c hc) (h4 c hc).2, fun hk => by
        have := h3 hk; simp only [Pile.key] at hk ⊢; rw [this.2]; exact i2 (this.2 ▸ hk)⟩

theorem join_right {a b : Pile} (ha : a.Right key val L) (hb : b.Right key val L) : (a.join b).Right key val L := by
  have s1 := Pile.size_v ha
  have s2 := Pile.size_v hb
  refine ⟨ha, hb, rfl, fun h => ?_, by simp [s1, s2], fun c hc => ?_⟩
  · split at h
    · next e => rw [ite_eq_left e]; exact ⟨rfl, e⟩
    · exact absurd rfl h
  · have e : (a.v.zipWith max b.v).getD c 0 = max (a.v.getD c 0) (b.v.getD c 0) := by
      simp [Array.getD_eq_getD_getElem?, s1, s2, hc]
    rw [e]; omega

/-- The entries of a list with what they are worth. -/
def Listed (key : Nat → Nat) (val : Nat → Nat → Int) (L : Nat) (o : Option Pile) (l : List (Nat × Array Int)) : Prop :=
  (∀ p ∈ o, p.Right key val L) ∧ ∀ x ∈ l, ∃ p ∈ o, p.has x.1

theorem joinAll_listed {a b : Option Pile} {la lb l : List (Nat × Array Int)} (ha : Listed key val L a la) (hb : Listed key val L b lb)
    (h : ∀ x ∈ l, x ∈ la ∨ x ∈ lb) : Listed key val L (joinAll a b) l := by
  match a, b with
  | none, b =>
    refine ⟨by simpa [joinAll] using hb.1, fun x hx => ?_⟩
    rcases h x hx with h | h
    · obtain ⟨p, hp, -⟩ := ha.2 x h; cases hp
    · simpa [joinAll] using hb.2 x h
  | some a, none =>
    refine ⟨by simpa [joinAll] using ha.1, fun x hx => ?_⟩
    rcases h x hx with h | h
    · simpa [joinAll] using ha.2 x h
    · obtain ⟨p, hp, -⟩ := hb.2 x h; cases hp
  | some a, some b =>
    refine ⟨fun p hp => ?_, fun x hx => ⟨_, rfl, ?_⟩⟩
    · cases hp; exact join_right (ha.1 a rfl) (hb.1 b rfl)
    · rcases h x hx with h | h
      · obtain ⟨p, hp, i⟩ := ha.2 x h; cases hp; exact .inl i
      · obtain ⟨p, hp, i⟩ := hb.2 x h; cases hp; exact .inr i

theorem splitAt_spec (k : Nat) (t : Int) (l : Array (Nat × Array Int)) (q : Nat) (yes no : Array (Nat × Array Int)) :
    (∀ x, (x ∈ yes ∨ x ∈ no ∨ ∃ (j : Nat) (h : j < l.size), q ≤ j ∧ l[j] = x) → x ∈ (splitAt k t l q yes no).1.toList ∨ x ∈ (splitAt k t l q yes no).2.toList) ∧
    ∀ x, x ∈ (splitAt k t l q yes no).1.toList ∨ x ∈ (splitAt k t l q yes no).2.toList → x ∈ yes ∨ x ∈ no ∨ x ∈ l := by
  fun_induction splitAt k t l q yes no with
  | case1 q yes no h x _ ih =>
    refine ⟨fun y hy => ih.1 y ?_, fun y hy => ?_⟩
    · rcases hy with hy | hy | ⟨j, hj, h1, h2⟩
      · exact .inl (by simp [hy])
      · exact .inr (.inl hy)
      · by_cases e : j = q
        · subst e; exact .inl (by simp [x, ← h2])
        · exact .inr (.inr ⟨j, hj, by omega, h2⟩)
    · rcases ih.2 y hy with hy | hy | hy
      · rcases Array.mem_push.mp hy with hy | rfl
        · exact .inl hy
        · exact .inr (.inr (by simp [x]))
      · exact .inr (.inl hy)
      · exact .inr (.inr hy)
  | case2 q yes no h x _ ih =>
    refine ⟨fun y hy => ih.1 y ?_, fun y hy => ?_⟩
    · rcases hy with hy | hy | ⟨j, hj, h1, h2⟩
      · exact .inl hy
      · exact .inr (.inl (by simp [hy]))
      · by_cases e : j = q
        · subst e; exact .inr (.inl (by simp [x, ← h2]))
        · exact .inr (.inr ⟨j, hj, by omega, h2⟩)
    · rcases ih.2 y hy with hy | hy | hy
      · exact .inl hy
      · rcases Array.mem_push.mp hy with hy | rfl
        · exact .inr (.inl hy)
        · exact .inr (.inr (by simp [x]))
      · exact .inr (.inr hy)
  | case3 q yes no h =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases hy with hy | hy | ⟨j, hj, h1, h2⟩
      · exact .inl (by simpa using hy)
      · exact .inr (by simpa using hy)
      · omega
    · rcases hy with hy | hy
      · exact .inl (by simpa using hy)
      · exact .inr (.inl (by simpa using hy))

theorem make_listed (n : Nat) {l : Array (Nat × Array Int)} (h : ∀ x ∈ l.toList, x.2.size = L ∧ ∀ c < L, x.2.getD c 0 = val x.1 c) :
    Listed key val L (Pile.make key n l) l.toList := by
  have one (x : Nat × Array Int) (hx : x.2.size = L ∧ ∀ c < L, x.2.getD c 0 = val x.1 c) : Listed key val L (some (.one x.1 (key x.1) x.2)) [x] :=
    ⟨fun p hp => by cases hp; exact ⟨rfl, hx⟩, fun y hy => ⟨_, rfl, by rw [List.mem_singleton.mp hy]; rfl⟩⟩
  induction n generalizing l with
  | zero =>
    unfold Pile.make
    rw [← Array.foldl_toList]
    have key (m : List (Nat × Array Int)) (hm : ∀ x ∈ m, x.2.size = L ∧ ∀ c < L, x.2.getD c 0 = val x.1 c) (o : Option Pile) (l0 : List (Nat × Array Int)) (ho : Listed key val L o l0) :
        Listed key val L (m.foldl (fun p x => joinAll p (some (.one x.1 (key x.1) x.2))) o) (l0 ++ m) := by
      induction m generalizing o l0 with
      | nil => simpa using ho
      | cons a m ih =>
        have := ih (fun x hx => hm x (by simp [hx])) _ (l0 ++ [a]) (joinAll_listed ho (one a (hm a (by simp))) fun x hx => List.mem_append.mp hx)
        simpa using this
    simpa using key l.toList h none [] ⟨by simp, by simp⟩
  | succ n ih =>
    unfold Pile.make
    split
    · next hs =>
      match hl : l.toList with
      | [] =>
        have : l = #[] := by simpa using hl
        subst this; exact ⟨by simp, by simp⟩
      | [x] =>
        have : l = #[x] := by rw [← Array.toArray_toList (xs := l), hl]
        subst this
        simpa using one x (h x (by simp))
      | _ :: _ :: _ =>
        have := congrArg List.length hl
        simp at this; omega
    · next hs =>
      dsimp only
      split
      · refine joinAll_listed (ih fun x hx => h x ?_) (ih fun x hx => h x ?_) fun x hx => ?_
        · rw [Array.toList_extract] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx) 
        · rw [Array.toList_extract] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
        · rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop, List.extract_eq_take_drop]
          rw [← List.take_append_drop (l.size / 2) l.toList, List.mem_append] at hx
          refine hx.imp (fun h => by simpa using h) fun h => ?_
          rwa [List.take_of_length_le (by simp)]
      · generalize widest _ _ _ _ _ _ = k
        generalize ((_ : Nat) : Int) - 1073741824 = t
        have := splitAt_spec k t l 0 #[] #[]
        refine joinAll_listed (ih fun x hx => h x ?_) (ih fun x hx => h x ?_) fun x hx => this.1 x ?_
        · have := this.2 x (.inl hx); simpa using this
        · have := this.2 x (.inr hx); simpa using this
        · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
          exact .inr (.inr ⟨j, by simpa using hj, Nat.zero_le _, by simpa using e⟩)

/-- These are so many pieces from each of the piles. -/
def Takes : List (Nat × Pile) → List Nat → Prop
  | [], ids => ids = []
  | x :: l, ids => ∃ a b, ids.Perm (a ++ b) ∧ a.length = x.1 ∧ (∀ i ∈ a, x.2.has i) ∧ Takes l b

theorem Takes.perm {l : List (Nat × Pile)} {a b : List Nat} (h : Takes l a) (p : b.Perm a) : Takes l b := by
  cases l with
  | nil => cases h; exact p.eq_nil
  | cons x l =>
    obtain ⟨c, d, h1, h2⟩ := h
    exact ⟨c, d, p.trans h1, h2⟩

theorem Takes.swap {x y : Nat × Pile} {l : List (Nat × Pile)} {a : List Nat} (h : Takes (x :: y :: l) a) : Takes (y :: x :: l) a := by
  obtain ⟨b, c, h1, h2, h3, d, e, h4, h5, h6, h7⟩ := h
  refine ⟨d, b ++ e, h1.trans ?_, h5, h6, b, e, .refl _, h2, h3, h7⟩
  refine (h4.append_left b).trans ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right e

theorem addPile_takes {c : Nat} {p : Pile} {l : List (Nat × Pile)} {ids : List Nat} (h : Takes ((c, p) :: l) ids) : Takes (addPile c p l) ids := by
  induction l generalizing ids with
  | nil => cases c with
    | zero =>
      obtain ⟨a, b, h1, h2, -, h4⟩ := h
      rw [List.length_eq_zero_iff.mp h2] at h1
      exact h4.perm h1
    | succ c => exact h
  | cons x l ih => cases c with
    | zero =>
      obtain ⟨a, b, h1, h2, -, h4⟩ := h
      rw [List.length_eq_zero_iff.mp h2] at h1
      exact h4.perm h1
    | succ c =>
      rw [addPile]
      split
      · exact h
      · obtain ⟨a, b, h1, h2, h3, h4⟩ := h.swap
        exact ⟨a, b, h1, h2, h3, ih h4⟩

theorem Takes.split {c n k : Nat} {v : Array Int} {a b : Pile} {l : List (Nat × Pile)} {ids : List Nat} (h : Takes ((c, .two n k v a b) :: l) ids) :
    ∃ j, j ≤ c ∧ Takes ((j, a) :: (c - j, b) :: l) ids := by
  classical
  obtain ⟨m, r, h1, h2, h3, h4⟩ := h
  have e := List.filter_append_perm (fun i => decide (a.has i)) m
  have len := e.length_eq
  rw [List.length_append] at len
  dsimp only at h2
  refine ⟨(m.filter fun i => decide (a.has i)).length, by omega, _, (m.filter fun i => !decide (a.has i)) ++ r, ?_, rfl, fun i hi => ?_, _, r, .refl _, ?_, fun i hi => ?_, h4⟩
  · rw [← List.append_assoc]; exact h1.trans (e.symm.append_right r)
  · simpa using (List.mem_filter.mp hi).2
  · dsimp only; omega
  · have := List.mem_filter.mp hi
    exact (h3 i this.1).resolve_left (by simpa using this.2)

/-- The largest pile comes first. -/
def Falling (l : List (Nat × Pile)) : Prop := l.Pairwise fun x y => y.2.size ≤ x.2.size

theorem mem_addPile {c : Nat} {p : Pile} {l : List (Nat × Pile)} {x : Nat × Pile} (h : x ∈ addPile c p l) : x = (c, p) ∨ x ∈ l := by
  induction l with
  | nil => cases c <;> simp_all [addPile]
  | cons y l ih => cases c with
    | zero => exact .inr h
    | succ c =>
      rw [addPile] at h
      split at h
      · simpa using h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (by simp)
        · exact (ih h).imp id fun h => by simp [h]

theorem addPile_falling {c : Nat} {p : Pile} {l : List (Nat × Pile)} (h : Falling l) : Falling (addPile c p l) := by
  induction l with
  | nil => cases c <;> simp [addPile, Falling]
  | cons y l ih => cases c with
    | zero => exact h
    | succ c =>
      rw [addPile]
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      split
      · next le => exact List.pairwise_cons.mpr ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le
          · exact Nat.le_trans (h1 x hx) le, h⟩
      · next le => exact List.pairwise_cons.mpr ⟨fun x hx => by
          rcases mem_addPile hx with rfl | hx
          · dsimp only; omega
          · exact h1 x hx, ih h2⟩

theorem perm_sum' {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Takes.worth {l : List (Nat × Pile)} (right : ∀ x ∈ l, x.2.Right key val L) {ids : List Nat} (h : Takes l ids) {c : Nat} (hc : c < L) :
    (ids.map (val · c)).sum ≤ worthAll c l := by
  induction l generalizing ids with
  | nil => cases h; simp [worthAll]
  | cons x l ih =>
    obtain ⟨a, b, h1, h2, h3, h4⟩ := h
    rw [perm_sum' (h1.map _), List.map_append, List.sum_append, worthAll]
    have := ih (fun y hy => right y (by simp [hy])) h4
    have key (a : List Nat) (h3 : ∀ i ∈ a, x.2.has i) : (a.map (val · c)).sum ≤ a.length * x.2.v.getD c 0 := by
      induction a with
      | nil => simp
      | cons i a ih =>
        have := ih fun j hj => h3 j (by simp [hj])
        have := (Pile.has_spec (right x (by simp)) (h3 i (by simp))).1 c hc
        simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul]; omega
    have := key a h3
    rw [h2] at this; omega

theorem anyBelow_false {f : Nat → Int} {n : Nat} (h : ∀ k < n, 0 ≤ f k) : anyBelow f n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n (by omega)
    simp only [anyBelow, ih fun k hk => h k (by omega), Bool.or_false, decide_eq_false_iff_not]; omega

theorem tooLow_false {over : Array Int} {l : List (Nat × Pile)} (h : ∀ k < over.size, 0 ≤ over.getD k 0 + worthAll k l) : tooLow over l = false := by
  unfold tooLow
  split <;> refine anyBelow_false fun k hk => ?_
  · have := h k hk; simp only [worthAll] at this; omega
  · have := h k hk; simp only [worthAll] at this; omega
  · exact h k hk

theorem Takes.once {l : List (Nat × Pile)} (right : ∀ x ∈ l, x.2.Right key val L) {ids : List Nat} (h : Takes l ids)
    (apart : ids.Pairwise fun i j => key i = key j → key i = 0) (pos : ∀ x ∈ l, 0 < x.1) : twice l = false := by
  have sym {a b : List Nat} (p : a.Perm b) (h : a.Pairwise fun i j => key i = key j → key i = 0) : b.Pairwise fun i j => key i = key j → key i = 0 :=
    (p.pairwise_iff fun h e => by rw [← h e.symm]; exact e).mp h
  have some {l : List (Nat × Pile)} {ids : List Nat} (h : Takes l ids) {x : Nat × Pile} (hx : x ∈ l) (hp : 0 < x.1) : ∃ i ∈ ids, x.2.has i := by
    induction l generalizing ids with
    | nil => cases hx
    | cons y l ih =>
      obtain ⟨a, b, h1, h2, h3, h4⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · match a with
        | [] => simp at h2; omega
        | i :: a => exact ⟨i, h1.mem_iff.mpr (by simp), h3 i (by simp)⟩
      · obtain ⟨i, hi, h⟩ := ih h4 hx
        exact ⟨i, h1.mem_iff.mpr (by simp [hi]), h⟩
  induction l generalizing ids with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a, b, h1, h2, h3, h4⟩ := h
    have ap := sym h1 apart
    rw [List.pairwise_append] at ap
    rw [twice, ih (fun y hy => right y (by simp [hy])) h4 ap.2.1 fun y hy => pos y (by simp [hy]), Bool.or_false]
    have p := pos x (by simp)
    have kx (i) (hi : i ∈ a) (n0 : x.2.key ≠ 0) := (Pile.has_spec (right x (by simp)) (h3 i hi)).2 n0
    match a with
    | [] => simp at h2; omega
    | i :: a =>
      rw [Bool.eq_false_iff]
      intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true] at e
      obtain ⟨n0, e | ⟨y, hy, e⟩⟩ := e
      · match a with
        | [] => simp at h2; omega
        | j :: a =>
          have := (List.pairwise_cons.mp ap.1).1 j (by simp)
          rw [kx i (by simp) n0, kx j (by simp) n0] at this
          exact n0 (this rfl)
      · obtain ⟨j, hj, hb⟩ := some h4 hy (pos y (by simp [hy]))
        have kj := (Pile.has_spec (right y (by simp [hy])) hb).2 (by rw [e]; exact n0)
        have := ap.2.2 i (by simp) j hj
        rw [kx i (by simp) n0, kj, e] at this
        exact n0 (this rfl)

theorem foldl_keep {α β : Type _} {f : α → β → α} (P : α → Prop) {l : List β} (keep : ∀ o b, P o → P (f o b)) {o : α}
    (h : P o ∨ ∃ b ∈ l, ∀ o, P (f o b)) : P (l.foldl f o) := by
  induction l generalizing o with
  | nil => simpa using h
  | cons a l ih =>
    refine ih ?_
    rcases h with h | ⟨b, hb, h⟩
    · exact .inl (keep _ _ h)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl (h _)
      · exact .inr ⟨b, hb, h⟩

theorem takeAll_keep (over : Array Int) (ok : List Nat → Bool) (l : List (Nat × Pile)) (out : List (List Nat)) {x : List Nat} (h : x ∈ out) : x ∈ takeAll over ok l out := by
  fun_induction takeAll over ok l out with
  | case1 => exact h
  | case2 => exact List.mem_cons_of_mem _ h
  | case3 => exact h
  | case4 => exact List.mem_cons_of_mem _ h
  | case5 => exact h
  | case6 _ _ _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 h)
  | case7 _ _ _ _ _ _ _ _ _ _ ih => exact foldl_keep (x ∈ ·) (fun o j h => ih o j h) (.inl h)

theorem addPile_pos {c : Nat} {p : Pile} {l : List (Nat × Pile)} (pos : ∀ x ∈ l, 0 < x.1) : ∀ x ∈ addPile c p l, 0 < x.1 := by
  cases c with
  | zero => cases l <;> exact pos
  | succ c => intro x hx; exact (mem_addPile hx).elim (fun e => by rw [e]; exact Nat.succ_pos _) (pos x)

theorem addPile_right {c : Nat} {p : Pile} {l : List (Nat × Pile)} (hp : p.Right key val L) (right : ∀ x ∈ l, x.2.Right key val L) : ∀ x ∈ addPile c p l, x.2.Right key val L := by
  intro x hx; exact (mem_addPile hx).elim (fun e => by rw [e]; exact hp) (right x)

/-- When every pile is down to one piece. -/
theorem Takes.ones {l : List (Nat × Pile)} (ones : ∀ x ∈ l, ∃ i k v, x.2 = .one i k v) {ids : List Nat} (h : Takes l ids) :
    (l.flatMap fun x => match x.2 with | .one i .. => List.replicate x.1 i | .two .. => []).Perm ids := by
  induction l generalizing ids with
  | nil => cases h; exact .refl _
  | cons x l ih =>
    obtain ⟨a, b, h1, h2, h3, h4⟩ := h
    obtain ⟨i, k, v, e⟩ := ones x (by simp)
    rw [List.flatMap_cons, e]
    have : a = List.replicate x.1 i := List.eq_replicate_iff.mpr ⟨h2, fun j hj => by have := h3 j hj; rwa [e] at this⟩
    rw [this] at h1
    exact ((ih (fun y hy => ones y (by simp [hy])) h4).append_left _).trans h1.symm

theorem takeAll_spec {over : Array Int} (size : over.size = L) {ok : List Nat → Bool} {l : List (Nat × Pile)} (out : List (List Nat)) :
    (∀ x ∈ l, x.2.Right key val L) → Falling l → (∀ x ∈ l, 0 < x.1) → ∀ {ids : List Nat}, Takes l ids → (ids.Pairwise fun i j => key i = key j → key i = 0) →
    (∀ c < L, 0 ≤ over.getD c 0 + (ids.map (val · c)).sum) → (∀ m : List Nat, m.Perm ids → ok m = true) → ∃ m, m ∈ takeAll over ok l out ∧ m.Perm ids := by
  have pass {l : List (Nat × Pile)} (right : ∀ x ∈ l, x.2.Right key val L) (pos : ∀ x ∈ l, 0 < x.1) {ids : List Nat} (h : Takes l ids)
      (apart : ids.Pairwise fun i j => key i = key j → key i = 0) (enough : ∀ c < L, 0 ≤ over.getD c 0 + (ids.map (val · c)).sum) :
      ¬ (tooLow over l || twice l) = true := by
    rw [tooLow_false fun k hk => ?_, h.once right apart pos]
    · simp
    · have := enough k (size ▸ hk)
      have := h.worth right (size ▸ hk); omega
  have ones {c i k : Nat} {v : Array Int} {l : List (Nat × Pile)} (right : ∀ x ∈ (c, Pile.one i k v) :: l, x.2.Right key val L) (fall : Falling ((c, .one i k v) :: l)) :
      ∀ x ∈ (c, Pile.one i k v) :: l, ∃ i k v, x.2 = .one i k v := by
    intro x hx
    match x, hx with
    | (c, .one i k v), _ => exact ⟨i, k, v, rfl⟩
    | (c, .two n k v a b), hx =>
      have r := right _ hx
      have := Pile.size_pos r.1; have := Pile.size_pos r.2.1; have := r.2.2.1
      rcases List.mem_cons.mp hx with e | hx
      · cases e
      · have := (List.pairwise_cons.mp fall).1 _ hx
        simp only [Pile.size] at this; omega
  fun_induction takeAll over ok l out with
  | case1 _ _ no => intro right _ pos ids h apart enough _; exact absurd no (pass right pos h apart enough)
  | case2 out _ _ => intro _ _ _ ids h _ _ _; cases h; exact ⟨[], by simp, .refl _⟩
  | case3 => intro _ _ _ ids h _ _ good; cases h; have := good [] (.refl _); contradiction
  | case4 out c i k v l _ ids' _ =>
    intro right fall pos ids h _ _ good
    exact ⟨_, List.mem_cons_self, (List.mergeSort_perm ..).trans (h.ones (ones right fall))⟩
  | case5 =>
    intro right fall pos ids h _ _ good
    have := good _ (h.ones (ones right fall)); contradiction
  | case6 out n k v a b l no ih1 ih2 =>
    intro right fall pos ids h apart enough good
    have r := right _ List.mem_cons_self
    have rl := fun x hx => right x (List.mem_cons_of_mem _ hx)
    have pl := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have fl := (List.pairwise_cons.mp fall).2
    obtain ⟨j, hj, t⟩ := h.split
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · obtain ⟨m, h1, h2⟩ := ih1 (addPile_right r.2.1 rl) (addPile_falling fl) (addPile_pos pl) (addPile_takes (c := 1) (by simpa [addPile] using addPile_takes t)) apart enough good
      exact ⟨m, takeAll_keep _ _ _ _ h1, h2⟩
    · exact ih2 (addPile_right r.1 rl) (addPile_falling fl) (addPile_pos pl) (addPile_takes (by simpa [addPile] using addPile_takes t.swap)) apart enough good
  | case7 out c n k v a b l no _ ih =>
    intro right fall pos ids h apart enough good
    have r := right _ List.mem_cons_self
    have rl := fun x hx => right x (List.mem_cons_of_mem _ hx)
    have pl := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have fl := (List.pairwise_cons.mp fall).2
    obtain ⟨j, hj, m1, r1, t1, t2, t3, t4⟩ := h.split
    refine foldl_keep (fun (o : List (List Nat)) => ∃ m, m ∈ o ∧ m.Perm ids) ?_ (.inr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), fun o => ?_⟩)
    · exact fun o j ⟨m, h1, h2⟩ => ⟨m, takeAll_keep _ _ _ _ h1, h2⟩
    exact ih o j (addPile_right r.1 (addPile_right r.2.1 rl)) (addPile_falling (addPile_falling fl)) (addPile_pos (addPile_pos pl)) (addPile_takes ⟨m1, r1, t1, t2, t3, addPile_takes t4⟩) apart enough good
end Piles

theorem clashes_spec {S : Sound W} {l worn : List Nat} (h : S.fit (l ++ worn)) : clashes W l worn = false := by
  induction l generalizing worn with
  | nil => rfl
  | cons i l ih =>
    rw [clashes, ih (S.fewer h fun x hx => by simp only [List.mem_append, List.mem_cons] at *; exact hx.elim (.inl ∘ .inr) fun h => h.elim (.inl ∘ .inl) .inr), Bool.or_false]
    match hf : W.clash worn with
    | none => rfl
    | some f =>
      rw [Bool.eq_false_iff]
      intro e
      exact S.clash hf e (S.fewer h fun x hx => by simp only [List.mem_append, List.mem_cons] at *; exact hx.elim (.inl ∘ .inl) .inr)

theorem sets_spec {S : Sound W} {c : Case K} (good : c.Good) {w : List (Nat × Row K)} {s : Slot} {ps : List (Pick K)} (h : Solves S c w [(s, ps)])
    {lanes : List (Lane K)} (hx : ∀ x ∈ lanes, x.Good W) : ∃ ids ∈ c.sets W s lanes, ids.Perm (ps.map fun p => s.at p.place) := by
  have f := h.fills _ (List.mem_singleton.mpr rfl)
  have hs : s ∈ c.slots := by rw [← h.slots]; simp
  dsimp only at f
  unfold Case.sets
  dsimp only
  have listed := make_listed (key := W.key) (val := fun i k => (lanes.toArray.map fun x => x.worth W i).getD k 0) (L := lanes.length) s.ids.size
    (l := s.ids.map fun i => (i, lanes.toArray.map fun x => x.worth W i)) fun x hx => by
      simp only [Array.toList_map, List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨by simp, fun _ _ => rfl⟩
  have there (p) (hp : p ∈ ps) : s.at p.place ∈ s.ids := by
    have := (f.there p hp).1
    simp [Slot.at, Array.getD_eq_getD_getElem?, this]
  have len : 0 < ps.length := by rw [f.count]; exact (good s hs).count
  split
  · next e =>
    match ps with
    | [] => simp at len
    | p :: _ =>
      obtain ⟨q, hq, -⟩ := listed.2 (s.at p.place, _) (by simpa using ⟨_, there p (by simp), rfl, rfl⟩)
      rw [e] at hq; cases hq
  · next p e =>
    have right := listed.1 p e
    refine takeAll_spec (key := W.key) (val := fun i k => (lanes.toArray.map fun x => x.worth W i).getD k 0) (L := lanes.length) (over := lanes.toArray.map fun x => x.over W c.base c.worn) (by simp) (l := [(s.count, p)]) []
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact right) (List.pairwise_singleton ..) (fun x hx => by rw [List.mem_singleton.mp hx]; exact (good s hs).count)
      (ids := ps.map fun p => s.at p.place) ?_ ?_ ?_ ?_
    · refine ⟨ps.map fun p => s.at p.place, [], by simp, by simpa using f.count, fun i hi => ?_, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
      obtain ⟨p', hp, h⟩ := listed.2 (s.at q.place, _) (by simpa using ⟨_, there q hq, rfl, rfl⟩)
      rw [e] at hp; cases hp; exact h
    · rw [List.pairwise_map]; exact f.apart
    · intro k hk
      have := over_spec h (hx _ (List.getElem_mem hk))
      simpa [Array.getD_eq_getD_getElem?, hk, List.map_map, Function.comp_def] using this
    · intro m hm
      obtain ⟨w', h'⟩ := leaf_solves h hm
      rw [clashes_spec (S := S) (S.fewer h.fit fun x hx => by
        simp only [names, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at *
        exact hx.imp hm.mem_iff.mp id)]
      have := closes_spec h' hx
      simp only [Case.leaf] at this
      simp [this]

/-! ## Jewels only -/

theorem floor_add {a b c : Int} (h : 0 < c) : a / c + b / c ≤ (a + b) / c := by
  rw [Int.le_ediv_iff_mul_le h, Int.add_mul]
  have := Int.ediv_mul_le a (show c ≠ 0 by omega)
  have := Int.ediv_mul_le b (show c ≠ 0 by omega)
  omega

theorem Count.of_mono {c : Count K} (h : c.fine = true) {x y : Int} (le : x ≤ y) : c.of x ≤ c.of y := by
  simp only [Count.fine, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Count.of
  have := Int.ediv_le_ediv h.1.1 (Int.mul_le_mul_of_nonneg_right (show -y ≤ -x by omega) h.1.2)
  omega

theorem Count.of_sum {c : Count K} (h : c.fine = true) (l : List (Row K)) (k : Fin K) : c.of (l.map (·[k])).sum ≤ (l.map fun g => c.of g[k]).sum := by
  simp only [Count.fine, Bool.and_eq_true, decide_eq_true_eq] at h
  induction l with
  | nil => simp [Count.of]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    unfold Count.of at *
    have := floor_add (a := -a[k] * c.b) (b := -(l.map (·[k])).sum * c.b) h.1.1
    rw [← Int.add_mul, ← Int.neg_add] at this
    omega

theorem worthOf_le {p : Row K} (hp : ∀ k : Fin K, 0 ≤ p[k]) {counts : List (Count K)} (fine : ∀ c ∈ counts, c.fine = true) {x : Row K} {G : List (Row K)}
    (h : ∀ k : Fin K, x[k] ≤ (G.map (·[k])).sum) : worthOf p counts x ≤ (G.map (worthOf p counts)).sum := by
  unfold worthOf
  rw [sum_add (f := p.worth), ← worth_sum]
  have h1 := worth_mono hp (x := x) (y := Row.sum G) fun k => by rw [sum_get]; exact h k
  have h2 : (counts.map fun c => c.price * c.of x[c.rule]).sum ≤ (G.map fun g => (counts.map fun c => c.price * c.of g[c.rule]).sum).sum := by
    clear h1
    induction counts with
    | nil => simp only [List.map_nil, List.sum_nil]; rw [sum_const]; simp
    | cons c counts ih =>
      have := ih fun c hc => fine c (by simp [hc])
      have f := fine c (by simp)
      have := Int.le_trans (Count.of_mono f (h c.rule)) (Count.of_sum f G c.rule)
      have pos : 0 ≤ c.price := by simp only [Count.fine, Bool.and_eq_true, decide_eq_true_eq] at f; exact f.2
      have := Int.mul_le_mul_of_nonneg_left this pos
      have e := sum_mul c.price (G.map fun g => c.of g[c.rule])
      rw [List.map_map] at e
      have e : (G.map fun g => c.price * c.of g[c.rule]).sum = c.price * (G.map fun g => c.of g[c.rule]).sum := e
      simp only [List.map_cons, List.sum_cons]
      rw [sum_add (f := fun g : Row K => c.price * c.of g[c.rule])]
      omega
  exact Int.add_le_add h1 h2

/-- No choice of at most so many of these jewels is enough. -/
def Lacks (W : World K) (base : Row K) (free : Nat) (gems : List (Row K)) : Prop :=
  ∀ G : List (Row K), (∀ g ∈ G, g ∈ gems) → G.length ≤ free → ¬ ∀ k : Fin K, W.need[k] ≤ base[k] + (G.map (·[k])).sum

theorem round_sum {G : List (Row K)} (dvd : ∀ g ∈ G, ∀ k : Fin K, W.unit[k] ∣ g[k]) {base : Row K} (h : ∀ k : Fin K, W.need[k] ≤ base[k] + (G.map (·[k])).sum) (k : Fin K) :
    W.need[k] ≤ (W.round base)[k] + (G.map (·[k])).sum := by
  have := round_spec (W := W) (base := base) (J := Row.sum G) (fun k => by rw [sum_get]; exact h k) (fun k => by
    rw [sum_get]
    clear h
    induction G with
    | nil => simp
    | cons a G ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Int.dvd_add (dvd a (by simp) k) (ih fun g hg => dvd g (by simp [hg]))) k
  rwa [sum_get] at this

theorem checkGems_sound {t : Gems K} {base : Row K} {free : Nat} {gems : List (Row K)} (whole : ∀ g ∈ gems, ∀ k : Fin K, W.unit[k] ∣ g[k])
    (h : checkGems W t base free gems = true) : Lacks W base free gems := by
  induction t generalizing base free gems with
  | stop => simp [checkGems] at h
  | price p counts next ih =>
    simp only [checkGems, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, fine⟩, h⟩ := h
    generalize hs : max 0 (most (gems.map fun g => (worthOf p counts g, g))) = socket at h
    intro G hG len meets
    have meets := round_sum (fun g hg => whole g (hG g hg)) meets
    generalize W.round base = base at h meets
    have h1 := worthOf_le (x := W.need.sub base) (fun i => hp i (List.mem_finRange i)) fine (G := G) fun k => by
      have := meets k; rw [Row.sub_get]; omega
    have h2 : ∀ g ∈ G, worthOf p counts g ≤ socket := fun g hg => by
      have := le_most (List.mem_map_of_mem (f := fun g => (worthOf p counts g, g)) (hG g hg))
      dsimp only at this; omega
    have h3 := sum_le (f := worthOf p counts) (g := fun _ => socket) h2
    rw [sum_const] at h3
    have h4 : socket * G.length ≤ socket * free := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    split at h
    · omega
    · refine ih (fun g hg => ?_) h G (fun g hg => ?_) len meets
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        obtain ⟨g, h, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
        exact whole g h
      · have := gap_le (f := worthOf p counts) (g := fun _ => socket) h2 hg
        rw [sum_const] at this
        exact List.mem_map.mpr ⟨(worthOf p counts g, g), List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun g => (worthOf p counts g, g)) (hG g hg), by simp only [decide_eq_true_eq]; omega⟩, rfl⟩
  | gem i yes no ih1 ih2 =>
    simp only [checkGems] at h
    split at h
    · simp at h
    next g hi =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hy, hn⟩ := h
    intro G hG len meets
    by_cases hg : g ∈ G
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      rcases hy with hy | hy
      · omega
      · refine ih1 whole hy (G.eraseIdx j) (fun x hx => hG x (List.mem_of_mem_eraseIdx hx)) ?_ fun k => ?_
        · rw [List.length_eraseIdx, ite_eq_left hlt]; omega
        · have := meets k
          rw [sum_eraseIdx (f := (·[k])) hj] at this
          rw [Row.add_get]; omega
    · exact ih2 (fun g hg => whole g (List.mem_of_mem_eraseIdx hg)) hn G (fun x hx => (mem_eraseIdx hi (hG x hx)).resolve_left fun e => hg (e ▸ hx)) len meets

/-! ## The tree -/

/-- What the worn pieces bring comes from jewels in their sockets. -/
theorem all_jewels {S : Sound W} {w : List (Nat × Row K)} (h : ∀ x ∈ w, S.holds x.1 x.2) : ∃ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) ∧
    G.length ≤ ((w.map (·.1)).map (W.sockets.getD · 0)).sum ∧ ∀ k : Fin K, extra W k w ≤ (G.map (·[k])).sum := by
  induction w with
  | nil => exact ⟨[], by simp, by simp, by simp [extra]⟩
  | cons a w ih =>
    obtain ⟨G, h1, h2, h3⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨H, i1, i2, i3⟩ := S.jewels (h a (by simp))
    refine ⟨H ++ G, fun g hg => (List.mem_append.mp hg).elim (i1 g) (h1 g), ?_, fun k => ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons] at *; omega
    · have := h3 k; have := i3 k
      simp only [extra, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at *; omega

theorem use_spec {S : Sound W} {c : Case K} (empty : c.slots = []) {x : Known K} (lacks : Lacks W x.base x.free W.gems)
    (base : (W.round c.base).atMost x.base = true) (free : (c.worn.map (W.sockets.getD · 0)).sum ≤ x.free) : Closed S c := fun w l h => by
  have : l = [] := by have := h.slots; rw [empty] at this; simpa using this
  subst this
  obtain ⟨G, h1, h2, h3⟩ := all_jewels h.holds
  rw [h.worn] at h2
  refine lacks G h1 (by omega) fun k => ?_
  have := round_sum (fun g hg => S.whole g (h1 g hg)) (fun k => by have := h.full k; have := h3 k; exact (by omega : W.need[k] ≤ c.base[k] + (G.map (·[k])).sum)) k
  have := atMost_iff.mp base k
  omega

theorem both_eq (a b : Unit → Bool) : both a b = (a () && b ()) := by
  unfold both andTask
  exact Bool.and_comm ..

def Job.Good : Job K → Prop | .case c | .rows c _ => c.Good | .sets .. => True

/-- What a job has to show. -/
def Job.Closed (S : Sound W) : Job K → Prop
  | .case c => BuildProof.Closed S c
  | .sets c l => ∀ ids ∈ l, BuildProof.Closed S (c.leaf W ids)
  | .rows c l => ∀ r ∈ l, BuildProof.Closed S { c with base := c.base.add r }

/-- Did the check, or both parts of it, say yes? -/
def Says (W : World K) (lanes : Array (Thunk (Lane K))) (known : Array (Known K)) (t : Tree) (j : Job K) : Prop :=
  check W lanes known t .all j = true ∨ check W lanes known t .before j = true ∧ check W lanes known t .after j = true

theorem says_plain {lanes : Array (Thunk (Lane K))} {known : Array (Known K)} {t : Tree} {j : Job K} (h : Says W lanes known t j)
    (same : check W lanes known t .before j = check W lanes known t .all j) : check W lanes known t .all j = true := h.elim id fun h => same ▸ h.1

theorem pick_good {lanes : Array (Thunk (Lane K))} (good : ∀ x ∈ lanes, x.get.Good W) (l : List Nat) : ∀ x ∈ pickLanes lanes l, x.Good W := fun x hx => by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact good y (Array.mem_of_getElem? hy)

theorem fill_spec {S : Sound W} {c : Case K} (empty : c.slots = []) {k i : Nat} (hk : c.worn[k]? = some i) {exact : Bool} {l : List (Lane K)} (hl : ∀ x ∈ l, x.Good W)
    (h : Job.Closed S (.rows { c with base := c.base.sub (W.row i), worn := c.worn.eraseIdx k }
      ((W.fill exact i (l.map fun x => (x.over W (c.base.sub (W.row i)) (c.worn.eraseIdx k), x))).filter fun r => !closes W l ((c.base.sub (W.row i)).add r) (c.worn.eraseIdx k)))) :
    Closed S c := fun w m s => by
  have : m = [] := by have := s.slots; rw [empty] at this; simpa using this
  subst this
  have hw : (w.map (·.1))[k]? = some i := by rw [s.worn]; exact hk
  rw [List.getElem?_map] at hw
  obtain ⟨⟨i', r⟩, hr, e⟩ := Option.map_eq_some_iff.mp hw
  dsimp only at e; subst e
  have sol (q : Row K) (hq : ∀ k : Fin K, r[k] ≤ q[k]) :
      Solves S { c with base := (c.base.sub (W.row i')).add q, worn := c.worn.eraseIdx k } (w.eraseIdx k) [] := by
    refine ⟨by rw [← s.worn, ← map_eraseIdx], fun x hx => s.holds x (List.mem_of_mem_eraseIdx hx), s.slots, by simp, S.fewer s.fit fun x hx => ?_, by simpa [shorts] using s.room, fun j => ?_⟩
    · simp only [names, List.flatMap_nil, List.nil_append] at *; exact List.mem_of_mem_eraseIdx hx
    · have h1 := s.full j; have := hq j
      unfold extra at *
      rw [sum_eraseIdx (f := fun x : Nat × Row K => x.2[j] - (W.row x.1)[j]) hr] at h1
      simp only [brought, List.map_nil, List.sum_nil, Row.add_get, Row.sub_get]
      dsimp only at h1; omega
  rcases S.fill (exact := exact) (lanes := l.map fun x => (x.over W (c.base.sub (W.row i')) (c.worn.eraseIdx k), x)) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hl y hy) (s.holds _ (List.mem_of_getElem? hr)) with ⟨q, h1, h2⟩ | ⟨x, h1, h2⟩
  · have := sol q h2
    exact h q (List.mem_filter.mpr ⟨h1, by simpa using closes_spec this hl⟩) _ _ (by simpa [empty] using this)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
    have := over_spec (sol r fun _ => Int.le_refl _) (hl y hy)
    simp only [over_eq, worth_add, List.map_nil, List.sum_nil] at *; omega

theorem check_sound (S : Sound W) {lanes : Array (Thunk (Lane K))} (good : ∀ x ∈ lanes, x.get.Good W) {known : Array (Known K)}
    (hk : ∀ x ∈ known, Lacks W x.base x.free W.gems) {t : Tree} {j : Job K} (hj : j.Good) (h : Says W lanes known t j) : j.Closed S := by
  induction t generalizing j with
  | fork next ih =>
    refine ih hj (.inr ?_)
    rcases h with h | ⟨-, h⟩ <;> simpa only [check, both_eq, Bool.and_eq_true] using h
  | price i next ih =>
    match j with
    | .sets .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .case c =>
      intro w l s
      match hi : lanes[i]? with
      | none => rcases h with h | h <;> simp [check, hi] at h
      | some x =>
        obtain ⟨c1, l1, e1, g1, s1⟩ := price_spec hj s (good x (Array.mem_of_getElem? hi))
        obtain ⟨l2, s2⟩ := tighten_spec g1 s1 (f := none) (by simp)
        obtain ⟨c3, l3, e3, g3, s3⟩ := settle_spec (tighten_good g1 none) s2
        exact ih (j := .case c3) g3 (by simpa only [Says, check, hi, e1, e3, Option.bind_some] using h) _ _ s3
  | wear k i child next ih1 ih2 =>
    match j with
    | .sets .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .case c =>
      intro w l s
      match hs : c.slots[k]? with
      | none => rcases h with h | h <;> simp [check, hs] at h
      | some t =>
        have : (l.map (·.1))[k]? = some t := by rw [s.slots]; exact hs
        rw [List.getElem?_map] at this
        obtain ⟨⟨t', ps⟩, hl, e⟩ := Option.map_eq_some_iff.mp this
        dsimp only at e; subst e
        by_cases ex : ∃ p ∈ ps, t'.at p.place = i
        · obtain ⟨p, hp, hi⟩ := ex
          have lt := ((s.fills _ (List.mem_of_getElem? hl)).there p hp).1
          obtain ⟨q, hq, -⟩ := findPlace_spec (i := i) (q := 0) lt (by simpa [Slot.at, Array.getD_eq_getD_getElem?, lt] using hi) (Nat.zero_le _)
          obtain ⟨w1, l1, s1⟩ := wear_spec hj s hs hl hp hi hq
          obtain ⟨c2, l2, e2, g2, s2⟩ := settle_spec (wear_good hj hs i q) s1
          refine ih1 (j := .case c2) g2 (.inl ?_) _ _ s2
          rcases h with h | ⟨h, -⟩ <;> simp only [check, hs, hq, e2, Bool.and_eq_true] at h <;> exact h.1
        · obtain ⟨l1, s1⟩ := skip_spec s hl fun p hp e => ex ⟨p, hp, e⟩
          obtain ⟨c2, l2, e2, g2, s2⟩ := settle_spec (skip_good hj hs i) s1
          refine ih2 (j := .case c2) g2 ?_ _ _ s2
          simp only [Says, check, hs, e2, Bool.and_eq_true] at h
          exact h.imp (·.2) fun h => ⟨h.1.2, h.2.2⟩
  | use i =>
    match j with
    | .sets .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .case c =>
      have h := says_plain h rfl
      simp only [check] at h
      split at h
      · simp at h
      · next x hx =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
        exact use_spec h.1.1 (hk x (Array.mem_of_getElem? hx)) h.1.2 h.2
  | last ls next ih =>
    match j with
    | .sets .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .case c =>
      have h := says_plain h rfl
      simp only [check] at h
      split at h
      · next t ht =>
        intro w l s
        have e := s.slots
        rw [ht] at e
        match l with
        | [(t', ps)] =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
          subst e
          obtain ⟨ids, h1, h2⟩ := sets_spec hj s (pick_good good ls)
          obtain ⟨w', s'⟩ := leaf_solves s h2
          exact ih (j := .sets c _) trivial (.inl h) ids h1 _ _ s'
        | [] | _ :: _ :: _ => simp at e
      · simp at h
  | set ids child next ih1 ih2 =>
    match j with
    | .case .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .sets c l =>
      have h := says_plain h rfl
      simp only [check, Bool.and_eq_true] at h
      intro x hx
      by_cases e : x = ids
      · subst e; exact ih1 (j := .case _) (by simp [Job.Good, Case.Good, Case.leaf]) (.inl h.1)
      · exact ih2 (j := .sets c _) trivial (.inl h.2) x (List.mem_filter.mpr ⟨hx, by simpa using e⟩)
  | fill k exact ls next ih =>
    match j with
    | .sets .. | .rows .. => rcases h with h | h <;> simp [check] at h
    | .case c =>
      have h := says_plain h rfl
      simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨h1, h⟩ := h
      split at h
      · simp at h
      · next i hi => exact fill_spec h1 hi (pick_good good ls) (ih (j := .rows ..) (fun s hs => hj s hs) (.inl h))
  | row child next ih1 ih2 =>
    match j with
    | .case .. | .sets .. => rcases h with h | h <;> simp [check] at h
    | .rows c l =>
      have h := says_plain h rfl
      simp only [check] at h
      intro r hr
      match l with
      | [] => cases hr
      | q :: l =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ih1 (j := .case _) (fun s hs => hj s hs) (.inl h.1)
        · exact ih2 (j := .rows c l) (fun s hs => hj s hs) (.inl h.2) r hr
  | rest =>
    have h := says_plain h (by cases j <;> rfl)
    match j with
    | .case .. => simp [check] at h
    | .sets c l => simp only [check, List.isEmpty_iff] at h; subst h; intro _ hx; cases hx
    | .rows c l => simp only [check, List.isEmpty_iff] at h; subst h; intro _ hx; cases hx

end BuildProof
