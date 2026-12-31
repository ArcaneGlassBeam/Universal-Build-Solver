import BuildProof.Pieces
/-!
# What the jewels of a piece are worth

Some pieces need jewels with certain stats, and without a certain other one, because Atlantean would give something else
otherwise. `Want.worth` is the most that such jewels can be worth at some prices. A set of stats is a number here, with one
bit for each stat that Atlantean can give.
-/

namespace BuildProof

variable {K : Nat}

/-! ## Sets of stats -/

/-- One bit for each of these stats. -/
def bits (p : Stat → Bool) : List Stat → Nat
  | [] => 0
  | s :: l => 2 * bits p l + if p s then 1 else 0

theorem bits_testBit (p : Stat → Bool) (l : List Stat) (i : Nat) : (bits p l).testBit i = l[i]?.any p := by
  induction l generalizing i with
  | nil => simp [bits]
  | cons s l ih =>
    cases i with
    | zero => rw [bits, Nat.testBit_zero]; cases h : p s <;> simp [h] <;> omega
    | succ i =>
      rw [bits, Nat.testBit_succ, List.getElem?_cons_succ, ← ih]
      congr 1
      split <;> omega

theorem bits_lt (p : Stat → Bool) (l : List Stat) : bits p l < 2 ^ l.length := by
  induction l with
  | nil => simp [bits]
  | cons s l ih => rw [bits, List.length_cons, Nat.pow_succ]; split <;> omega

/-- Sets without a common stat. -/
theorem add_or {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = false) (i : Nat) : (a + b).testBit i = (a.testBit i || b.testBit i) := by
  induction i generalizing a b with
  | zero =>
    have := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq, decide_eq_false_iff_not] at *
    by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1 <;> simp [h1, h2] <;> omega
  | succ i ih =>
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq, decide_eq_false_iff_not] at h0
    have : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, this]
    exact ih fun i hi => by rw [← Nat.testBit_succ] at *; exact h _ hi

theorem sub_bits (n f i : Nat) : (n - (n &&& f)).testBit i = (n.testBit i && !f.testBit i) := by
  have e : n = (n &&& f) + (n ^^^ (n &&& f)) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [add_or fun i h => ?_]
    · simp only [Nat.testBit_and, Nat.testBit_xor]; cases n.testBit i <;> cases f.testBit i <;> rfl
    · simp only [Nat.testBit_and, Nat.testBit_xor] at *; revert h; cases n.testBit i <;> cases f.testBit i <;> simp
  have : n - (n &&& f) = n ^^^ (n &&& f) := by omega
  rw [this]
  simp only [Nat.testBit_and, Nat.testBit_xor]; cases n.testBit i <;> cases f.testBit i <;> rfl

/-! ## Sharing out what is needed -/

/-- What the jewels of a piece have to do: be so many, have these stats, and not have those. -/
structure Want where
  sockets : Nat
  needs : Nat
  avoid : Nat
  deriving DecidableEq

def Make.want (order : List Stat) (m : Make K) : Want := ⟨m.sockets, bits (· ∈ m.needs) order, bits (some · = m.avoid) order⟩

/-- All ways to share out these stats to at most `n` jewels. -/
def ways (size : Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, needs@(_ + 1) => ((List.range size).filter fun s => needs < 2 * s && s &&& needs = s).flatMap fun s => (ways size n (needs - s)).map (s :: ·)

/-- Do jewels that have the stats `has` cover all that is needed? -/
def Covered {α : Type _} (has : α → Nat) (l : List α) (needs : Nat) : Prop := ∀ i, needs.testBit i = true → ∃ x ∈ l, (has x).testBit i = true

theorem covered_less {α : Type _} {has : α → Nat} {l : List α} {needs k : Nat} {x : α} (hk : l[k]? = some x) (h : Covered has l needs) :
    Covered has (l.eraseIdx k) (needs - (needs &&& has x)) := fun i hi => by
  rw [sub_bits] at hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  obtain ⟨y, hy, h1⟩ := h i hi.1
  rcases mem_eraseIdx hk hy with rfl | hy
  · rw [h1] at hi; simp at hi
  · exact ⟨y, hy, h1⟩

/-- `f k`: at least the worth of any of these jewels that has the stats `k`. -/
theorem ways_spec {α : Type _} {has : α → Nat} {g : α → Int} {f : Nat → Int} {size n needs : Nat} {l : List α}
    (hf : ∀ x ∈ l, ∀ k, (∀ i, k.testBit i = true → (has x).testBit i = true) → g x ≤ f k) (len : l.length ≤ n) (cover : Covered has l needs)
    (lt : needs < size) : ∃ w ∈ ways size n needs, w.length ≤ n ∧ (l.map g).sum ≤ (w.map f).sum + (n - w.length : Nat) * max 0 (f 0) := by
  induction n generalizing needs l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    match needs with
    | 0 => exact ⟨[], by simp [ways], by simp, by simp⟩
    | m + 1 =>
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.succ_ne_zero m)
      obtain ⟨x, hx, -⟩ := cover i hi
      cases hx
  | succ n ih =>
    match hn : needs with
    | 0 =>
      refine ⟨[], by simp [ways], by simp, ?_⟩
      have h1 := sum_le (l := l) (f := g) (g := fun _ => max 0 (f 0)) fun x hx => by
        have := hf x hx 0 (by simp); omega
      rw [sum_const] at h1
      have : max 0 (f 0) * (l.length : Int) ≤ max 0 (f 0) * ((n + 1 : Nat) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_comm _ (max 0 (f 0))]
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.sub_zero]; omega
    | m + 1 =>
      have pos : m + 1 ≠ 0 := Nat.succ_ne_zero m
      obtain ⟨x, hx, h1⟩ := cover _ (Nat.testBit_log2 pos)
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      have le : (m + 1) &&& has x ≤ m + 1 := Nat.and_le_left
      obtain ⟨w, w1, w2, w3⟩ := ih (fun y hy => hf y (List.mem_of_mem_eraseIdx hy)) (by rw [List.length_eraseIdx, ite_eq_left hlt]; omega) (covered_less hk cover) (by omega)
      refine ⟨((m + 1) &&& has x) :: w, ?_, by simp; omega, ?_⟩
      · rw [ways]
        refine List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, List.mem_map_of_mem w1⟩
        have big := Nat.ge_two_pow_of_testBit (x := (m + 1) &&& has x) (i := (m + 1).log2) (by rw [Nat.testBit_and, Nat.testBit_log2 pos, h1]; rfl)
        have := Nat.lt_log2_self (n := m + 1)
        rw [Nat.pow_succ] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, Nat.eq_of_testBit_eq fun i => ?_⟩
        simp only [Nat.testBit_and]; cases (m + 1).testBit i <;> cases (has x).testBit i <;> rfl
      · rw [sum_eraseIdx (f := g) hk]
        have := hf x hx ((m + 1) &&& has x) fun i hi => by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
        have e : n + 1 - (((m + 1) &&& has x) :: w).length = n - w.length := by simp
        rw [e]
        simp only [List.map_cons, List.sum_cons]; omega

/-! ## The best jewels -/

/-- This is for something that is impossible. -/
def worst : Int := -2147483648

/-- From the best jewels with exactly these stats to the best with at least these, one stat after the other. -/
def above (b : Nat) (t : Array Int) : Array Int := let step := 2 ^ b; t.mapIdx fun k x => if k.testBit b then x else max x (t.getD (k + step) x)
def atLeast (n : Nat) (top : Array Int) (none_ : Int) (avoid : Nat) : Array Int :=
  (List.range n).foldl (fun t b => above b t) (top.mapIdx fun k x => if k &&& avoid = 0 then x else none_)

theorem atLeast_spec {n : Nat} {top : Array Int} (size : top.size = 2 ^ n) (none_ : Int) {avoid j k : Nat} (hj : j < 2 ^ n) (sub : ∀ i, k.testBit i = true → j.testBit i = true)
    (av : j &&& avoid = 0) : top.getD j 0 ≤ (atLeast n top none_ avoid).getD k 0 := by
  have key (m : Nat) : ((List.range m).foldl (fun t b => above b t) (top.mapIdx fun k x => if k &&& avoid = 0 then x else none_)).size = 2 ^ n ∧
      ∀ k, (∀ i, k.testBit i = true → j.testBit i = true) → (∀ i ≥ m, k.testBit i = j.testBit i) →
        top.getD j 0 ≤ ((List.range m).foldl (fun t b => above b t) (top.mapIdx fun k x => if k &&& avoid = 0 then x else none_)).getD k 0 := by
    induction m with
    | zero =>
      refine ⟨by simpa using size, fun k _ h => ?_⟩
      have : k = j := Nat.eq_of_testBit_eq fun i => h i (Nat.zero_le _)
      subst this
      have hk : k < top.size := by omega
      simp only [List.range_zero, List.foldl_nil, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, av, ite_true]
      exact Int.le_refl _
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range m).foldl (fun t b => above b t) (top.mapIdx fun k x => if k &&& avoid = 0 then x else none_) = t at *
      refine ⟨by simpa [above] using h1, fun k hs h => ?_⟩
      have hk : k < t.size := by rw [h1]; exact Nat.lt_of_le_of_lt (Nat.le_of_testBit hs) hj
      have e : (above m t).getD k 0 = if k.testBit m then t[k] else max t[k] (t.getD (k + 2 ^ m) t[k]) := by
        simp only [above, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      have get : t.getD k 0 = t[k] := by simp [Array.getD_eq_getD_getElem?, hk]
      rw [e]
      by_cases same : k.testBit m = j.testBit m
      · have := h2 k hs fun i hi => by
          rcases Nat.lt_or_eq_of_le hi with hi | rfl
          · exact h i hi
          · exact same
        rw [get] at this
        split <;> omega
      · have hm : k.testBit m = false := by
          cases hk : k.testBit m with
          | false => rfl
          | true => rw [hk, hs m hk] at same; exact absurd rfl same
        rw [hm] at same
        have hjm : j.testBit m = true := by cases h : j.testBit m <;> simp_all
        have add (i) : (k + 2 ^ m).testBit i = (k.testBit i || decide (m = i)) := by
          rw [add_or fun i hi => ?_, Nat.testBit_two_pow]
          rw [Nat.testBit_two_pow]
          simp only [decide_eq_false_iff_not]
          intro e; subst e; rw [hm] at hi; cases hi
        have s2 : ∀ i, (k + 2 ^ m).testBit i = true → j.testBit i = true := fun i hi => by
          rw [add, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with hi | rfl
          · exact hs i hi
          · exact hjm
        have := h2 (k + 2 ^ m) s2 fun i hi => by
          rw [add]
          rcases Nat.lt_or_eq_of_le hi with hi | rfl
          · rw [h i hi]; simp; omega
          · simp [hjm]
        have hk2 : k + 2 ^ m < t.size := by rw [h1]; exact Nat.lt_of_le_of_lt (Nat.le_of_testBit s2) hj
        have g1 : t.getD (k + 2 ^ m) 0 = t[k + 2 ^ m] := by simp [Array.getD_eq_getD_getElem?, hk2]
        have g2 : t.getD (k + 2 ^ m) t[k] = t[k + 2 ^ m] := by simp [Array.getD_eq_getD_getElem?, hk2]
        rw [ite_eq_right (by rw [hm]; exact Bool.false_ne_true), g2]
        rw [g1] at this; omega
  exact (key n).2 k sub fun i hi => by
    have hk := Nat.lt_of_le_of_lt (Nat.le_of_testBit sub) hj
    have p := Nat.pow_le_pow_right (n := 2) (by omega) hi
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj p)]

/-- What so many jewels are worth at most, if they are shared out in one of these ways. `t`: what the best jewel with each choice of stats is worth. -/
def Want.worth (none_ : Int) (sockets : Nat) (ways : List (List Nat)) (t : Array Int) : Int :=
  let any := max 0 (t.getD 0 0)
  ways.foldl (fun s w => max s (w.foldl (fun s k => s + t.getD k 0) ((sockets - w.length : Nat) * any))) none_

theorem want_worth {α : Type _} {has : α → Nat} {g : α → Int} {n sockets needs avoid : Nat} {top : Array Int} (size : top.size = 2 ^ n) (none_ : Int) {l : List α}
    (hl : ∀ x ∈ l, has x < 2 ^ n ∧ has x &&& avoid = 0 ∧ g x ≤ top.getD (has x) 0) (len : l.length ≤ sockets) (cover : Covered has l needs) (lt : needs < 2 ^ n) :
    (l.map g).sum ≤ Want.worth none_ sockets (ways (2 ^ n) sockets needs) (atLeast n top none_ avoid) := by
  obtain ⟨w, w1, -, w3⟩ := ways_spec (f := fun k => (atLeast n top none_ avoid).getD k 0) (fun x hx k hk => by
    obtain ⟨h1, h2, h3⟩ := hl x hx
    exact Int.le_trans h3 (atLeast_spec size none_ h1 hk h2)) len cover lt
  have sum (w : List Nat) (s : Int) : w.foldl (fun s k => s + (atLeast n top none_ avoid).getD k 0) s = s + (w.map fun k => (atLeast n top none_ avoid).getD k 0).sum := by
    induction w generalizing s with
    | nil => simp
    | cons a w ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  have key (l : List (List Nat)) (f : List Nat → Int) (s : Int) : s ≤ l.foldl (fun s w => max s (f w)) s ∧ ∀ w ∈ l, f w ≤ l.foldl (fun s w => max s (f w)) s := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max s (f a))
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro x (rfl | hx)
      · omega
      · exact h2 x hx
  have := (key (ways (2 ^ n) sockets needs) (fun w => w.foldl (fun s k => s + (atLeast n top none_ avoid).getD k 0) ((sockets - w.length : Nat) * max 0 ((atLeast n top none_ avoid).getD 0 0))) none_).2 w w1
  rw [sum] at this
  unfold Want.worth
  dsimp only at this w3 ⊢
  omega

end BuildProof
