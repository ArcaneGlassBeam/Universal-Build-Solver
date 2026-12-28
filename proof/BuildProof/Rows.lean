import BuildProof.Bounds
import BuildProof.Cases
/-!
# Pieces and jewels as rows of whole numbers

A `Rule` says that some whole-number combination of the tenths of a build has to reach a number. This file gives every
piece and every jewel one number per rule, and `slot_covered` proves that together they are at least what the slot
brings on the site.
-/

namespace BuildProof

/-- The tenths of the stats, each times its factor, have to add up to at least `need`. -/
structure Rule where
  terms : List (Stat × Int)
  need : Int

def Rule.value (r : Rule) (t : Stat → Int) : Int := (r.terms.map fun x => x.2 * t x.1).sum

/-- Stats that hardly anything has. For them it matters that rounding can't take a tenth from nothing. -/
def rare (s : Stat) : Bool := s = Stat.insanity || s = Stat.drawback

/-- What some of the parts of a slot add up to. `lo`: `lowOf` of all of them. `n`: how many there are. -/
@[ext] structure Part where
  lo : Vector Int 12
  n : Vector Int 12

def Part.zero : Part := ⟨.replicate 12 0, .replicate 12 0⟩
def Part.add (p q : Part) : Part := ⟨p.lo.zipWith (· + ·) q.lo, p.n.zipWith (· + ·) q.n⟩
def Part.of (x : Stats) : Part := let v := Vector.ofFn x; ⟨v.map lowOf, v.map someOf⟩

/-- Is no number of a single part beyond 2048? -/
def Part.small (p : Part) : Bool := p.lo.all fun x => -343597383680 ≤ x ∧ x < 343597383680

/-- The most and the least that the parts can make of a slot, without the jewels. -/
def Part.high (p : Part) (s : Stat) : Int := highTenths p.lo[s] p.n[s]
def Part.low (p : Part) (s : Stat) : Int := if rare s ∧ p.n[s] = 0 ∧ p.lo[s] = 0 then 0 else lowTenths p.lo[s]

/-- What a piece brings for a rule. -/
def Rule.piece (r : Rule) (p : Part) : Int := (r.terms.map fun x => x.2 * if 0 ≤ x.2 then p.high x.1 else p.low x.1).sum

/-- What a jewel brings for a rule. `k`: the jewel in tenths. -/
def Rule.jewel (r : Rule) (k : Stat → Int) : Int :=
  (r.terms.map fun x => x.2 * if x.2 < 0 ∧ rare x.1 then least (k x.1) else k x.1).sum

theorem Part.zero_lo (s : Stat) : Part.zero.lo[s] = 0 := by simp [Part.zero]
theorem Part.zero_n (s : Stat) : Part.zero.n[s] = 0 := by simp [Part.zero]
theorem Part.add_lo (p q : Part) (s : Stat) : (p.add q).lo[s] = p.lo[s] + q.lo[s] := by simp [Part.add]
theorem Part.add_n (p q : Part) (s : Stat) : (p.add q).n[s] = p.n[s] + q.n[s] := by simp [Part.add]
theorem Part.of_lo (x : Stats) (s : Stat) : (Part.of x).lo[s] = lowOf (x s) := by simp [Part.of]
theorem Part.of_n (x : Stats) (s : Stat) : (Part.of x).n[s] = someOf (x s) := by simp [Part.of]

theorem Part.of_zero {x : Stats} (h : ∀ s, x s = 0) : Part.of x = Part.zero := by
  ext i hi
  · have := Part.of_lo x ⟨i, hi⟩
    simp only [Fin.getElem_fin] at this
    rw [this, h, lowOf, Rat.zero_mul]; simp [Part.zero]; rfl
  · have := Part.of_n x ⟨i, hi⟩
    simp only [Fin.getElem_fin] at this
    rw [this, h]; simp [Part.zero, someOf]

theorem Part.small_of {x : Stats} (h : (Part.of x).small = true) (s : Stat) : Within 2048 (x s) := by
  unfold Part.small at h
  have := Vector.all_eq_true.mp h s.val s.isLt
  simp only [decide_eq_true_eq] at this
  have e := Part.of_lo x s
  simp only [Fin.getElem_fin] at e
  rw [e] at this
  have h1 := lowOf_near (x s)
  have h2 := cast_range (a := -343597383680) (b := 343597383679) (k := lowOf (x s)) (by omega)
  have : (someOf (x s) : Rat) ≤ (1 : Int) := Rat.intCast_le_intCast.mpr (by unfold someOf; split <;> omega)
  unfold Within; grind

theorem sum_mul (a : Int) (l : List Int) : (l.map (a * ·)).sum = a * l.sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- Adding up by rows or by columns gives the same. -/
theorem sum_swap (l : List α) (m : List β) (f : α → Int) (g : α → β → Int) :
    (l.map fun x => f x + (m.map (g x)).sum).sum = (l.map f).sum + (m.map fun y => (l.map fun x => g x y).sum).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction m with
    | nil => rfl
    | cons y m ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have : (m.map fun y => g x y + (l.map fun x => g x y).sum).sum = (m.map (g x)).sum + (m.map fun y => (l.map fun x => g x y).sum).sum := by
      clear ih
      induction m with
      | nil => rfl
      | cons y m ih => simp only [List.map_cons, List.sum_cons]; omega
    omega

/-- A slot brings at most what its piece and its jewels are said to bring. -/
theorem slot_covered (r : Rule) {a c : Stat → List Rat} {ks : List (Stat → Int)} {p : Part}
    (hp : ∀ s, ∀ x ∈ a s ++ c s, Within 2048 x) (hk : ∀ k ∈ ks, ∀ s, -4096 ≤ k s ∧ k s ≤ 4096)
    (count : ∀ s, (a s ++ c s).length ≤ 7) (sockets : ks.length ≤ 9)
    (hlo : ∀ s, p.lo[s] = ((a s ++ c s).map lowOf).sum) (hn : ∀ s, p.n[s] = ((a s ++ c s).map someOf).sum) :
    r.value (fun s => tenthsOf (fsum (a s ++ ks.map (fun k => shown (k s)) ++ c s))) ≤ r.piece p + (ks.map r.jewel).sum := by
  have e : (ks.map r.jewel) = ks.map fun k => (r.terms.map fun x => x.2 * if x.2 < 0 ∧ rare x.1 then least (k x.1) else k x.1).sum := rfl
  rw [e]
  unfold Rule.value Rule.piece
  rw [← sum_swap r.terms ks (fun x => x.2 * if 0 ≤ x.2 then p.high x.1 else p.low x.1)
    (fun x k => x.2 * if x.2 < 0 ∧ rare x.1 then least (k x.1) else k x.1)]
  refine sum_le fun x _ => ?_
  obtain ⟨s, m⟩ := x
  dsimp only
  have b := slot_bounds (ks := ks.map (· s)) (hp s) (by simpa using fun k hk' => hk k hk' s) (count s) (by simpa using sockets)
  simp only [List.map_map, Function.comp_def] at b
  rw [← hlo, ← hn] at b
  obtain ⟨b1, b2, b3, -, -⟩ := b
  generalize tenthsOf (fsum (a s ++ ks.map (fun k => shown (k s)) ++ c s)) = t at *
  have pull (f : (Stat → Int) → Int) : (ks.map fun k => m * f k).sum = m * (ks.map f).sum := by
    rw [← sum_mul, List.map_map]; rfl
  rw [pull (fun k => if m < 0 ∧ rare s then least (k s) else k s), ← Int.mul_add]
  by_cases hm : 0 ≤ m
  · have : ¬ (m < 0 ∧ rare s = true) := by omega
    simp only [hm, this, ite_true, ite_false]
    exact Int.mul_le_mul_of_nonneg_left (by unfold Part.high; omega) hm
  · have hm' : m < 0 := by omega
    simp only [hm, ite_false, hm', true_and]
    refine Int.mul_le_mul_of_nonpos_left (by omega) ?_
    unfold Part.low
    have weak : (ks.map fun k => least (k s)).sum ≤ (ks.map fun k => k s).sum := sum_le fun k _ => by unfold least; split <;> omega
    by_cases hr : rare s = true
    · simp only [hr, true_and, ite_true]
      split
      · next h => have := b3 h.1; omega
      · omega
    · simp only [hr, false_and, ite_false, Bool.false_eq_true]
      omega

/-! ## A quick bound

There are millions of ways to put a piece together, and almost all of them are far from good enough. What a piece brings
is not quite the sum of what its parts bring, because the slot is rounded down once at the end. `raw` is that sum before
rounding, in units of 1/2^24 tenths, so it only has to be worked out once for each part. -/

def rawTerm (x : Stat × Int) (lo n : Int) : Int := x.2 * if 0 ≤ x.2 then lo + n else if rare x.1 then 0 else lo
def Rule.raw (r : Rule) (p : Part) : Int := (r.terms.map fun x => rawTerm x p.lo[x.1] p.n[x.1]).sum
/-- The rare stats with a negative factor, exactly. -/
def Rule.held (r : Rule) (p : Part) : Int := (r.terms.map fun x => x.2 * if x.2 < 0 ∧ rare x.1 then p.low x.1 else 0).sum
/-- What rounding can take from the other stats with a negative factor. -/
def Rule.waste (r : Rule) : Int := (r.terms.map fun x => x.2 * if x.2 < 0 ∧ ¬ rare x.1 then -unit else 0).sum

theorem Rule.raw_add (r : Rule) (p q : Part) : r.raw (p.add q) = r.raw p + r.raw q := by
  unfold Rule.raw
  have add (x : Stat × Int) (a b c d : Int) : rawTerm x (a + b) (c + d) = rawTerm x a c + rawTerm x b d := by
    unfold rawTerm
    rw [← Int.mul_add]; congr 1; split
    · omega
    · split <;> omega
  simp only [Part.add_lo, Part.add_n, add]
  induction r.terms with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Has the part none of the rare stats? -/
def Part.common (p : Part) : Bool := (List.finRange 12).all fun s => !rare s || (p.lo[s] = 0 && p.n[s] = 0)

/-- `q` has none of the rare stats: then this bounds what the two parts bring together. -/
theorem Rule.piece_le (r : Rule) (p q : Part) (hq : q.common = true) :
    unit * r.piece (p.add q) ≤ r.raw p + r.raw q + unit * r.held p + r.waste := by
  rw [← Rule.raw_add]
  have hq : ∀ s, rare s = true → q.lo[s] = 0 ∧ q.n[s] = 0 := fun s hs => by
    have := List.all_eq_true.mp hq s (List.mem_finRange s)
    simpa [hs] using this
  unfold Rule.piece Rule.raw Rule.held Rule.waste rawTerm
  induction r.terms with
  | nil => simp
  | cons x l ih =>
    obtain ⟨s, a⟩ := x
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    have : unit * (a * if 0 ≤ a then (p.add q).high s else (p.add q).low s)
        ≤ a * (if 0 ≤ a then (p.add q).lo[s] + (p.add q).n[s] else if rare s = true then 0 else (p.add q).lo[s])
          + unit * (a * if a < 0 ∧ rare s = true then p.low s else 0) + a * (if a < 0 ∧ ¬ rare s = true then -unit else 0) := by
      by_cases ha : 0 ≤ a
      · have h1 : ¬ (a < 0 ∧ rare s = true) := by omega
        have h2 : ¬ (a < 0 ∧ ¬ rare s = true) := by omega
        simp only [ha, h1, h2, ite_true, ite_false, Int.mul_zero, Int.add_zero]
        rw [Int.mul_left_comm]
        exact Int.mul_le_mul_of_nonneg_left (by unfold Part.high highTenths unit; omega) ha
      · have hn : a < 0 := by omega
        by_cases hs : rare s = true
        · have e : (p.add q).low s = p.low s := by
            unfold Part.low
            rw [Part.add_lo, Part.add_n, (hq s hs).1, (hq s hs).2, Int.add_zero, Int.add_zero]
          simp only [ha, hn, hs, e, ite_true, ite_false, true_and, not_true_eq_false, and_false, Int.mul_zero, Int.add_zero, Int.zero_add]
          exact Int.le_refl _
        · simp only [ha, hn, hs, ite_true, ite_false, true_and, not_false_eq_true, Bool.false_eq_true, Int.mul_zero, Int.add_zero, and_true]
          rw [Int.mul_left_comm, ← Int.mul_add]
          refine Int.mul_le_mul_of_nonpos_left (by omega) ?_
          unfold Part.low
          simp only [hs, false_and, ite_false, Bool.false_eq_true]
          unfold lowTenths unit; omega
    omega

end BuildProof
