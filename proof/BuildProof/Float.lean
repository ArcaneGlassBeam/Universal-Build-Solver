/-!
# The site's arithmetic

The site calculates in JavaScript, so every number is an IEEE 754 double. Lean's own `Float` is a black box to
its logic, so nothing can be proved about it. Here a double is the rational number it stands for, and every
operation is the exact one followed by `rnd`, which rounds to the nearest double, ties to even. That is the
definition of double arithmetic, except that `rnd` knows no overflow and no subnormal numbers. The stats of a
build are nowhere near either.
-/

namespace BuildProof

/-- The whole number nearest to `x`. Halfway between two, it is the even one. -/
def nearestEven (x : Rat) : Int :=
  let f := x.floor
  if x - f < 1/2 then f else if 1/2 < x - f then f + 1 else if f % 2 = 0 then f else f + 1

/-- The `e` with `2^e ≤ |q| < 2^(e+1)`, for `q ≠ 0`. -/
def exponent (q : Rat) : Int :=
  let e : Int := (q.num.natAbs.log2 : Int) - q.den.log2
  if (2 : Rat) ^ e ≤ q.abs then e else e - 1

/-- The double nearest to `q`: 53 significant bits, ties to even. -/
def rnd (q : Rat) : Rat :=
  if q = 0 then 0 else
  let ulp : Rat := 2 ^ (exponent q - 52)
  nearestEven (q / ulp) * ulp

/-- Addition of doubles. -/
def fadd (x y : Rat) : Rat := rnd (x + y)
/-- Multiplication of doubles. -/
def fmul (x y : Rat) : Rat := rnd (x * y)
/-- Division of doubles. -/
def fdiv (x y : Rat) : Rat := rnd (x / y)

@[inherit_doc] infixl:65 " +ᶠ " => fadd
@[inherit_doc] infixl:70 " *ᶠ " => fmul
@[inherit_doc] infixl:70 " /ᶠ " => fdiv

/-! ## How far off rounding can be -/

theorem nearestEven_near (x : Rat) : (nearestEven x : Rat) ≤ x + 1/2 ∧ x ≤ nearestEven x + 1/2 := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  have h3 : ((x.floor + 1 : Int) : Rat) = x.floor + 1 := by simp
  unfold nearestEven
  dsimp only
  split
  · constructor <;> grind
  · split
    · constructor <;> grind
    · split <;> constructor <;> grind

theorem nearestEven_int (n : Int) : nearestEven n = n := by
  unfold nearestEven
  simp only [Rat.floor_intCast]
  have : (n : Rat) - n < 1/2 := by grind
  simp [this]

theorem two_zpow_pos (e : Int) : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide)

theorem two_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b := Rat.zpow_add (by decide) a b

theorem one_le_two_pow (n : Nat) : (1 : Rat) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ]; grind

theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [two_zpow_add, Rat.zpow_natCast]
  have := Rat.mul_le_mul_of_nonneg_left (one_le_two_pow n) (Rat.le_of_lt (two_zpow_pos a))
  grind

theorem abs_eq_div (q : Rat) : q.abs * q.den = q.num.natAbs := by
  have hd : (q.den : Rat) ≠ 0 := by simp [q.den_nz]
  have h : q * q.den = q.num := by
    have e : (q.num : Rat) / (q.den : Int) = q := by rw [← Rat.divInt_eq_div]; exact Rat.num_divInt_den q
    have := Rat.div_mul_cancel (a := q.num) hd
    rwa [show ((q.num : Rat) / q.den) = q from e] at this
  have cast (n : Int) (hn : 0 ≤ n) : ((n.natAbs : Nat) : Rat) = n := by
    have : ((n.natAbs : Int) : Rat) = n := by congr 1; omega
    exact this
  rcases Rat.le_total (a := 0) (b := q) with h0 | h0
  · rw [Rat.abs_of_nonneg h0, h, cast _ (Rat.num_nonneg.mpr h0)]
  · rw [Rat.abs_of_nonpos h0, Rat.neg_mul, h, ← Rat.intCast_neg, ← Int.natAbs_neg, cast]
    have : 0 ≤ (-q).num := Rat.num_nonneg.mpr (by grind)
    simpa using this

theorem exponent_le (q : Rat) (hq : q ≠ 0) : (2 : Rat) ^ exponent q ≤ q.abs := by
  unfold exponent
  dsimp only
  split
  · assumption
  · have hn : q.num.natAbs ≠ 0 := by simpa using hq
    have h1 : ((2 ^ q.num.natAbs.log2 : Nat) : Rat) ≤ q.num.natAbs := Rat.natCast_le_natCast.mpr (Nat.log2_self_le hn)
    have h2 : (q.den : Rat) ≤ ((2 ^ (q.den.log2 + 1) : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_log2_self)
    rw [← abs_eq_div] at h1
    have hd : (0 : Rat) < q.den := Rat.natCast_pos.mpr q.den_pos
    have ha : 0 ≤ q.abs := Rat.abs_nonneg
    apply Rat.le_of_mul_le_mul_right _ (two_zpow_pos ((q.den.log2 + 1 : Nat) : Int))
    rw [← two_zpow_add]
    have e : (q.num.natAbs.log2 : Int) - q.den.log2 - 1 + ((q.den.log2 + 1 : Nat) : Int) = (q.num.natAbs.log2 : Nat) := by omega
    rw [e, Rat.zpow_natCast, Rat.zpow_natCast]
    simp only [Rat.natCast_pow] at h1 h2
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 ha)

/-- Rounding is off by at most one part in 2^53. -/
theorem rnd_near (q : Rat) : rnd q ≤ q + q.abs / 2 ^ 53 ∧ q ≤ rnd q + q.abs / 2 ^ 53 := by
  unfold rnd
  split
  · next h => subst h; rw [Rat.abs_zero]; constructor <;> decide +kernel
  · next h =>
    have hu := two_zpow_pos (exponent q - 52)
    have hle := exponent_le q h
    have e : (2 : Rat) ^ exponent q = 2 ^ (exponent q - 52) * 2 ^ 52 := by
      rw [← Rat.zpow_natCast, ← two_zpow_add]; congr 1; omega
    rw [e] at hle
    obtain ⟨n1, n2⟩ := nearestEven_near (q / 2 ^ (exponent q - 52))
    have c : q / 2 ^ (exponent q - 52) * 2 ^ (exponent q - 52) = q := Rat.div_mul_cancel (by grind)
    dsimp only
    generalize (2 : Rat) ^ (exponent q - 52) = u at *
    generalize (nearestEven (q / u) : Rat) = k at *
    have m1 := Rat.mul_le_mul_of_nonneg_right n1 (Rat.le_of_lt hu)
    have m2 := Rat.mul_le_mul_of_nonneg_right n2 (Rat.le_of_lt hu)
    rw [Rat.add_mul, c] at m1
    rw [Rat.add_mul] at m2
    rw [c] at m2
    have p : (2 : Rat) ^ 53 = 9007199254740992 := by decide +kernel
    have p' : (2 : Rat) ^ 52 = 4503599627370496 := by decide +kernel
    rw [p]; rw [p'] at hle
    constructor <;> grind

/-- Whole numbers below 2^53 are doubles. -/
theorem rnd_int (n : Int) (h : (n : Rat).abs < 2 ^ 53) : rnd n = n := by
  unfold rnd
  split
  · next h0 => exact h0.symm
  · next h0 =>
    dsimp only
    have hle := exponent_le _ h0
    have he : exponent (n : Rat) ≤ 52 := by
      apply Decidable.byContradiction
      intro hc
      have := two_zpow_le (show (53 : Int) ≤ exponent (n : Rat) by omega)
      have e : (2 : Rat) ^ (53 : Int) = 2 ^ 53 := Rat.zpow_natCast 2 53
      grind
    have hu := two_zpow_pos (exponent (n : Rat) - 52)
    have e : (n : Rat) / 2 ^ (exponent (n : Rat) - 52) = ((n * 2 ^ (52 - exponent (n : Rat)).toNat : Int) : Rat) := by
      have : (1 : Rat) = 2 ^ ((52 - exponent (n : Rat)).toNat : Int) * 2 ^ (exponent (n : Rat) - 52) := by
        rw [← two_zpow_add]
        have : ((52 - exponent (n : Rat)).toNat : Int) + (exponent (n : Rat) - 52) = 0 := by omega
        rw [this]; rfl
      rw [Rat.div_def]
      have inv : (2 ^ (exponent (n : Rat) - 52) : Rat)⁻¹ = 2 ^ ((52 - exponent (n : Rat)).toNat : Int) := by
        have := congrArg (· * (2 ^ (exponent (n : Rat) - 52) : Rat)⁻¹) this
        simp only [Rat.one_mul, Rat.mul_assoc] at this
        rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      rw [inv, Rat.zpow_natCast]
      simp
    rw [e, nearestEven_int, ← e]
    exact Rat.div_mul_cancel (by grind)

theorem rnd_zero : rnd 0 = 0 := by simp [rnd]

end BuildProof
