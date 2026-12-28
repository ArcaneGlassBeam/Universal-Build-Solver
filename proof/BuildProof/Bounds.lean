import BuildProof.Rules
/-!
# From doubles to whole numbers

The site adds up doubles and rounds down to tenths, so the order of the parts can matter. The checker only wants whole
numbers. This file proves how far apart the two can be: `slot_le` and `le_slot` bound a slot by a sum of whole numbers,
and `raw_eq` says that the total is exactly the sum of its slots.
-/

namespace BuildProof

/-- `x` is between `-b` and `b`. -/
def Within (b x : Rat) : Prop := -b ≤ x ∧ x ≤ b

/-- `x` and `y` are at most `e` apart. -/
def Near (e x y : Rat) : Prop := x ≤ y + e ∧ y ≤ x + e

theorem rnd_within {b q : Rat} (h : Within b q) : Near (b / 2 ^ 53) (rnd q) q := by
  have ⟨h1, h2⟩ := rnd_near q
  have ha : q.abs ≤ b := by unfold Rat.abs; unfold Within at h; grind
  have : q.abs / 2 ^ 53 ≤ b / 2 ^ 53 := by grind
  unfold Near; grind

theorem cast_range {a k b : Int} (h : a ≤ k ∧ k ≤ b) : (a : Rat) ≤ k ∧ (k : Rat) ≤ b :=
  ⟨Rat.intCast_le_intCast.mpr h.1, Rat.intCast_le_intCast.mpr h.2⟩

/-- Adding up to 16 doubles below 2^15: every addition is off by at most 2^-34. -/
theorem foldl_near {l : List Rat} {a n : Rat} (hn : n + l.length ≤ 16) (h0 : 0 ≤ n) (ha : Within (n * 32768) a)
    (hl : ∀ x ∈ l, Within 32767 x) : Near (l.length / 17179869184) (l.foldl (· +ᶠ ·) a) (a + l.sum) := by
  induction l generalizing a n with
  | nil => simp [Near]; grind
  | cons x l ih =>
    have hx := hl x (by simp)
    simp only [List.length_cons, Rat.natCast_add] at hn ⊢
    have hlen : (0 : Rat) ≤ l.length := by exact_mod_cast Nat.zero_le _
    have r := rnd_within (b := 16 * 32768) (q := a + x) (by unfold Within at *; grind)
    have := ih (a := a +ᶠ x) (n := n + 1) (by grind) (by grind) (by unfold fadd Within Near at *; grind) (fun y hy => hl y (by simp [hy]))
    simp only [List.foldl_cons, List.sum_cons]
    unfold fadd Near at *
    grind

theorem fsum_near {l : List Rat} (hn : l.length ≤ 16) (hl : ∀ x ∈ l, Within 32767 x) :
    Near (l.length / 17179869184) (fsum l) l.sum := by
  have hn : (l.length : Rat) ≤ (16 : Nat) := by exact_mod_cast hn
  have := foldl_near (l := l) (a := 0) (n := 0) (by grind) (by grind) (by unfold Within; grind) hl
  rwa [Rat.zero_add] at this

/-- A sum of zeros is zero, without any rounding. -/
theorem fsum_zero {l : List Rat} (h : ∀ x ∈ l, x = 0) : fsum l = 0 := by
  unfold fsum
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, h x (by simp)]
    have : (0 : Rat) +ᶠ 0 = 0 := by unfold fadd; rw [Rat.add_zero]; exact rnd_zero
    rw [this]
    exact ih fun y hy => h y (by simp [hy])

/-! ## A slot -/

/-- A part in units of 1/2^24 tenths, rounded down. -/
def lowOf (p : Rat) : Int := (p * 167772160).floor
/-- Is this a multiple of 1/2? Sums of those have no noise. -/
def Halved (p : Rat) : Prop := ∃ n : Int, p = n / 2
/-- 1 if the part is not a multiple of 1/2. -/
def someOf (p : Rat) : Int := if (p * 2).den = 1 then 0 else 1

theorem halved_of {p : Rat} (h : (p * 2).den = 1) : Halved p := ⟨(p * 2).num, by
  have e : ((p * 2).num : Rat) = p * 2 := by
    have := Rat.mkRat_self (p * 2)
    rw [h, Rat.mkRat_one] at this; exact this
  rw [e]; grind⟩

theorem lowOf_halved {p : Rat} (h : Halved p) : (lowOf p : Rat) = p * 167772160 := by
  obtain ⟨n, rfl⟩ := h
  have : (n : Rat) / 2 * 167772160 = ((n * 83886080 : Int) : Rat) := by rw [Rat.intCast_mul]; grind
  unfold lowOf
  rw [this, Rat.floor_intCast]

theorem lowOf_near (p : Rat) : (lowOf p : Rat) ≤ p * 167772160 ∧ p * 167772160 ≤ lowOf p + someOf p := by
  unfold lowOf someOf
  split
  · next h => have := lowOf_halved (halved_of h); unfold lowOf at this; grind
  · have h1 := Rat.floor_le (p * 167772160)
    have h2 := Rat.lt_floor_add_one (p * 167772160)
    grind

theorem parts_near (l : List Rat) :
    ((l.map lowOf).sum : Rat) ≤ l.sum * 167772160 ∧ l.sum * 167772160 ≤ (l.map lowOf).sum + (l.map someOf).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons p l ih =>
    have := lowOf_near p
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add]
    grind

theorem some_zero {l : List Rat} (h : (l.map someOf).sum = 0) : ∀ p ∈ l, Halved p := by
  have pos (l : List Rat) : 0 ≤ (l.map someOf).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons, List.sum_cons, someOf]; split <;> omega
  induction l with
  | nil => simp
  | cons p l ih =>
    have := pos l
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hp : (p * 2).den = 1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact halved_of hp
      · exact ih (by simp only [someOf, hp] at h; simpa using h) q hq
    · simp only [someOf, hp, ite_false] at h; omega

theorem low_halved {l : List Rat} (h : ∀ p ∈ l, Halved p) : ((l.map lowOf).sum : Rat) = l.sum * 167772160 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have := lowOf_halved (h p (by simp))
    have := ih fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add]
    grind

/-- Multiples of 1/2 below 2^52 are doubles. -/
theorem rnd_halved {q : Rat} (hq : Halved q) (h : q.abs < 2 ^ 52) : rnd q = q := by
  obtain ⟨n, rfl⟩ := hq
  unfold rnd
  split
  · next h0 => exact h0.symm
  · next h0 =>
    dsimp only
    have hle := exponent_le _ h0
    have he : exponent ((n : Rat) / 2) ≤ 51 := by
      apply Decidable.byContradiction
      intro hc
      have := two_zpow_le (show (52 : Int) ≤ exponent ((n : Rat) / 2) by omega)
      have e : (2 : Rat) ^ (52 : Int) = 2 ^ 52 := Rat.zpow_natCast 2 52
      grind
    generalize exponent ((n : Rat) / 2) = k at *
    have hu := two_zpow_pos (k - 52)
    have e : (n : Rat) / 2 / 2 ^ (k - 52) = ((n * 2 ^ (51 - k).toNat : Int) : Rat) := by
      have one : (1 : Rat) = 2 ^ ((51 - k).toNat : Int) * (2 * 2 ^ (k - 52)) := by
        have : (2 : Rat) * 2 ^ (k - 52) = 2 ^ (k - 51) := by
          have := two_zpow_add 1 (k - 52)
          rw [show 1 + (k - 52) = k - 51 by omega] at this
          rw [this]; simp
        rw [this, ← two_zpow_add]
        have : ((51 - k).toNat : Int) + (k - 51) = 0 := by omega
        rw [this]; rfl
      rw [Rat.zpow_natCast] at one
      have c : (n : Rat) / 2 / 2 ^ (k - 52) * 2 ^ (k - 52) = (n : Rat) / 2 := Rat.div_mul_cancel (by grind)
      simp only [Rat.intCast_mul, Rat.intCast_pow]
      have cancel {x y z : Rat} (hz : 0 < z) (h : x * z = y * z) : x = y := by
        have := congrArg (· * z⁻¹) h
        simp only [Rat.mul_assoc, Rat.mul_inv_cancel z (by grind), Rat.mul_one] at this
        exact this
      refine cancel hu ?_
      rw [c]
      have : ((2 : Int) : Rat) = 2 := rfl
      rw [this]
      grind
    rw [e, nearestEven_int, ← e]
    exact Rat.div_mul_cancel (by grind)

theorem halved_add {x y : Rat} (hx : Halved x) (hy : Halved y) : Halved (x + y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, by rw [Rat.intCast_add]; grind⟩

theorem foldl_halved {l : List Rat} {a n : Rat} (hn : n + l.length ≤ 16) (h0 : 0 ≤ n) (ha : Within (n * 32768) a) (hh : Halved a)
    (hl : ∀ x ∈ l, Within 32767 x ∧ Halved x) : l.foldl (· +ᶠ ·) a = a + l.sum := by
  induction l generalizing a n with
  | nil => simp; grind
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := hl x (by simp)
    simp only [List.length_cons, Rat.natCast_add] at hn
    have hlen : (0 : Rat) ≤ l.length := by exact_mod_cast Nat.zero_le _
    have p : (2 : Rat) ^ 52 = 4503599627370496 := by decide +kernel
    have e : a +ᶠ x = a + x := by
      unfold fadd
      refine rnd_halved (halved_add hh h2) ?_
      rw [p]; unfold Rat.abs; unfold Within at *; grind
    simp only [List.foldl_cons, List.sum_cons, e]
    rw [ih (n := n + 1) (by grind) (by grind) (by unfold Within at *; grind) (halved_add hh h2) fun y hy => hl y (by simp [hy])]
    grind

theorem fsum_halved {l : List Rat} (hn : l.length ≤ 16) (hl : ∀ x ∈ l, Within 32767 x ∧ Halved x) : fsum l = l.sum := by
  have hn : (l.length : Rat) ≤ (16 : Nat) := by exact_mod_cast hn
  have := foldl_halved (l := l) (a := 0) (n := 0) (by grind) (by grind) (by unfold Within; grind) ⟨0, by grind⟩ hl
  rwa [Rat.zero_add] at this

theorem sum_halved {l : List Rat} (hl : ∀ x ∈ l, Halved x) : Halved l.sum := by
  induction l with
  | nil => exact ⟨0, by simp; grind⟩
  | cons x l ih => rw [List.sum_cons]; exact halved_add (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))

theorem sum_within {l : List Rat} {b : Rat} (h : ∀ x ∈ l, Within b x) : Within (l.length * b) l.sum := by
  induction l with
  | nil => simp [Within]
  | cons x l ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons, Rat.natCast_add, List.sum_cons]
    unfold Within at *; grind

/-- The jewels are stored in tenths, which doubles only come close to. -/
theorem shown_near {k : Int} (h : -262144 ≤ k ∧ k ≤ 262144) : Near (1 / 137438953472) (shown k) (k / 10) := by
  have := cast_range h
  have := rnd_within (b := 32768) (q := k / 10) (by unfold Within; grind)
  unfold shown fdiv Near at *; grind

theorem shown_sum_near {ks : List Int} (h : ∀ k ∈ ks, -262144 ≤ k ∧ k ≤ 262144) :
    Near (ks.length / 137438953472) (ks.map shown).sum (ks.sum / 10) := by
  induction ks with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil]; unfold Near; grind
  | cons k ks ih =>
    have := shown_near (h k (by simp))
    have := ih fun k hk => h k (by simp [hk])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.intCast_add]
    unfold Near at *; grind

theorem shown_within {k : Int} {b : Rat} (h : -262144 ≤ k ∧ k ≤ 262144) (hb : Within b (k / 10)) : Within (b + 1) (shown k) := by
  have := shown_near h
  unfold Near Within at *; grind

/-- The double before the site rounds a slot down, against the exact sum. -/
theorem slot_near {a c : List Rat} {ks : List Int} (hp : ∀ p ∈ a ++ c, Within 2048 p) (hk : ∀ k ∈ ks, -4096 ≤ k ∧ k ≤ 4096)
    (count : (a ++ c).length ≤ 7) (sockets : ks.length ≤ 9) :
    Near (1 / 67108864) (fsum (a ++ ks.map shown ++ c) *ᶠ 10) (ks.sum + (a ++ c).sum * 10) ∧
      Within 262143 (ks.sum + (a ++ c).sum * 10) := by
  have hk' : ∀ k ∈ ks, -262144 ≤ k ∧ k ≤ 262144 := fun k h => by have := hk k h; omega
  have hkq : ∀ k ∈ ks, Within (2048/5) ((k : Rat) / 10) := fun k h => by
    have := cast_range (hk k h)
    unfold Within; grind
  have hall : ∀ x ∈ a ++ ks.map shown ++ c, Within 32767 x := fun x hx => by
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨k, hk1, rfl⟩) | hx
    · have := hp x (by simp [hx]); unfold Within at *; grind
    · have := shown_within (hk' k hk1) (hkq k hk1); unfold Within at *; grind
    · have := hp x (by simp [hx]); unfold Within at *; grind
  have near := fsum_near (l := a ++ ks.map shown ++ c) (by simp only [List.length_append, List.length_map] at *; omega) hall
  have jewels := shown_sum_near hk'
  have parts := sum_within hp
  have tenths : Within (ks.length * 4096) ks.sum := by
    clear near jewels hall hk' hkq sockets
    induction ks with
    | nil => simp [Within]
    | cons k ks ih =>
      have := ih fun k h => hk k (by simp [h])
      have := cast_range (hk k (by simp))
      simp only [List.length_cons, Rat.natCast_add, List.sum_cons, Rat.intCast_add]
      unfold Within at *; grind
  have n1 : ((a ++ ks.map shown ++ c).length : Rat) ≤ (16 : Nat) := by
    exact_mod_cast (by simp only [List.length_append, List.length_map] at *; omega : (a ++ ks.map shown ++ c).length ≤ 16)
  have n2 : (ks.length : Rat) ≤ (9 : Nat) := by exact_mod_cast sockets
  have n3 : ((a ++ c).length : Rat) ≤ (7 : Nat) := by exact_mod_cast count
  have n4 : (0 : Rat) ≤ ks.length := by exact_mod_cast Nat.zero_le _
  have n5 : (0 : Rat) ≤ (a ++ c).length := by exact_mod_cast Nat.zero_le _
  generalize fsum (a ++ ks.map shown ++ c) = x at *
  have order : (a ++ ks.map shown ++ c).sum = (a ++ c).sum + (ks.map shown).sum := by
    simp only [List.sum_append]; grind
  rw [order] at near
  have r := rnd_within (b := 524288) (q := x * 10) (by unfold Within Near at *; grind)
  unfold fmul Within Near at *
  grind

/-- 1/2^24 tenths. -/
abbrev unit : Int := 16777216

/-- `n` is 1 for every part that is there and `lo` what they add up to. The slot is then at most this... -/
def highTenths (lo n : Int) : Int := (lo + n) / unit
/-- ...and at least this. -/
def lowTenths (lo : Int) : Int := (lo - 1) / unit
/-- Jewels in steps of half a point are stored without an error. -/
theorem shown_five {k : Int} (h : (-4096 ≤ k ∧ k ≤ 4096) ∧ k % 5 = 0) : shown k = k / 10 ∧ Halved ((k : Rat) / 10) := by
  obtain ⟨m, rfl⟩ : ∃ m : Int, k = 5 * m := ⟨k / 5, by omega⟩
  have hh : Halved (((5 * m : Int) : Rat) / 10) := ⟨m, by rw [Rat.intCast_mul]; grind⟩
  refine ⟨rnd_halved hh ?_, hh⟩
  have := cast_range h.1
  have p : (2 : Rat) ^ 52 = 4503599627370496 := by decide +kernel
  rw [p]; unfold Rat.abs; grind

theorem shown_five_sum {ks : List Int} (h : ∀ k ∈ ks, (-4096 ≤ k ∧ k ≤ 4096) ∧ k % 5 = 0) : (ks.map shown).sum = (ks.sum : Rat) / 10 := by
  induction ks with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons k ks ih =>
    have := ih fun k hk => h k (by simp [hk])
    have := (shown_five (h k (by simp))).1
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add]; grind

/-- A slot is what its jewels and its other parts add up to, give or take the rounding. -/
theorem slot_bounds {a c : List Rat} {ks : List Int} (hp : ∀ p ∈ a ++ c, Within 2048 p) (hk : ∀ k ∈ ks, -4096 ≤ k ∧ k ≤ 4096)
    (count : (a ++ c).length ≤ 7) (sockets : ks.length ≤ 9) :
    let t := tenthsOf (fsum (a ++ ks.map shown ++ c))
    let lo := ((a ++ c).map lowOf).sum
    let n := ((a ++ c).map someOf).sum
    t ≤ ks.sum + highTenths lo n ∧ ks.sum + lowTenths lo ≤ t ∧ (n = 0 → (∀ k ∈ ks, k % 5 = 0) → t = ks.sum + lo / unit) ∧ -262144 ≤ t ∧ t ≤ 262144 := by
  intro t lo n
  obtain ⟨near, size⟩ := slot_near hp hk count sockets
  have parts := parts_near (a ++ c)
  have f1 := Rat.floor_le (fsum (a ++ ks.map shown ++ c) *ᶠ 10)
  have f2 := Rat.lt_floor_add_one (fsum (a ++ ks.map shown ++ c) *ᶠ 10)
  change (t : Rat) ≤ _ at f1
  rw [Rat.intCast_add] at f2
  change _ < (t : Rat) + (1 : Int) at f2
  change (lo : Rat) ≤ _ ∧ _ ≤ (lo : Rat) + n at parts
  have high : ((unit * (t - ks.sum) - lo - n : Int) : Rat) < (1 : Int) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, unit]; unfold Near at near; grind
  have low : ((lo - unit * (t - ks.sum + 1) : Int) : Rat) < (1 : Int) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, unit]; unfold Near at near; grind
  have t1 : ((-262145 : Int) : Rat) < t := by unfold Near Within at *; grind
  have t2 : (t : Rat) < (262145 : Int) := by unfold Near Within at *; grind
  have high := Rat.intCast_lt_intCast.mp high
  have low := Rat.intCast_lt_intCast.mp low
  have t1 := Rat.intCast_lt_intCast.mp t1
  have t2 := Rat.intCast_lt_intCast.mp t2
  unfold highTenths lowTenths
  simp only [unit] at *
  refine ⟨by omega, by omega, fun hn h5 => ?_, by omega, by omega⟩
  have none := some_zero hn
  have hlo : (lo : Rat) = (a ++ c).sum * 167772160 := low_halved none
  have hk5 : ∀ k ∈ ks, (-4096 ≤ k ∧ k ≤ 4096) ∧ k % 5 = 0 := fun k h => ⟨hk k h, h5 k h⟩
  have all : ∀ x ∈ a ++ ks.map shown ++ c, Within 32767 x ∧ Halved x := fun x hx => by
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨k, hk1, rfl⟩) | hx
    · exact ⟨by have := hp x (by simp [hx]); unfold Within at *; grind, none x (by simp [hx])⟩
    · obtain ⟨e1, e2⟩ := shown_five (hk5 k hk1)
      have := cast_range (hk k hk1)
      rw [e1]; exact ⟨by unfold Within; grind, e2⟩
    · exact ⟨by have := hp x (by simp [hx]); unfold Within at *; grind, none x (by simp [hx])⟩
  have len : (a ++ ks.map shown ++ c).length ≤ 16 := by simp only [List.length_append, List.length_map] at *; omega
  have sum := fsum_halved len all
  obtain ⟨m, hm⟩ := sum_halved fun x hx => (all x hx).2
  have order : (a ++ ks.map shown ++ c).sum = (a ++ c).sum + ks.sum / 10 := by
    rw [← shown_five_sum hk5]; simp only [List.sum_append]; grind
  have big := sum_within fun x hx => (all x hx).1
  have n1 : ((a ++ ks.map shown ++ c).length : Rat) ≤ (16 : Nat) := by exact_mod_cast len
  have n2 : (0 : Rat) ≤ (a ++ ks.map shown ++ c).length := by exact_mod_cast Nat.zero_le _
  have whole : (m : Rat) / 2 * 10 = ((5 * m : Int) : Rat) := by rw [Rat.intCast_mul]; grind
  have p : (2 : Rat) ^ 53 = 9007199254740992 := by decide +kernel
  have ht : t = 5 * m := by
    show tenthsOf (fsum (a ++ ks.map shown ++ c)) = 5 * m
    unfold tenthsOf fmul
    rw [sum, hm, whole, rnd_int, Rat.floor_intCast]
    rw [← whole, ← hm, p]; unfold Rat.abs; unfold Within at big; grind
  have key : ((lo : Int) : Rat) = ((t - ks.sum) * 16777216 : Int) := by
    rw [hlo, ht, Rat.intCast_mul, Rat.intCast_sub, ← whole, ← hm, order]; grind
  have key := Rat.intCast_inj.mp key
  omega

/-! ## Which stats are missing

Atlantean looks for a stat that is exactly 0. As long as nothing is negative, that only happens if every part is 0. -/

theorem fadd_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x +ᶠ y ∧ (x +ᶠ y = 0 → x = 0 ∧ y = 0) := by
  obtain ⟨-, h⟩ := rnd_near (x + y)
  have p : (2 : Rat) ^ 53 = 9007199254740992 := by decide +kernel
  have : (x + y).abs = x + y := Rat.abs_of_nonneg (by grind)
  rw [this, p] at h
  unfold fadd
  constructor
  · grind
  · intro e; rw [e] at h; constructor <;> grind

theorem foldl_nonneg {l : List Rat} {a : Rat} (ha : 0 ≤ a) (hl : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.foldl (· +ᶠ ·) a ∧ (l.foldl (· +ᶠ ·) a = 0 → a = 0 ∧ ∀ x ∈ l, x = 0) := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := fadd_nonneg ha (hl x (by simp))
    obtain ⟨h3, h4⟩ := ih h1 fun y hy => hl y (by simp [hy])
    refine ⟨h3, fun h => ?_⟩
    obtain ⟨h5, h6⟩ := h4 h
    exact ⟨(h2 h5).1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h2 h5).2
      · exact h6 y hy⟩

theorem fsum_nonneg {l : List Rat} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ fsum l ∧ (fsum l = 0 → ∀ x ∈ l, x = 0) :=
  have ⟨h1, h2⟩ := foldl_nonneg (a := 0) (by grind) h
  ⟨h1, fun e => (h2 e).2⟩

theorem fadd_zero : (0 : Rat) +ᶠ 0 = 0 := by unfold fadd; rw [Rat.add_zero]; exact rnd_zero
theorem shown_zero : shown 0 = 0 := by unfold shown fdiv; rw [show ((0 : Int) : Rat) / 10 = 0 by grind]; exact rnd_zero

theorem shown_nonneg {k : Int} (h : 0 ≤ k) : 0 ≤ shown k ∧ (shown k = 0 → k = 0) := by
  have hq : (0 : Rat) ≤ k := by exact_mod_cast h
  obtain ⟨-, near⟩ := rnd_near ((k : Rat) / 10)
  have p : (2 : Rat) ^ 53 = 9007199254740992 := by decide +kernel
  rw [Rat.abs_of_nonneg (by grind), p] at near
  unfold shown fdiv
  constructor
  · grind
  · intro e; rw [e] at near
    have : (k : Rat) = (0 : Int) := by grind
    exact Rat.intCast_inj.mp this

/-! ## The total -/

/-- Six slots at most: the noise stays below the eighth decimal, so the site's total is the sum of the slots. -/
theorem raw_eq {ts : List Int} (h : ∀ t ∈ ts, -262144 ≤ t ∧ t ≤ 262144) (count : ts.length ≤ 6) :
    (rnd (eightDecimals (fsum (ts.map shown) *ᶠ 10))).floor = ts.sum := by
  have near := fsum_near (l := ts.map shown) (by rw [List.length_map]; omega) fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := cast_range (h t ht)
    have := shown_within (h t ht) (b := 26215) (by unfold Within; grind)
    unfold Within at *; grind
  have sum := shown_sum_near h
  have n1 : (ts.length : Rat) ≤ (6 : Nat) := by exact_mod_cast count
  have n2 : (0 : Rat) ≤ ts.length := by exact_mod_cast Nat.zero_le _
  have size : Within (ts.length * 262144) ts.sum := by
    clear near sum n1 n2 count
    induction ts with
    | nil => simp [Within]
    | cons t ts ih =>
      have := ih fun t ht => h t (by simp [ht])
      have := cast_range (h t (by simp))
      simp only [List.length_cons, Rat.natCast_add, List.sum_cons, Rat.intCast_add]
      unfold Within at *; grind
  rw [List.length_map] at near
  generalize fsum (ts.map shown) = x at *
  have r := rnd_within (b := 2097152) (q := x * 10) (by unfold Within Near at *; grind)
  have eight : eightDecimals (x *ᶠ 10) = (ts.sum : Int) := by
    unfold eightDecimals
    have : ((x *ᶠ 10) * 100000000 + 1/2).floor = ts.sum * 100000000 := by
      apply Int.le_antisymm
      · refine Int.le_of_lt_add_one (Rat.floor_lt_iff.mpr ?_)
        simp only [Rat.intCast_add, Rat.intCast_mul]; unfold fmul Within Near at *; grind
      · refine Rat.le_floor_iff.mpr ?_
        simp only [Rat.intCast_mul]; unfold fmul Within Near at *; grind
    rw [this, Rat.intCast_mul]; grind
  rw [eight, rnd_int]
  · exact Rat.floor_intCast _
  · unfold Rat.abs; unfold Within at size; grind

end BuildProof
