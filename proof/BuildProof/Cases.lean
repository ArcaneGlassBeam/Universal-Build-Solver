import BuildProof.Site
/-!
# The case analysis

This file knows nothing about items. A slot holds one of several candidates, and each candidate stands for all the ways
to fill its sockets. The question is whether the slots together can bring what is needed in every column. `check` goes
through a tree of cases that somebody else has found, and `check_sound` proves that if it says yes, they can't.

Column 0 will be the goal and the others the rules, so "they can't" will mean "no build that meets the rules reaches
the target".
-/

namespace BuildProof

variable {K : Nat}

/-! ## Rows -/

/-- One number per column. -/
abbrev Row (K : Nat) := Vector Int K

def Row.zero : Row K := Vector.replicate K 0
def Row.add (x y : Row K) : Row K := Vector.zipWith (· + ·) x y
def Row.sub (x y : Row K) : Row K := Vector.zipWith (· - ·) x y

def Row.worthFrom (price x : Row K) : (k : Nat) → k ≤ K → Int → Int
  | 0, _, s => s
  | k + 1, h, s => worthFrom price x k (by omega) (s + price[k] * x[k])
/-- What a row is worth at some prices, one per column. -/
def Row.worth (price x : Row K) : Int := price.worthFrom x K (Nat.le_refl K) 0

def Row.atMostFrom (x y : Row K) : (k : Nat) → k ≤ K → Bool
  | 0, _ => true
  | k + 1, h => x[k] ≤ y[k] && x.atMostFrom y k (by omega)
/-- Is no number of `x` larger than that of `y`? -/
def Row.atMost (x y : Row K) : Bool := x.atMostFrom y K (Nat.le_refl K)

/-- The largest of the numbers in front. -/
def most : List (Int × α) → Int
  | [] => 0
  | x :: l => l.foldl (fun m y => max m y.1) x.1

theorem worthFrom_eq (p x : Row K) : ∀ (k : Nat) (h : k ≤ K) (s : Int),
    p.worthFrom x k h s = s + ((List.finRange k).map fun i => p[i.val]'(by omega) * x[i.val]'(by omega)).sum
  | 0, _, s => by simp [Row.worthFrom]
  | k + 1, h, s => by
    rw [Row.worthFrom, worthFrom_eq p x k, List.finRange_succ_last]
    simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def,
      Fin.val_castSucc, Fin.val_last]
    omega

theorem worth_eq (p x : Row K) : p.worth x = ((List.finRange K).map fun i => p[i] * x[i]).sum := by
  unfold Row.worth; rw [worthFrom_eq]; simp

theorem sum_add (l : List α) (f g : α → Int) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_sub (l : List α) (f g : α → Int) : (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_le {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_const (l : List α) (c : Int) : (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; rw [Int.natCast_add, Int.mul_add]; omega

/-- If every term is at most its bound, the gap of a single term is at most the gap of the sum. -/
theorem gap_le {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) {x : α} (hx : x ∈ l) :
    g x - f x ≤ (l.map g).sum - (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sum_le hl; omega
    · have := ih hl hx; omega

theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cast_sum (l : List α) (f : α → Nat) : (((l.map f).sum : Nat) : Int) = (l.map fun x => (f x : Int)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega

@[simp] theorem Row.zero_get (i : Fin K) : (Row.zero : Row K)[i] = 0 := by simp [Row.zero]
@[simp] theorem Row.add_get (x y : Row K) (i : Fin K) : (x.add y)[i] = x[i] + y[i] := by simp [Row.add]
@[simp] theorem Row.sub_get (x y : Row K) (i : Fin K) : (x.sub y)[i] = x[i] - y[i] := by simp [Row.sub]

theorem worth_add (p x y : Row K) : p.worth (x.add y) = p.worth x + p.worth y := by
  simp only [worth_eq, ← sum_add, Row.add_get, Int.mul_add]

theorem worth_sub (p x y : Row K) : p.worth (x.sub y) = p.worth x - p.worth y := by
  simp only [worth_eq, ← sum_sub, Row.sub_get, Int.mul_sub]

theorem worth_zero (p : Row K) : p.worth .zero = 0 := by
  simp only [worth_eq, Row.zero_get, Int.mul_zero]
  rw [sum_const]; simp

/-- Prices are not negative, so what brings more is worth more. -/
theorem worth_mono {p x y : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i]) (h : ∀ i : Fin K, x[i] ≤ y[i]) : p.worth x ≤ p.worth y := by
  rw [worth_eq, worth_eq]
  exact sum_le fun i _ => Int.mul_le_mul_of_nonneg_left (h i) (hp i)

/-- A sum of rows. -/
def Row.sum (l : List (Row K)) : Row K := l.foldr Row.add .zero

theorem sum_get (l : List (Row K)) (i : Fin K) : (Row.sum l)[i] = (l.map (·[i])).sum := by
  induction l with
  | nil => simp [Row.sum, Row.zero]
  | cons a l ih => simp only [Row.sum, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [← ih]; exact Row.add_get ..

theorem worth_sum (p : Row K) (l : List (Row K)) : p.worth (Row.sum l) = (l.map p.worth).sum := by
  induction l with
  | nil => simp [Row.sum, worth_zero]
  | cons a l ih => simp only [Row.sum, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [worth_add, ih]

theorem atMostFrom_iff {x y : Row K} : ∀ {k : Nat} {h : k ≤ K}, x.atMostFrom y k h = true ↔ ∀ i (hi : i < k), x[i] ≤ y[i]
  | 0, _ => by simp [Row.atMostFrom]
  | k + 1, h => by
    rw [Row.atMostFrom, Bool.and_eq_true, decide_eq_true_eq, atMostFrom_iff]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases e : i = k
      · subst e; exact h1
      · exact h2 i (by omega)
    · exact fun h => ⟨h k (by omega), fun i hi => h i (by omega)⟩

theorem atMost_iff {x y : Row K} : x.atMost y = true ↔ ∀ i : Fin K, x[i] ≤ y[i] := by
  unfold Row.atMost
  rw [atMostFrom_iff]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem le_most {l : List (Int × α)} {y : Int × α} (hy : y ∈ l) : y.1 ≤ most l := by
  have key (l : List (Int × α)) (x : Int) : x ≤ l.foldl (fun m y => max m y.1) x ∧ ∀ y ∈ l, y.1 ≤ l.foldl (fun m y => max m y.1) x := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max x a.1)
      simp only [List.foldl_cons, List.mem_cons]
      constructor
      · omega
      · rintro y (rfl | hy)
        · omega
        · exact h2 y hy
  cases l with
  | nil => simp at hy
  | cons a l => rcases List.mem_cons.mp hy with rfl | hy
                · exact (key l _).1
                · exact (key l _).2 y hy

/-! ## Leaving out what something else beats -/

/-- What is not beaten by anything that comes before it, the last one first. -/
def sweep (better : α → α → Bool) (l : List α) : List α := l.foldl (fun out p => if out.any (better · p) then out else p :: out) []
def thin (better : α → α → Bool) (l : List α) : List α := sweep better (sweep better l)

theorem sweep_spec {better : α → α → Bool} (refl : ∀ x, better x x = true) (l : List α) {p : α} (hp : p ∈ l) :
    ∃ q ∈ sweep better l, better q p = true := by
  have key (l : List α) (out : List α) :
      (∀ q ∈ out, q ∈ l.foldl (fun out p => if out.any (better · p) then out else p :: out) out) ∧
      ∀ p ∈ l, ∃ q ∈ l.foldl (fun out p => if out.any (better · p) then out else p :: out) out, better q p = true := by
    induction l generalizing out with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons]
      split
      · next h =>
        obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp h
        have ⟨i1, i2⟩ := ih out
        refine ⟨i1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨q, i1 q hq, hb⟩
        · exact i2 p hp
      · have ⟨i1, i2⟩ := ih (a :: out)
        refine ⟨fun q hq => i1 q (by simp [hq]), fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨p, i1 p (by simp), refl p⟩
        · exact i2 p hp
  exact (key l []).2 p hp

theorem thin_spec {better : α → α → Bool} (refl : ∀ x, better x x = true)
    (trans : ∀ x y z, better x y = true → better y z = true → better x z = true) (l : List α) {p : α} (hp : p ∈ l) :
    ∃ q ∈ thin better l, better q p = true := by
  obtain ⟨q, hq, h1⟩ := sweep_spec refl l hp
  obtain ⟨r, hr, h2⟩ := sweep_spec refl _ hq
  exact ⟨r, hr, trans _ _ _ h2 h1⟩

theorem sweep_sub {better : α → α → Bool} {l : List α} {p : α} (h : p ∈ sweep better l) : p ∈ l := by
  have key (l out : List α) : ∀ p ∈ l.foldl (fun out p => if out.any (better · p) then out else p :: out) out, p ∈ l ∨ p ∈ out := by
    induction l generalizing out with
    | nil => simp
    | cons a l ih =>
      intro p hp
      simp only [List.foldl_cons] at hp
      rcases ih _ p hp with h | h
      · exact .inl (by simp [h])
      · split at h
        · exact .inr h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (by simp)
          · exact .inr h
  simpa using key l [] p h

theorem thin_sub {better : α → α → Bool} {l : List α} {p : α} (h : p ∈ thin better l) : p ∈ l := sweep_sub (sweep_sub h)

/-- The rows that no other row beats. -/
def topRows (l : List (Row K)) : List (Row K) := thin (fun y x => x.atMost y) l

theorem top_spec {l : List (Row K)} {x : Row K} (h : x ∈ l) : ∃ y ∈ topRows l, ∀ i : Fin K, x[i] ≤ y[i] := by
  obtain ⟨y, h1, h2⟩ := thin_spec (better := fun y x : Row K => x.atMost y) (fun x => atMost_iff.mpr fun _ => Int.le_refl _)
    (fun x y z h1 h2 => atMost_iff.mpr fun i => Int.le_trans (atMost_iff.mp h2 i) (atMost_iff.mp h1 i)) l h
  exact ⟨y, h1, atMost_iff.mp h2⟩

theorem sum_eraseIdx {l : List α} {f : α → Int} {k : Nat} {x : α} (h : l[k]? = some x) :
    (l.map f).sum = f x + ((l.eraseIdx k).map f).sum := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp at h; subst h; simp
    | succ k => simp at h; have := ih h; simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]; omega

theorem mem_eraseIdx {l : List α} {k : Nat} {x y : α} (h : l[k]? = some x) (hy : y ∈ l) : y = x ∨ y ∈ l.eraseIdx k := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp at h; subst h; simpa using hy
    | succ k =>
      simp at h
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · rcases ih h hy with h | h <;> simp [h]

/-! ## Cases -/

/-- A set of prices, with what the needs are worth at them, and what the jewels of each kind of piece are worth at most. -/
structure Lane (K : Nat) where
  price : Row K
  need : Int
  jewels : Array Int

/-- What the checker knows about the problem. Pieces have numbers: `rows` is what they bring without their jewels, pieces
with the same key can't be worn together unless it is 0, and `kinds` says which of them ask the same of their jewels.
`gems`: jewels as good as any other. `unit`: what jewels bring comes in multiples of this. `jewels`: what those of each
kind are worth. `clash`: can this not be worn with these? `fill`: a piece with all its jewels, in every way that the
prices don't rule out. They come with what they leave of the case without the piece. -/
structure World (K : Nat) where
  need : Row K
  gems : List (Row K)
  unit : Row K
  rows : Array (Row K)
  keys : Array Nat
  kinds : Array Nat
  sockets : Array Nat
  jewels : Row K → Array Int
  clash : List Nat → Option (Nat → Bool)
  fill : Bool → Nat → List (Int × Lane K) → List (Row K)

def World.row (W : World K) (i : Nat) : Row K := W.rows.getD i .zero
def World.key (W : World K) (i : Nat) : Nat := W.keys.getD i 0
def World.lane (W : World K) (p : Row K) : Lane K := ⟨p, p.worth W.need, W.jewels p⟩
/-- What the jewels of a piece are worth at most, and the piece with them. -/
def Lane.filling (W : World K) (x : Lane K) (i : Nat) : Int := x.jewels.getD (W.kinds.getD i 0) 0
def Lane.worth (W : World K) (x : Lane K) (i : Nat) : Int := x.price.worth (W.row i) + x.filling W i

/-- An open slot, or several that hold the same kind of things: `count` of the pieces `ids`. `loss`: for each of the latest
prices, how far each piece falls short of the best that it can be compared to. `low`: no piece falls short by less. -/
structure Slot where
  count : Nat
  ids : Array Nat
  loss : List (Array Int)
  low : List Int

/-- A case: what is worn, the latest piece first, and what is still open. `base` is what the worn pieces bring without
their jewels. `room`: for each of the latest prices, what the open slots together can fall short by. -/
structure Case (K : Nat) where
  base : Row K
  worn : List Nat
  slots : List Slot
  room : List Int

/-- How many prices a case remembers. -/
def memory : Nat := 4

/-! ## Taking out what falls short -/

/-- Leaves what is in these places. -/
def Slot.select (s : Slot) (keep : Array Nat) : Slot :=
  if keep.size = s.ids.size then s else
  { s with ids := keep.map (s.ids.getD · 0), loss := s.loss.map fun l => keep.map (l.getD · 0) }

/-- The places where nothing is above its bound. -/
def within : List (Array Int) → List Int → Array Nat → Array Nat
  | l :: ls, m :: ms, keep => within ls ms (keep.filter fun q => l.getD q 0 ≤ m)
  | _, _, keep => keep

/-- What is left of the room when all slots fall short by as little as they can. -/
def Case.left (c : Case K) : List Int := c.slots.foldl (fun r s => r.zipWith (fun a b => a - s.count * b) s.low) c.room

/-- The places of the pieces that don't clash and don't fall short by more than what is `left`. -/
def Slot.near (s : Slot) (left : List Int) (clash : Option (Nat → Bool)) : Array Nat :=
  let keep := within s.loss (left.zipWith (· + ·) s.low) (.range s.ids.size)
  match clash with
  | none => keep
  | some f => keep.filter fun q => !f (s.ids.getD q 0)

/-- Leaves the pieces that don't clash and don't fall short by more than the room, less what the others fall short by at least. -/
def Case.tighten (clash : Option (Nat → Bool)) (c : Case K) : Case K :=
  let left := c.left
  { c with slots := c.slots.map fun s => s.select (s.near left clash) }

def least (l : Array Int) : Int := l.foldl min (l.getD 0 0)
def Slot.relow (s : Slot) : Slot := { s with low := s.loss.map least }

/-- `none`: some slot has nothing left, so the case is closed. -/
def Case.settle (c : Case K) : Option (Case K) :=
  if c.slots.any (·.ids.isEmpty) then none
  else if c.slots.length ≤ 1 then some c
  else
    let c := { c with slots := c.slots.map Slot.relow }.tighten none
    if c.slots.any (·.ids.isEmpty) then none else some c

/-! ## Prices -/

/-- The most that pieces with these keys, and with all other keys, are compared to. -/
structure Caps where
  f1 : Nat
  f2 : Nat
  m1 : Int
  m2 : Int
  m3 : Int

def Caps.get (c : Caps) (key : Nat) : Int := if key ≠ 0 ∧ key = c.f1 then c.m1 else if key ≠ 0 ∧ key = c.f2 then c.m2 else c.m3
/-- At most what so many pieces with different keys are compared to together. -/
def Caps.total (c : Caps) : Nat → Int
  | 0 => 0
  | 1 => c.m1
  | 2 => c.m1 + c.m2
  | n + 3 => c.m1 + c.m2 + c.m3 + n * c.m1
/-- That is true if this is. -/
def Caps.fine (c : Caps) : Bool := c.m2 ≤ c.m1 && c.m3 ≤ c.m2 && (c.f1 ≠ c.f2 || c.f1 = 0)

/-- Less than any piece is worth. -/
def bottom : Int := -2147483648
/-- The best three pieces with different keys, and the first two of these. -/
def Caps.best (key : Nat → Nat) (v : Array Int) : Nat → Nat → Nat → Int → Int → Int → Caps
  | 0, f1, f2, m1, m2, m3 => ⟨f1, f2, m1, m2, m3⟩
  | q + 1, f1, f2, m1, m2, m3 =>
    let x := v.getD q 0
    if x ≤ m3 then best key v q f1 f2 m1 m2 m3 else
    let k := key q
    if k ≠ 0 ∧ k = f1 then best key v q f1 f2 (max m1 x) m2 m3
    else if k ≠ 0 ∧ k = f2 then if x ≤ m1 then best key v q f1 f2 m1 (max m2 x) m3 else best key v q f2 f1 x m1 m3
    else if m1 < x then best key v q k f1 x m1 m2
    else if m2 < x then best key v q f1 k m1 x m2
    else best key v q f1 f2 m1 m2 x

/-- For `count` pieces. The key 0 can be there more than once. -/
def Caps.of (count : Nat) (c : Caps) : Caps :=
  let c := if c.f1 = 0 ∨ count = 1 then { c with m2 := c.m1, m3 := c.m1 } else if c.f2 = 0 ∨ count = 2 then { c with m3 := c.m2 } else c
  if c.fine then c else ⟨0, 0, c.m1, c.m1, c.m1⟩

/-- The slot with one more set of prices, and the most that it can bring. `none`: there are too few different pieces. -/
def Slot.price (W : World K) (x : Lane K) (s : Slot) : Option (Int × Slot) :=
  let v := s.ids.map (x.worth W)
  let best := Caps.best (fun q => W.key (s.ids.getD q 0)) v s.ids.size 0 0 bottom bottom bottom
  if s.ids.all fun i => let k := W.key i; k ≠ 0 && (1 < s.count && k = best.f1 || 2 < s.count && k = best.f2) then none else
  let caps := best.of s.count
  let loss := s.ids.zipWith (fun i y => caps.get (W.key i) - y) v
  some (caps.total s.count, { s with loss := (loss :: s.loss).take memory, low := (least loss :: s.low).take memory })

/-- What the prices leave of a case without open slots. Below zero there is nothing left. -/
def Lane.over (W : World K) (x : Lane K) (base : Row K) (worn : List Nat) : Int := worn.foldl (fun s i => s + x.filling W i) (x.price.worth base - x.need)

/-- A new set of prices. Every build is worth at most the sum of the best pieces, with the best jewels in every socket.
What that is above the need is the room. -/
def Case.price (W : World K) (x : Lane K) (c : Case K) : Option (Case K) := do
  let slots ← c.slots.mapM (Slot.price W x)
  return { c with slots := slots.map (·.2), room := ((x.over W c.base c.worn + (slots.map (·.1)).sum) :: c.room).take memory }

/-! ## One more piece -/

/-- Where `i` is, from place `q` on. -/
def findPlace (l : Array Nat) (i q : Nat) : Option Nat := if h : q < l.size then if l[q] = i then some q else findPlace l i (q + 1) else none
  termination_by l.size - q

/-- The case in which slot `k`, which is `s`, holds the piece `i`, which is in place `q`. -/
def Case.put (W : World K) (c : Case K) (k : Nat) (s : Slot) (i q : Nat) : Case K where
  base := c.base.add (W.row i)
  worn := i :: c.worn
  slots := if s.count ≤ 1 then c.slots.eraseIdx k else
    let key := W.key i
    c.slots.set k { s.select ((Array.range s.ids.size).filter fun r => key = 0 || W.key (s.ids.getD r 0) ≠ key) with count := s.count - 1 }
  room := c.room.zipWith (fun r l => r - l.getD q 0) s.loss

/-- The same without what can't be worn any more. -/
def Case.wear (W : World K) (c : Case K) (k : Nat) (s : Slot) (i q : Nat) : Case K := (c.put W k s i q).tighten (W.clash (i :: c.worn))

/-- The case in which it does not hold that. -/
def Case.skip (c : Case K) (k : Nat) (s : Slot) (i : Nat) : Case K :=
  { c with slots := c.slots.set k (s.select ((Array.range s.ids.size).filter fun r => s.ids.getD r 0 ≠ i)) }

/-! ## When everything is worn -/

/-- As jewels come in steps, a little less of a rule can be as good as this. -/
def World.round (W : World K) (base : Row K) : Row K :=
  Vector.ofFn fun j => let u := W.unit[j]; let lack := W.need[j] - base[j]
    if u ≤ 0 ∨ lack ≤ 0 then base[j] else W.need[j] + (-lack) / u * u

/-- Do these prices close the case in which nothing is open? -/
def closes (W : World K) (lanes : List (Lane K)) (base : Row K) (worn : List Nat) : Bool :=
  let base := W.round base
  lanes.any fun x => x.over W base worn < 0

/-- Pieces that go in the same slot, halved again and again so that similar ones stay together. `v`: the most that one of
them is worth, at each of several prices. `key`: the key of all of them, or 0. -/
inductive Pile where
  | one (i key : Nat) (v : Array Int)
  | two (size key : Nat) (v : Array Int) (a b : Pile)

def Pile.size : Pile → Nat | .one .. => 1 | .two n .. => n
def Pile.key : Pile → Nat | .one _ k _ => k | .two _ k .. => k
def Pile.v : Pile → Array Int | .one _ _ v => v | .two _ _ v .. => v
def Pile.join (a b : Pile) : Pile := .two (a.size + b.size) (if a.key = b.key then a.key else 0) (a.v.zipWith max b.v) a b
def joinAll : Option Pile → Option Pile → Option Pile
  | some a, some b => some (a.join b)
  | none, b => b
  | a, none => a

/-- What is at least `t` in column `k`, and the rest. -/
def splitAt (k : Nat) (t : Int) (l : Array (Nat × Array Int)) (at_ : Nat) (yes no : Array (Nat × Array Int)) : Array (Nat × Array Int) × Array (Nat × Array Int) :=
  if h : at_ < l.size then
    let x := l[at_]
    if t ≤ x.2.getD k 0 then splitAt k t l (at_ + 1) (yes.push x) no else splitAt k t l (at_ + 1) yes (no.push x)
  else (yes, no)
  termination_by l.size - at_

/-- The column in which these three are the furthest apart. -/
def widest (x y z : Array Int) : Nat → Nat → Int → Nat
  | 0, best, _ => best
  | k + 1, best, most =>
    let a := x.getD k 0; let b := y.getD k 0; let c := z.getD k 0
    let d := max a (max b c) - min a (min b c)
    if most < d then widest x y z k k d else widest x y z k best most

def Pile.make (key : Nat → Nat) : Nat → Array (Nat × Array Int) → Option Pile
  | 0, l => l.foldl (fun p x => joinAll p (some (.one x.1 (key x.1) x.2))) none
  | n + 1, l =>
    if h : l.size ≤ 1 then l[0]?.map fun x => .one x.1 (key x.1) x.2 else
    let x := l[0]
    let k := widest x.2 l[l.size / 2].2 l[l.size - 1].2 x.2.size 0 0
    let t : Int := (l.foldl (fun s x => s + (x.2.getD k 0 + 1073741824).toNat) (l.size - 1) / l.size : Nat) - 1073741824
    let y := splitAt k t l 0 #[] #[]
    if y.1.isEmpty || y.2.isEmpty then joinAll (make key n (l.extract 0 (l.size / 2))) (make key n (l.extract (l.size / 2) l.size))
    else joinAll (make key n y.1) (make key n y.2)

/-- Is this below zero in some column? -/
@[specialize] def anyBelow (f : Nat → Int) : Nat → Bool
  | 0 => false
  | k + 1 => f k < 0 || anyBelow f k

/-- What so many pieces from each of these piles are worth at most. -/
def worthAll (k : Nat) : List (Nat × Pile) → Int
  | [] => 0
  | x :: l => x.1 * x.2.v.getD k 0 + worthAll k l

/-- Do the prices close all ways to take so many pieces from these piles? `over`: what the prices leave without them. -/
def tooLow (over : Array Int) (l : List (Nat × Pile)) : Bool := match l with
  | [(1, a), (1, b)] => anyBelow (fun k => over.getD k 0 + a.v.getD k 0 + b.v.getD k 0) over.size
  | [(1, a), (1, b), (1, c)] => anyBelow (fun k => over.getD k 0 + a.v.getD k 0 + b.v.getD k 0 + c.v.getD k 0) over.size
  | l => anyBelow (fun k => over.getD k 0 + worthAll k l) over.size

/-- Would two pieces have the same key? -/
def twice : List (Nat × Pile) → Bool
  | [] => false
  | x :: l => (x.2.key ≠ 0 && (1 < x.1 || l.any (·.2.key = x.2.key))) || twice l

/-- `c` pieces from `p` too. The largest pile comes first. -/
def addPile (c : Nat) (p : Pile) (l : List (Nat × Pile)) : List (Nat × Pile) := match c, l with
  | 0, l => l
  | c + 1, [] => [(c + 1, p)]
  | c + 1, x :: l => if x.2.size ≤ p.size then (c + 1, p) :: x :: l else x :: addPile (c + 1) p l

def Pile.nodes : Pile → Nat | .one .. => 1 | .two _ _ _ a b => a.nodes + b.nodes + 1
def heft : List (Nat × Pile) → Nat | [] => 0 | x :: l => x.2.nodes + heft l

/-- Can't all of these be worn together with those? -/
def clashes (W : World K) : List Nat → List Nat → Bool
  | [], _ => false
  | i :: l, worn => (match W.clash worn with | none => false | some f => f i) || clashes W l (i :: worn)

theorem heft_add (c : Nat) (p : Pile) (l : List (Nat × Pile)) : heft (addPile c p l) ≤ p.nodes + heft l := by
  induction l with
  | nil => cases c <;> simp [addPile, heft]
  | cons x l ih =>
    match c with
    | 0 => simp [addPile]
    | c + 1 =>
      rw [addPile]
      split
      · simp only [heft]; omega
      · simp only [heft]; omega

theorem heft_split (c j : Nat) (a b : Pile) (l : List (Nat × Pile)) (n k : Nat) (v : Array Int) :
    heft (addPile j a (addPile (c - j) b l)) < heft ((c, .two n k v a b) :: l) := by
  have h1 := heft_add j a (addPile (c - j) b l)
  have h2 := heft_add (c - j) b l
  simp only [heft, Pile.nodes]; omega

/-- All ways to take so many pieces from each of these piles that the prices don't close. -/
def takeAll (over : Array Int) (ok : List Nat → Bool) (l : List (Nat × Pile)) (out : List (List Nat)) : List (List Nat) :=
  if tooLow over l || twice l then out else
  match l with
  | [] => if ok [] then [] :: out else out
  | (c, .one i k v) :: l =>
    let ids := ((c, Pile.one i k v) :: l).flatMap fun x => match x.2 with | .one i .. => List.replicate x.1 i | .two .. => []
    if ok ids then ids.mergeSort :: out else out
  | (c, .two _ _ _ a b) :: l =>
    if c = 1 then takeAll over ok (addPile 1 a l) (takeAll over ok (addPile 1 b l) out) else
    (List.range (c + 1)).foldl (fun out j => takeAll over ok (addPile j a (addPile (c - j) b l)) out) out
  termination_by heft l
  decreasing_by
    · have := heft_add 1 b l; simp only [heft, Pile.nodes]; omega
    · have := heft_add 1 a l; simp only [heft, Pile.nodes]; omega
    · exact heft_split ..

/-- What is left of the last slot at these prices. -/
def Case.sets (W : World K) (c : Case K) (s : Slot) (lanes : List (Lane K)) : List (List Nat) :=
  let l := lanes.toArray
  match Pile.make W.key s.ids.size (s.ids.map fun i => (i, l.map fun x => x.worth W i)) with
  | none => []
  | some p => takeAll (l.map fun x => x.over W c.base c.worn)
      (fun ids => !clashes W ids c.worn && !closes W lanes (ids.foldl (fun b i => b.add (W.row i)) c.base) (ids ++ c.worn)) [(s.count, p)] []

/-! ## The tree of cases -/

/-- A choice of jewels that can't be enough. -/
structure Known (K : Nat) where
  base : Row K
  free : Nat

/-- The tree of cases. Prices and choices of jewels come by number. -/
inductive Tree where
  /-- Use these prices, and go on with what they leave. -/
  | price (i : Nat) (next : Tree)
  /-- One tree for when slot `k` holds the piece `i`, and one for when it doesn't. -/
  | wear (k i : Nat) (child next : Tree)
  /-- The steps from here to the next one of these can be checked at the same time as those after it. -/
  | fork (next : Tree)
  /-- What the jewels have to bring is more than these can. -/
  | use (i : Nat)
  /-- Try all ways to fill the last open slot, with these prices. -/
  | last (lanes : List Nat) (next : Tree)
  /-- After `last`: the tree for one of the ways that the prices leave. -/
  | set (ids : List Nat) (child next : Tree)
  /-- Try all ways to fill the sockets of the `k`-th worn piece, with these prices. -/
  | fill (k : Nat) (exact : Bool) (lanes : List Nat) (next : Tree)
  /-- After `fill`: the tree for the first way that the prices leave. -/
  | row (child next : Tree)
  /-- Nothing is left. -/
  | rest

/-- What a tree has to show. -/
inductive Job (K : Nat) where
  /-- This case is closed. -/
  | case (c : Case K)
  /-- This case, without open slots, is closed with each of these sets in addition. -/
  | sets (c : Case K) (l : List (List Nat))
  /-- The same for what a piece can bring. -/
  | rows (c : Case K) (l : List (Row K))

/-- `c` with these pieces, where nothing is open any more. -/
def Case.leaf (W : World K) (c : Case K) (ids : List Nat) : Case K := ⟨ids.foldl (fun b i => b.add (W.row i)) c.base, ids ++ c.worn, [], []⟩

def pickLanes (all : Array (Thunk (Lane K))) (l : List Nat) : List (Lane K) := l.filterMap fun i => all[i]?.map (·.get)

/-- Which steps to check: all of them, only those before the next `fork`, or only those from there on. -/
inductive Share | all | before | after

@[noinline] def andTask (a : Task Bool) (b : Unit → Bool) : Bool := b () && a.get
/-- Both of these. They are worked out at the same time. -/
@[noinline] def both (a b : Unit → Bool) : Bool := andTask (Task.spawn a) b

/-- Goes through a tree. `true`: every case is closed. Those of the steps `before` and `after` both have to say so. -/
def check (W : World K) (lanes : Array (Thunk (Lane K))) (known : Array (Known K)) : Tree → Share → Job K → Bool
  | .fork _, .before, _ => true
  | .fork next, _, j => both (fun _ => check W lanes known next .before j) (fun _ => check W lanes known next .after j)
  | .price i next, m, .case c => match lanes[i]? with
    | none => false
    | some x => match (c.price W x.get).bind fun c => (c.tighten none).settle with
      | none => true
      | some c => check W lanes known next m (.case c)
  | .wear k i child next, m, .case c => match c.slots[k]? with
    | none => false
    | some s =>
      let one (_ : Unit) : Bool := match findPlace s.ids i 0 with
        | none => true
        | some q => match (c.wear W k s i q).settle with
          | none => true
          | some d => check W lanes known child .all (.case d)
      (match m with | .after => true | _ => one ()) && match (c.skip k s i).settle with
        | none => true
        | some d => check W lanes known next m (.case d)
  | _, .after, _ => true
  | .use i, _, .case c => match known[i]? with
    | none => false
    | some x => c.slots.isEmpty && (W.round c.base).atMost x.base && (c.worn.map (W.sockets.getD · 0)).sum ≤ x.free
  | .last l next, _, .case c => match c.slots with
    | [s] => check W lanes known next .all (.sets c (c.sets W s (pickLanes lanes l)))
    | _ => false
  | .set ids child next, _, .sets c l => check W lanes known child .all (.case (c.leaf W ids)) && check W lanes known next .all (.sets c (l.filter (· ≠ ids)))
  | .fill k exact l next, _, .case c => c.slots.isEmpty && match c.worn[k]? with
    | none => false
    | some i =>
      let c := { c with base := c.base.sub (W.row i), worn := c.worn.eraseIdx k }
      let l := pickLanes lanes l
      check W lanes known next .all (.rows c ((W.fill exact i (l.map fun x => (x.over W c.base c.worn, x))).filter fun r => !closes W l (c.base.add r) c.worn))
  | .row child next, _, .rows c l => match l with
    | [] => true
    | r :: l => check W lanes known child .all (.case { c with base := c.base.add r }) && check W lanes known next .all (.rows c l)
  | .rest, _, .sets _ l => l.isEmpty
  | .rest, _, .rows _ l => l.isEmpty
  | _, _, _ => false

/-! ## Jewels only -/

/-- One more rule for jewels: how many times `a / b` they bring of the rule `j`, each of them rounded up, is at least what is
missing of that, rounded up. `price`: what this is worth. -/
structure Count (K : Nat) where
  rule : Fin K
  a : Int
  b : Int
  price : Int

def Count.of (c : Count K) (x : Int) : Int := -((-x * c.b) / c.a)
def Count.fine (c : Count K) : Bool := 0 < c.a && 0 ≤ c.b && 0 ≤ c.price

inductive Gems (K : Nat) where
  /-- Use these prices, and go on with the jewels they leave. -/
  | price (p : Row K) (counts : List (Count K)) (next : Gems K)
  /-- Choices with this jewel, and choices without it. -/
  | gem (i : Nat) (yes no : Gems K)
  /-- Nothing is left to do. -/
  | stop

/-- What jewels are worth, or what is missing. -/
def worthOf (p : Row K) (counts : List (Count K)) (x : Row K) : Int := p.worth x + (counts.map fun c => c.price * c.of x[c.rule]).sum

def checkGems (W : World K) : Gems K → Row K → Nat → List (Row K) → Bool
  | .price p counts next, base, free, gems =>
    let base := W.round base
    let l := gems.map fun g => (worthOf p counts g, g)
    let socket := max 0 (most l)
    let room := socket * free - worthOf p counts (W.need.sub base)
    (List.finRange K).all (fun i => 0 ≤ p[i]) && counts.all (·.fine) &&
      if room < 0 then true else checkGems W next base free ((l.filter fun x => socket - x.1 ≤ room).map (·.2))
  | .gem i yes no, base, free, gems => match gems[i]? with
    | none => false
    | some g => (free = 0 || checkGems W yes (base.add g) (free - 1) gems) && checkGems W no base free (gems.eraseIdx i)
  | .stop, _, _, _ => false

end BuildProof
