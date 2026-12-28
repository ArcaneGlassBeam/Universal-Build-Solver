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

/-! ## Cases -/

/-- The groups of pieces that compete for the same slots. -/
inductive Group | chest | legs | shield | amulet | helmet | other deriving DecidableEq, Repr

/-- What class gear asks of the player: this magic or fighting style, or none at all. -/
structure Ability where
  magic : Option Nat
  style : Option Nat
  noMagic : Bool
  noStyle : Bool
  deriving DecidableEq

/-- How a piece is put together, before it gets any jewels. -/
structure Make (K : Nat) where
  item : Nat
  level : Nat
  enchant : Option Nat
  modifier : Option Nat
  faction : Option Nat
  family : Nat
  ability : Option Ability
  sockets : Nat
  row : Row K
  /-- Each of these stats has to come from a jewel, or Atlantean would give something else. -/
  needs : List Stat
  /-- And this one must not. -/
  avoid : Option Stat

/-- Something that can go in a slot. `sockets` are the ones still open, and `row` is what it brings without them.
`family`: things of the same family can't be worn together. `make`: nothing for an empty slot, and for a piece with all
its jewels. -/
structure Cand (K : Nat) where
  family : Option Nat
  ability : Option Ability
  sockets : Nat
  row : Row K
  make : Option (Make K)

/-- Something with so many open sockets that nothing else is known about. -/
def bare (sockets : Nat) (r : Row K) : Cand K := ⟨none, none, sockets, r, none⟩
/-- A piece with all its jewels. -/
def full (r : Row K) : Cand K := bare 0 r

/-- What a candidate is worth, if each of its sockets holds a jewel worth `socket`. -/
def Cand.worth (price : Row K) (socket : Int) (p : Cand K) : Int := price.worth p.row + socket * p.sockets

/-- A candidate, and for each of the latest prices how far it falls short of the best of its slot. -/
structure Entry (K : Nat) where
  cand : Cand K
  loss : List Int

/-- `rank` 0: goes with everything. Slots with other ranks hold things whose families go up with the rank, with the
empty ones at the end. That way no family comes twice, and only one order of the same things is looked at.
`low`: no candidate falls short by less than this. -/
structure Slot (K : Nat) where
  rank : Nat
  group : Group
  low : List Int
  entries : List (Entry K)

/-- A case: what is worn, and what is still open. `base` is what the worn pieces bring without their jewels, and `free`
counts their sockets. `room`: for each of the latest prices, what the open slots together can fall short by. -/
structure Case (K : Nat) where
  base : Row K
  free : Nat
  worn : List (Cand K)
  slots : List (Slot K)
  room : List Int

/-- What the checker knows about the problem. `gems`: jewels as good as any other. `entries`: what can go in the slots of
a group. `clash`: can this not be worn with these? `fill`: a candidate with all its jewels, in every way that the last
argument does not rule out. That one says when a row, with so many open sockets, is hopeless. -/
structure World (K : Nat) where
  need : Row K
  gems : List (Row K)
  entries : Group → List (Entry K)
  clash : List (Cand K) → Cand K → Bool
  fill : Bool → Cand K → (Row K → Nat → Bool) → List (Row K)

/-- Do the families go up? -/
def before (p q : Cand K) : Bool := match p.family, q.family with
  | _, none => true
  | some a, some b => a < b
  | none, some _ => false

/-- Can `p` in a slot of rank `r` go with `q` in one of rank `t`? -/
def fits (r : Nat) (p : Cand K) (t : Nat) (q : Cand K) : Bool :=
  if r = 0 ∨ t = 0 then true else if r < t then before p q else if t < r then before q p else true

/-! ## Taking out what falls short -/

/-- Is every number at most the one it stands next to? -/
def within : List Int → List Int → Bool
  | l :: ls, r :: rs => l ≤ r && within ls rs
  | _, _ => true

def minus (x y : List Int) : List Int := x.zipWith (· - ·) y

/-- Leaves the candidates that `keep` wants and that don't fall short by more than the room, less what the other slots
fall short by at least. -/
def trim (keep : Slot K → Entry K → Bool) : List Int → List (Slot K) → List (Slot K)
  | _, [] => []
  | room, s :: l =>
    let here := l.foldl (fun r t => minus r t.low) room
    { s with entries := s.entries.filter fun e => within e.loss here && keep s e } :: trim keep (minus room s.low) l

/-- How many prices a case remembers. -/
def memory : Nat := 16

def Slot.relow (s : Slot K) : Slot K := match s.entries with
  | [] => s
  | e :: l => { s with low := l.foldl (fun m x => m.zipWith min x.loss) (e.loss.take memory) }

def Case.tighten (c : Case K) : Case K := { c with slots := trim (fun _ _ => true) c.room c.slots }

/-- `none`: some slot has nothing left, so the case is closed. -/
def Case.settle (c : Case K) : Option (Case K) :=
  if c.slots.any (·.entries.isEmpty) then none
  else if c.slots.length ≤ 1 then some c
  else
    let c := { c with slots := c.slots.map Slot.relow }.tighten
    if c.slots.any (·.entries.isEmpty) then none else some c

/-- What the best jewel is worth. -/
def World.socket (W : World K) (p : Row K) : Int := max 0 (most (W.gems.map fun g => (p.worth g, ())))

/-- A new set of prices. Every build is worth at most the sum of the best candidates, with the best jewel in every socket.
What that is above the need is the room. -/
def Case.price (W : World K) (p : Row K) (c : Case K) : Case K :=
  let socket := W.socket p
  let slots := c.slots.map fun s =>
    let l := s.entries.map fun e => (e.cand.worth p socket, e)
    let top := most l
    (top, { s with low := 0 :: s.low, entries := l.map fun x => ⟨x.2.cand, (top - x.1) :: x.2.loss⟩ })
  { c with
    slots := slots.map (·.2)
    room := ((p.worth c.base + socket * c.free + (slots.map (·.1)).sum - p.worth W.need) :: c.room).take memory }

/-- The case in which slot `k`, which is `s`, holds `e`. -/
def Case.put (W : World K) (c : Case K) (k : Nat) (s : Slot K) (e : Entry K) : Case K :=
  let worn := e.cand :: c.worn
  let room := minus c.room e.loss
  { base := c.base.add e.cand.row
    free := c.free + e.cand.sockets
    worn, room
    slots := trim (fun t x => fits s.rank e.cand t.rank x.cand && !W.clash worn x.cand) room (c.slots.eraseIdx k) }

/-- The case in which slot `k`, which is `s`, holds one of `l`. -/
def Case.keep (c : Case K) (k : Nat) (s : Slot K) (l : List (Entry K)) : Case K :=
  { c with slots := c.slots.set k { s with entries := l } }

/-- The first candidate in slot `k` with which something is left, that case, and the candidates after it. -/
def Case.next (W : World K) (c : Case K) (k : Nat) (s : Slot K) : List (Entry K) → Option (Case K × List (Entry K))
  | [] => none
  | e :: l => match (c.put W k s e).settle with
    | none => c.next W k s l
    | some d => some (d, l)

/-! ## When everything is decided -/

/-- A set of prices, with what a jewel and the needs are worth. -/
structure Lane (K : Nat) where
  price : Row K
  socket : Int
  need : Int

def World.lane (W : World K) (p : Row K) : Lane K := ⟨p, W.socket p, p.worth W.need⟩

/-- What a lane leaves of a case without open slots. Below zero there is nothing left. -/
def Lane.over (l : Lane K) (base : Row K) (free : Nat) : Int := l.price.worth base + l.socket * free - l.need

/-- A case that has been closed before: the open slots, with everything that can go in them. -/
structure Known (K : Nat) where
  slots : List (Nat × Group)
  base : Row K
  free : Nat

def Known.start (W : World K) (k : Known K) : Case K where
  base := k.base
  free := k.free
  worn := []
  slots := k.slots.map fun x => ⟨x.1, x.2, [], W.entries x.2⟩
  room := []

/-- Is `c` no better than the known case? -/
def Known.covers (k : Known K) (c : Case K) : Bool :=
  c.slots.map (fun s => (s.rank, s.group)) = k.slots && c.free ≤ k.free && c.base.atMost k.base

/-- The tree of cases. -/
inductive Tree (K : Nat) where
  /-- Use these prices, and go on with what they leave. -/
  | price (p : Row K) (next : Tree K)
  /-- The first candidate in slot `k` that is not closed by itself: one tree if it is worn, and one if it is not. -/
  | wear (k : Nat) (child next : Tree K)
  /-- All candidates in slot `k` are closed by themselves. -/
  | done (k : Nat)
  /-- This is a known case. -/
  | use (i : Nat)
  /-- Try all candidates in the last open slot, first with these lanes. -/
  | last (lanes : List Nat) (next : Tree K)
  /-- Try all ways to fill the sockets of the `k`-th worn piece, first with these lanes. -/
  | fill (k : Nat) (exact : Bool) (lanes : List Nat) (next : Tree K)
  /-- After `last` and `fill`: the tree for the first one that the lanes leave, and what comes after it. -/
  | one (child next : Tree K)
  /-- The lanes close the rest. -/
  | rest

/-- What a tree has to show. -/
inductive Job (K : Nat) where
  /-- This case is closed. -/
  | case (c : Case K)
  /-- This case, without open slots, is closed with each of these in addition. The lanes come with what they leave of it. -/
  | each (c : Case K) (l : List (Cand K)) (lanes : List (Int × Lane K))

/-- `c` with one more piece, where nothing is open any more. -/
def Case.leaf (c : Case K) (p : Cand K) : Case K := ⟨c.base.add p.row, c.free + p.sockets, p :: c.worn, [], []⟩

/-- `c` without the piece `p`, which is the `k`-th one worn. -/
def Case.without (c : Case K) (k : Nat) (p : Cand K) : Case K :=
  { c with base := c.base.sub p.row, free := c.free - p.sockets, worn := c.worn.eraseIdx k }

def closes (lanes : List (Int × Lane K)) (p : Cand K) : Bool := lanes.any fun x => x.1 + p.worth x.2.price x.2.socket < 0

/-- The first that the lanes don't close, and those after it. -/
def firstLeft (lanes : List (Int × Lane K)) : List (Cand K) → Option (Cand K × List (Cand K))
  | [] => none
  | p :: l => if closes lanes p then firstLeft lanes l else some (p, l)

def pickLanes (all : Array (Lane K)) (c : Case K) (l : List Nat) : List (Int × Lane K) :=
  l.filterMap fun i => all[i]?.map fun x => (x.over c.base c.free, x)

/-- Goes through a tree. `true`: every case is closed. -/
def check (W : World K) (lanes : Array (Lane K)) (known : Array (Known K)) : Tree K → Job K → Bool
  | .price p next, .case c => (List.finRange K).all (fun i => 0 ≤ p[i]) && match (c.price W p).tighten.settle with
    | none => true
    | some c => check W lanes known next (.case c)
  | .wear k child next, .case c => match c.slots[k]? with
    | none => false
    | some s => match c.next W k s s.entries with
      | none => true
      | some (d, l) => check W lanes known child (.case d) && check W lanes known next (.case (c.keep k s l))
  | .done k, .case c => match c.slots[k]? with
    | none => false
    | some s => (c.next W k s s.entries).isNone
  | .use i, .case c => match known[i]? with
    | none => false
    | some x => x.covers c
  | .last l next, .case c => match c.slots with
    | [s] => check W lanes known next (.each c (s.entries.map (·.cand)) (pickLanes lanes c l))
    | _ => false
  | .fill k exact l next, .case c => c.slots.isEmpty && match c.worn[k]? with
    | none => false
    | some p =>
      let c := c.without k p
      let l := pickLanes lanes c l
      check W lanes known next (.each c ((W.fill exact p fun r n => closes l (bare n r)).map full) l)
  | .one child next, .each c l x => match firstLeft x l with
    | none => true
    | some (p, l) => check W lanes known child (.case (c.leaf p)) && check W lanes known next (.each c l x)
  | .rest, .each _ l x => (firstLeft x l).isNone
  | _, _ => false

/-! ## What it means that a case is closed -/

/-- What has to be true of the parts of a `World`. `holds p r`: with the right jewels, `p` can bring `r`. `agree`: these
can be worn together, as far as `clash` is concerned. -/
structure Sound (W : World K) where
  holds : Cand K → Row K → Prop
  agree : List (Cand K) → Prop
  covered : ∀ {p r}, holds p r → ∃ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) ∧ G.length ≤ p.sockets ∧
    ∀ i : Fin K, r[i] ≤ p.row[i] + (G.map (·[i])).sum
  fewer : ∀ {l m}, (∀ x ∈ l, x ∈ m) → agree m → agree l
  clash : ∀ {l p}, W.clash l p = true → ¬ agree (p :: l)
  fill : ∀ {exact p prune r}, holds p r → (∃ q ∈ W.fill exact p prune, ∀ i : Fin K, r[i] ≤ q[i]) ∨
    ∃ (q : Row K) (n : Nat) (G : List (Row K)), prune q n = true ∧ (∀ g ∈ G, g ∈ W.gems) ∧ G.length ≤ n ∧
      ∀ i : Fin K, r[i] ≤ q[i] + (G.map (·[i])).sum
  whole : ∀ r, holds (full r) r
  whole_agree : ∀ {r l}, agree l → agree (full r :: l)

/-- What an open slot holds, and what that brings with its jewels. -/
structure Choice (K : Nat) where
  rank : Nat
  group : Group
  entry : Entry K
  row : Row K

/-- `l` and `m` go together, one by one. -/
inductive Along (R : α → β → Prop) : List α → List β → Prop
  | nil : Along R [] []
  | cons {a b l m} : R a b → Along R l m → Along R (a :: l) (b :: m)

/-- No loss is below its bound. -/
def Over (low loss : List Int) : Prop := ∀ (j : Nat) (a : Int), low[j]? = some a → ∃ b, loss[j]? = some b ∧ a ≤ b

/-- `x` is something the slot can hold. -/
def Has (s : Slot K) (x : Choice K) : Prop := s.rank = x.rank ∧ s.group = x.group ∧ x.entry ∈ s.entries ∧ Over s.low x.entry.loss

/-- A choice for every open slot that gets what is needed. `worn`: the pieces that are worn already, and what each of them
brings. `extra`: the jewels in the sockets of pieces the case doesn't name. -/
structure Solves {W : World K} (S : Sound W) (c : Case K) (l : List (Choice K)) (worn : List (Cand K × Row K)) (extra : List (Row K)) : Prop where
  slots : Along Has c.slots l
  known : ∀ x ∈ l, ⟨x.entry.cand, []⟩ ∈ W.entries x.group
  holds : ∀ x ∈ l, S.holds x.entry.cand x.row
  fits : l.Pairwise fun x y => fits x.rank x.entry.cand y.rank y.entry.cand
  same : worn.map (·.1) = c.worn
  wornHolds : ∀ x ∈ worn, S.holds x.1 x.2
  gems : ∀ g ∈ extra, g ∈ W.gems
  free : extra.length + (worn.map fun x => (x.1.sockets : Int)).sum ≤ c.free
  agree : S.agree (l.map (·.entry.cand) ++ c.worn)
  room : ∀ (j : Nat) (r : Int), c.room[j]? = some r → (l.map fun x => x.entry.loss.getD j 0).sum ≤ r
  meets : ∀ i : Fin K, W.need[i] + (worn.map (·.1.row[i])).sum ≤
    c.base[i] + (worn.map (·.2[i])).sum + (extra.map (·[i])).sum + (l.map (·.row[i])).sum

/-- No choice gets what is needed. -/
def Closed {W : World K} (S : Sound W) (c : Case K) : Prop := ∀ l worn extra, ¬ Solves S c l worn extra

/-! ## Lists -/

theorem Along.length {R : α → β → Prop} {l m} (h : Along R l m) : l.length = m.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Along.imp {R S : α → β → Prop} {l m} (h : Along R l m) (f : ∀ a ∈ l, ∀ b ∈ m, R a b → S a b) : Along S l m := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (f _ (by simp) _ (by simp) h) (ih fun a ha b hb => f a (by simp [ha]) b (by simp [hb]))

theorem Along.map {R : γ → δ → Prop} (f : α → γ) (g : β → δ) {l m} (h : Along (fun a b => R (f a) (g b)) l m) : Along R (l.map f) (m.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem Along.get {R : α → β → Prop} {l m} (h : Along R l m) {k : Nat} {a : α} (ha : l[k]? = some a) :
    ∃ b, m[k]? = some b ∧ R a b ∧ Along R (l.eraseIdx k) (m.eraseIdx k) ∧ ∀ c, R c b → Along R (l.set k c) m := by
  induction h generalizing k with
  | nil => simp at ha
  | cons h t ih => cases k with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, h, t, fun c hc => .cons hc t⟩
    | succ k =>
      obtain ⟨b, h1, h2, h3, h4⟩ := ih (by simpa using ha)
      exact ⟨b, by simpa using h1, h2, .cons h h3, fun c hc => .cons h (h4 c hc)⟩

theorem Along.right {R : α → β → Prop} {l m} (h : Along R l m) {b : β} (hb : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, h1, h2⟩ := ih hb; exact ⟨a, by simp [h1], h2⟩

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

theorem map_eraseIdx (f : α → β) (l : List α) (k : Nat) : (l.map f).eraseIdx k = (l.eraseIdx k).map f := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k <;> simp [ih]

theorem fits_symm (r t : Nat) (p q : Cand K) : fits r p t q = fits t q r p := by
  unfold fits
  grind

theorem pairwise_eraseIdx {l : List α} {R : α → α → Prop} (symm : ∀ x y, R x y → R y x) (h : l.Pairwise R) {k : Nat} {x y : α}
    (hk : l[k]? = some x) (hy : y ∈ l.eraseIdx k) : R x y := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    cases k with
    | zero => simp at hk hy; subst hk; exact h1 y hy
    | succ k =>
      simp at hk hy
      rcases hy with rfl | hy
      · exact symm _ _ (h1 x (List.mem_of_getElem? hk))
      · exact ih h2 hk hy

/-! ## Taking out what falls short is safe -/

theorem minus_get {x y : List Int} {j : Nat} {v : Int} (h : (minus x y)[j]? = some v) : ∃ a b, x[j]? = some a ∧ y[j]? = some b ∧ v = a - b := by
  unfold minus at h
  rw [List.getElem?_zipWith] at h
  match hx : x[j]?, hy : y[j]? with
  | some a, some b => simp [hx, hy] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
  | none, _ => simp [hx] at h
  | some _, none => simp [hx, hy] at h

theorem within_iff {l r : List Int} : within l r = true ↔ ∀ (j : Nat) (a b : Int), l[j]? = some a → r[j]? = some b → a ≤ b := by
  induction l generalizing r with
  | nil => simp [within]
  | cons x l ih => cases r with
    | nil => simp [within]
    | cons y r =>
      simp only [within, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ (_ | j) a b ha hb
        · simp at ha hb; omega
        · exact h2 j a b (by simpa using ha) (by simpa using hb)
      · intro h
        exact ⟨h 0 x y rfl rfl, fun j a b ha hb => h (j + 1) a b (by simpa using ha) (by simpa using hb)⟩

/-- What is left of the room when the other slots fall short by at least as much as they have to. -/
theorem here_get {l : List (Slot K)} {m : List (Choice K)} (h : Along Has l m) {room : List Int} {j : Nat} {v : Int}
    (hv : (l.foldl (fun r t => minus r t.low) room)[j]? = some v) :
    ∃ r, room[j]? = some r ∧ v + (m.map fun x => x.entry.loss.getD j 0).sum ≥ r := by
  induction h generalizing room with
  | nil => exact ⟨v, hv, by simp⟩
  | cons h _ ih =>
    obtain ⟨r, h1, h2⟩ := ih hv
    obtain ⟨a, b, h3, h4, rfl⟩ := minus_get h1
    obtain ⟨x, h5, h6⟩ := h.2.2.2 j b h4
    refine ⟨a, h3, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.getD_eq_getElem?_getD, h5, Option.getD_some] at *
    omega

theorem trim_sound {keep : Slot K → Entry K → Bool} {l : List (Slot K)} {m : List (Choice K)} (h : Along Has l m) {room : List Int}
    (hr : ∀ (j : Nat) (r : Int), room[j]? = some r → (m.map fun x => x.entry.loss.getD j 0).sum ≤ r)
    (hk : ∀ s ∈ l, ∀ x ∈ m, Has s x → keep s x.entry = true) : Along Has (trim keep room l) m := by
  induction h generalizing room with
  | nil => exact .nil
  | @cons s x l m h t ih =>
    simp only [List.map_cons, List.sum_cons] at hr
    refine .cons ⟨h.1, h.2.1, List.mem_filter.mpr ⟨h.2.2.1, ?_⟩, h.2.2.2⟩ (ih (fun j r e => ?_) fun s hs x hx => hk s (by simp [hs]) x (by simp [hx]))
    · rw [Bool.and_eq_true]
      refine ⟨within_iff.mpr fun j a b ha hb => ?_, hk s (by simp) x (by simp) h⟩
      obtain ⟨r, h1, h2⟩ := here_get t hb
      have := hr j r h1
      simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some] at *
      omega
    · obtain ⟨a, b, h1, h2, rfl⟩ := minus_get e
      obtain ⟨y, h3, h4⟩ := h.2.2.2 j b h2
      have := hr j a h1
      simp only [List.getD_eq_getElem?_getD, h3, Option.getD_some] at *
      omega

theorem relow_sound {s : Slot K} {x : Choice K} (h : Has s x) : Has s.relow x := by
  unfold Slot.relow
  split
  · exact h
  · next e l he =>
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have key (l : List (Entry K)) (m : List Int) : (∀ (j : Nat) (a : Int), (l.foldl (fun m x => m.zipWith min x.loss) m)[j]? = some a → ∃ b, m[j]? = some b ∧ a ≤ b) ∧
        ∀ y ∈ l, Over (l.foldl (fun m x => m.zipWith min x.loss) m) y.loss := by
      induction l generalizing m with
      | nil => exact ⟨fun j a h => ⟨a, h, Int.le_refl a⟩, by simp⟩
      | cons z l ih =>
        obtain ⟨h1, h2⟩ := ih (m.zipWith min z.loss)
        have both (j : Nat) (a : Int) (h : (m.zipWith min z.loss)[j]? = some a) : ∃ b c, m[j]? = some b ∧ z.loss[j]? = some c ∧ a = min b c := by
          rw [List.getElem?_zipWith] at h
          match hx : m[j]?, hy : z.loss[j]? with
          | some b, some c => simp [hx, hy] at h; exact ⟨b, c, rfl, rfl, h.symm⟩
          | none, _ => simp [hx] at h
          | some _, none => simp [hx, hy] at h
        simp only [List.foldl_cons]
        refine ⟨fun j a h => ?_, fun y hy j a h => ?_⟩
        · obtain ⟨b, h3, h4⟩ := h1 j a h
          obtain ⟨p, q, h5, h6, rfl⟩ := both j b h3
          exact ⟨p, h5, by omega⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨b, h3, h4⟩ := h1 j a h
            obtain ⟨p, q, h5, h6, rfl⟩ := both j b h3
            exact ⟨q, h6, by omega⟩
          · exact h2 y hy j a h
    obtain ⟨h1, h2⟩ := key l (e.loss.take memory)
    have hx := h.2.2.1
    rw [he] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · intro j a ha
      obtain ⟨b, h3, h4⟩ := h1 j a ha
      rw [List.getElem?_take] at h3
      split at h3
      · exact ⟨b, by rw [hx]; exact h3, h4⟩
      · simp at h3
    · exact h2 _ hx

variable {W : World K} {S : Sound W}

/-- The same choice in a case that only differs in its slots. -/
theorem Solves.slots_to {c : Case K} {l worn extra} (h : Solves S c l worn extra) {slots : List (Slot K)} (hs : Along Has slots l) :
    Solves S { c with slots := slots } l worn extra := { h with slots := hs }

theorem Solves.tighten {c : Case K} {l worn extra} (h : Solves S c l worn extra) : Solves S c.tighten l worn extra :=
  h.slots_to (trim_sound h.slots h.room fun _ _ _ _ _ => rfl)

theorem Solves.settle {c : Case K} {l worn extra} (h : Solves S c l worn extra) : ∃ d, c.settle = some d ∧ Solves S d l worn extra := by
  have full {c : Case K} (h : Solves S c l worn extra) : ¬ c.slots.any (·.entries.isEmpty) = true := fun e => by
    obtain ⟨s, h1, h2⟩ := List.any_eq_true.mp e
    have : ∀ {a : List (Slot K)} {m : List (Choice K)}, Along Has a m → s ∈ a → False := fun h => by
      induction h with
      | nil => simp
      | cons h _ ih =>
        intro hs
        rcases List.mem_cons.mp hs with rfl | hs
        · have := h.2.2.1; rw [List.isEmpty_iff.mp h2] at this; simp at this
        · exact ih hs
    exact this h.slots h1
  unfold Case.settle
  rw [ite_eq_right (full h)]
  split
  · exact ⟨_, rfl, h⟩
  · have h' : Solves S ({ c with slots := c.slots.map Slot.relow } : Case K).tighten l worn extra := by
      refine (h.slots_to ?_).tighten
      have := Along.map (R := Has) Slot.relow id (h.slots.imp fun _ _ _ _ h => relow_sound h)
      simpa using this
    dsimp only
    rw [ite_eq_right (full h')]
    exact ⟨_, rfl, h'⟩

theorem closed_of_settle {c : Case K} (h : ∀ d, c.settle = some d → Closed S d) : Closed S c := fun l worn extra hs => by
  obtain ⟨d, h1, h2⟩ := hs.settle
  exact h d h1 l worn extra h2

/-! ## Prices -/

theorem gem_worth {p : Row K} {g : Row K} (h : g ∈ W.gems) : p.worth g ≤ W.socket p := by
  have := le_most (List.mem_map_of_mem (f := fun g => (p.worth g, ())) h)
  unfold World.socket; omega

/-- Weak duality: at prices that are not negative, what gets what is needed is worth as much, and no jewel is worth more
than the best one. -/
theorem duality {p : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i]) {G rows : List (Row K)} (hG : ∀ g ∈ G, g ∈ W.gems) {free : Nat} (len : G.length ≤ free)
    {base : Row K} (meets : ∀ i : Fin K, W.need[i] ≤ base[i] + (G.map (·[i])).sum + (rows.map (·[i])).sum) :
    p.worth W.need ≤ p.worth base + W.socket p * free + (rows.map p.worth).sum := by
  have h1 : p.worth W.need ≤ p.worth base + (G.map p.worth).sum + (rows.map p.worth).sum := by
    rw [← worth_sum, ← worth_sum, ← worth_add, ← worth_add]
    refine worth_mono hp fun i => ?_
    rw [Row.add_get, Row.add_get, sum_get, sum_get]
    exact meets i
  have h2 := sum_le (f := p.worth) (g := fun _ => W.socket p) fun g hg => gem_worth (p := p) (hG g hg)
  rw [sum_const] at h2
  have h3 : W.socket p * G.length ≤ W.socket p * free := Int.mul_le_mul_of_nonneg_left (by omega) (by unfold World.socket; omega)
  omega

/-- What worn pieces bring, as jewels. -/
theorem worn_gems (S : Sound W) {worn : List (Cand K × Row K)} (h : ∀ x ∈ worn, S.holds x.1 x.2) :
    ∃ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) ∧ G.length ≤ (worn.map fun x => (x.1.sockets : Int)).sum ∧
      ∀ i : Fin K, (worn.map (·.2[i])).sum ≤ (worn.map (·.1.row[i])).sum + (G.map (·[i])).sum := by
  induction worn with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨G, h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨H, h4, h5, h6⟩ := S.covered (h x (by simp))
    refine ⟨H ++ G, fun g hg => ?_, ?_, fun i => ?_⟩
    · rcases List.mem_append.mp hg with hg | hg
      · exact h4 g hg
      · exact h1 g hg
    · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · have := h3 i
      have := h6 i
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega

theorem Solves.gather {c : Case K} {l worn extra} (h : Solves S c l worn extra) :
    ∃ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) ∧ G.length ≤ c.free ∧
      ∀ i : Fin K, W.need[i] ≤ c.base[i] + (G.map (·[i])).sum + (l.map (·.row[i])).sum := by
  obtain ⟨G, h1, h2, h3⟩ := worn_gems S h.wornHolds
  refine ⟨extra ++ G, fun g hg => ?_, ?_, fun i => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact h.gems g hg
    · exact h1 g hg
  · have := h.free; simp only [List.length_append]; omega
  · have := h3 i
    have := h.meets i
    simp only [List.map_append, List.sum_append]; omega

/-- All of a choice but the losses. -/
def Choice.view (x : Choice K) : Nat × Group × Cand K × Row K := (x.rank, x.group, x.entry.cand, x.row)

/-- The same choice in another case, with other losses. -/
theorem Solves.change {c d : Case K} {l m worn extra} (h : Solves S c l worn extra) (same : m.map Choice.view = l.map Choice.view)
    (slots : Along Has d.slots m) (room : ∀ (j : Nat) (r : Int), d.room[j]? = some r → (m.map fun x => x.entry.loss.getD j 0).sum ≤ r)
    (base : d.base = c.base) (free : d.free = c.free) (hw : d.worn = c.worn) : Solves S d m worn extra := by
  have all {P : Nat × Group × Cand K × Row K → Prop} (h : ∀ x ∈ l, P x.view) : ∀ x ∈ m, P x.view := fun x hx => by
    have := List.mem_map_of_mem (f := Choice.view) hx
    rw [same] at this
    obtain ⟨y, h1, h2⟩ := List.mem_map.mp this
    rw [← h2]; exact h y h1
  have maps {β : Type} (f : Nat × Group × Cand K × Row K → β) : m.map (fun x => f x.view) = l.map (fun x => f x.view) := by
    have := congrArg (List.map f) same
    simpa [Function.comp_def] using this
  refine ⟨slots, all (P := fun v => ⟨v.2.2.1, []⟩ ∈ W.entries v.2.1) h.known, all (P := fun v => S.holds v.2.2.1 v.2.2.2) h.holds, ?_,
    by rw [hw]; exact h.same, h.wornHolds, h.gems, by rw [free]; exact h.free, ?_, room, fun i => ?_⟩
  · have e (l : List (Choice K)) : (l.Pairwise fun x y => BuildProof.fits x.rank x.entry.cand y.rank y.entry.cand) ↔
        (l.map Choice.view).Pairwise fun v w => BuildProof.fits v.1 v.2.2.1 w.1 w.2.2.1 := by
      rw [List.pairwise_map]; rfl
    rw [e, same, ← e]; exact h.fits
  · rw [hw, show m.map (·.entry.cand) = l.map (·.entry.cand) from maps fun v => v.2.2.1]; exact h.agree
  · rw [base, show m.map (·.row[i]) = l.map (·.row[i]) from maps fun v => v.2.2.2[i]]; exact h.meets i

theorem Solves.price {c : Case K} {l worn extra} (h : Solves S c l worn extra) {p : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i]) :
    ∃ m, Solves S (c.price W p) m worn extra := by
  let socket := W.socket p
  let weigh (s : Slot K) := s.entries.map fun e => (e.cand.worth p socket, e)
  let new (s : Slot K) : Slot K := { s with low := 0 :: s.low, entries := (weigh s).map fun x => ⟨x.2.cand, (most (weigh s) - x.1) :: x.2.loss⟩ }
  have key {slots : List (Slot K)} {l : List (Choice K)} (h : Along Has slots l) : ∃ m, Along Has (slots.map new) m ∧ m.map Choice.view = l.map Choice.view ∧
      (∀ j, (m.map fun x => x.entry.loss.getD (j + 1) 0).sum = (l.map fun x => x.entry.loss.getD j 0).sum) ∧
      (m.map fun x => x.entry.loss.getD 0 0).sum = (slots.map fun s => most (weigh s)).sum - (l.map fun x => x.entry.cand.worth p socket).sum := by
    induction h with
    | nil => exact ⟨[], .nil, rfl, by simp, by simp⟩
    | @cons s x _ _ h _ ih =>
      obtain ⟨m, h1, h2, h3, h4⟩ := ih
      have mem : (x.entry.cand.worth p socket, x.entry) ∈ weigh s := List.mem_map_of_mem h.2.2.1
      refine ⟨{ x with entry := ⟨x.entry.cand, (most (weigh s) - x.entry.cand.worth p socket) :: x.entry.loss⟩ } :: m,
        .cons ⟨h.1, h.2.1, List.mem_map.mpr ⟨_, mem, rfl⟩, fun j a ha => ?_⟩ h1, by simp [h2, Choice.view], fun j => ?_, ?_⟩
      · cases j with
        | zero =>
          have := le_most mem
          simp [new] at ha ⊢; omega
        | succ j => simpa [new] using h.2.2.2 j a (by simpa [new] using ha)
      · have := h3 j
        simp only [List.map_cons, List.sum_cons, this, List.getD_cons_succ]
      · simp only [List.map_cons, List.sum_cons, h4, List.getD_cons_zero]; omega
  obtain ⟨m, h1, h2, h3, h4⟩ := key h.slots
  refine ⟨m, h.change h2 (by simpa [Case.price, new, weigh, Function.comp_def] using h1) (fun j r hr => ?_) rfl rfl rfl⟩
  simp only [Case.price, List.getElem?_take] at hr
  split at hr
  case isFalse => simp at hr
  cases j with
  | succ j => rw [h3]; exact h.room j r (by simpa using hr)
  | zero =>
    obtain ⟨G, g1, g2, g3⟩ := h.gather
    have cover (x : Choice K) (hx : x ∈ l) : p.worth x.row ≤ x.entry.cand.worth p socket := by
      obtain ⟨H, h5, h6, h7⟩ := S.covered (h.holds x hx)
      have : p.worth x.row ≤ p.worth x.entry.cand.row + (H.map p.worth).sum := by
        rw [← worth_sum, ← worth_add]
        exact worth_mono hp fun i => by rw [Row.add_get, sum_get]; exact h7 i
      have h8 := sum_le (f := p.worth) (g := fun _ => W.socket p) fun g hg => gem_worth (p := p) (h5 g hg)
      rw [sum_const] at h8
      have : W.socket p * H.length ≤ W.socket p * x.entry.cand.sockets := Int.mul_le_mul_of_nonneg_left (by omega) (by unfold World.socket; omega)
      simp only [Cand.worth, socket]; omega
    have h5 := duality hp (rows := l.map (·.row)) g1 g2 (by simpa [List.map_map, Function.comp_def] using g3)
    have h6 := sum_le cover
    rw [List.map_map] at h5
    simp only [List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.some.injEq] at hr h5
    rw [h4]
    have : (c.slots.map fun s => most (weigh s)).sum = (c.slots.map fun s => most (s.entries.map fun e => (e.cand.worth p (W.socket p), e))).sum := rfl
    omega

/-! ## Wearing something -/

theorem Solves.put {c : Case K} {l worn extra} (h : Solves S c l worn extra) {k : Nat} {s : Slot K} {x : Choice K} (hs : c.slots[k]? = some s)
    (hx : l[k]? = some x) : Solves S (c.put W k s x.entry) (l.eraseIdx k) ((x.entry.cand, x.row) :: worn) extra := by
  obtain ⟨y, h1, h2, h3, -⟩ := h.slots.get hs
  obtain rfl : x = y := by rw [hx] at h1; simpa using h1
  have hxl := List.mem_of_getElem? hx
  have sub {y} (hy : y ∈ l.eraseIdx k) : y ∈ l := List.mem_of_mem_eraseIdx hy
  have room : ∀ (j : Nat) (r : Int), (minus c.room x.entry.loss)[j]? = some r → ((l.eraseIdx k).map fun x => x.entry.loss.getD j 0).sum ≤ r := fun j r hr => by
    obtain ⟨a, b, h4, h5, rfl⟩ := minus_get hr
    have := h.room j a h4
    rw [sum_eraseIdx hx] at this
    simp only [List.getD_eq_getElem?_getD, h5, Option.getD_some] at *
    omega
  refine ⟨trim_sound h3 room fun t _ y hy hty => ?_, fun y hy => h.known y (sub hy), fun y hy => h.holds y (sub hy), h.fits.sublist (List.eraseIdx_sublist ..),
    by simp [Case.put, h.same], fun y hy => ?_, h.gems, ?_, S.fewer (fun y hy => ?_) h.agree, room, fun i => ?_⟩
  · have := pairwise_eraseIdx (R := fun x y => BuildProof.fits x.rank x.entry.cand y.rank y.entry.cand) (fun x y h => by rw [fits_symm]; exact h) h.fits hx hy
    rw [h2.1, hty.1, this, Bool.true_and]
    match hc : W.clash (x.entry.cand :: c.worn) y.entry.cand with
    | false => rfl
    | true =>
      refine absurd (S.fewer (fun z hz => ?_) h.agree) (S.clash hc)
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hz ⊢
      rcases hz with rfl | rfl | hz
      · exact .inl ⟨y, sub hy, rfl⟩
      · exact .inl ⟨x, hxl, rfl⟩
      · exact .inr hz
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact h.holds x hxl
    · exact h.wornHolds y hy
  · have := h.free
    simp only [Case.put, List.map_cons, List.sum_cons]; omega
  · simp only [Case.put, List.mem_cons, List.mem_append, List.mem_map] at hy ⊢
    rcases hy with ⟨z, hz, rfl⟩ | rfl | hy
    · exact .inl ⟨z, sub hz, rfl⟩
    · exact .inl ⟨x, hxl, rfl⟩
    · exact .inr hy
  · have := h.meets i
    rw [sum_eraseIdx (f := (·.row[i])) hx] at this
    simp only [Case.put, List.map_cons, List.sum_cons, Row.add_get] at *
    omega

theorem next_none {c : Case K} {k : Nat} {s : Slot K} (hs : c.slots[k]? = some s) {L : List (Entry K)} (hn : c.next W k s L = none)
    {l worn extra} (h : Solves S c l worn extra) {x : Choice K} (hx : l[k]? = some x) (hL : x.entry ∈ L) : False := by
  induction L with
  | nil => simp at hL
  | cons e L ih =>
    unfold Case.next at hn
    split at hn
    · next he =>
      rcases List.mem_cons.mp hL with rfl | hL
      · obtain ⟨d, h1, -⟩ := (h.put hs hx).settle
        rw [he] at h1; simp at h1
      · exact ih hn hL
    · simp at hn

theorem next_some {c : Case K} {k : Nat} {s : Slot K} (hs : c.slots[k]? = some s) {L L' : List (Entry K)} {d : Case K} (hn : c.next W k s L = some (d, L'))
    (closed : Closed S d) {l worn extra} (h : Solves S c l worn extra) {x : Choice K} (hx : l[k]? = some x) (hL : x.entry ∈ L) : x.entry ∈ L' := by
  induction L with
  | nil => simp at hL
  | cons e L ih =>
    unfold Case.next at hn
    split at hn
    · next he =>
      rcases List.mem_cons.mp hL with rfl | hL
      · obtain ⟨d, h1, -⟩ := (h.put hs hx).settle
        rw [he] at h1; simp at h1
      · exact ih hn hL
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      rcases List.mem_cons.mp hL with rfl | hL
      · obtain ⟨d, h1, h2⟩ := (h.put hs hx).settle
        rw [he] at h1; simp only [Option.some.injEq] at h1; subst h1
        exact absurd h2 (closed _ _ _)
      · exact hL

/-- What a slot can hold in a case with a solution. -/
theorem Solves.at {c : Case K} {l worn extra} (h : Solves S c l worn extra) {k : Nat} {s : Slot K} (hs : c.slots[k]? = some s) :
    ∃ x, l[k]? = some x ∧ Has s x ∧ ∀ L, x.entry ∈ L → Solves S (c.keep k s L) l worn extra := by
  obtain ⟨x, h1, h2, -, h4⟩ := h.slots.get hs
  exact ⟨x, h1, h2, fun L hL => h.slots_to (h4 _ ⟨h2.1, h2.2.1, hL, h2.2.2.2⟩)⟩

/-! ## Cases without open slots -/

theorem Along.nil_left {R : α → β → Prop} {m} (h : Along R [] m) : m = [] := by cases h; rfl

theorem Solves.empty {c : Case K} {l worn extra} (h : Solves S c l worn extra) (hs : c.slots = []) : l = [] := by
  have := h.slots; rw [hs] at this; exact this.nil_left

theorem Solves.leaf {c : Case K} {l worn extra} (h : Solves S c l worn extra) {x : Choice K} (hl : l = [x]) :
    Solves S (c.leaf x.entry.cand) [] ((x.entry.cand, x.row) :: worn) extra := by
  subst hl
  refine ⟨.nil, by simp, by simp, .nil, by simp [Case.leaf, h.same], fun y hy => ?_, h.gems, ?_, h.agree, by simp [Case.leaf], fun i => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact h.holds x (by simp)
    · exact h.wornHolds y hy
  · have := h.free
    simp only [Case.leaf, List.map_cons, List.sum_cons]; omega
  · have := h.meets i
    simp only [Case.leaf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Row.add_get] at *
    omega

/-- The worn piece `p`, which brings `r`, is replaced by something that brings at least as much and has no sockets. -/
theorem Solves.refill {c : Case K} {worn extra} (h : Solves S c [] worn extra) {k : Nat} {p : Cand K} {r q : Row K} (hk : worn[k]? = some (p, r))
    (hq : ∀ i : Fin K, r[i] ≤ q[i]) : Solves S ((c.without k p).leaf (full q)) [] ((full q, q) :: worn.eraseIdx k) extra := by
  have hc : c.worn = worn.map (·.1) := h.same.symm
  refine ⟨.nil, by simp, by simp, .nil, by simp [Case.leaf, Case.without, hc, map_eraseIdx], fun y hy => ?_, h.gems, ?_, ?_, by simp [Case.leaf], fun i => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact S.whole q
    · exact h.wornHolds y (List.mem_of_mem_eraseIdx hy)
  · have := h.free
    rw [sum_eraseIdx hk] at this
    have h2 : 0 ≤ ((worn.eraseIdx k).map fun x => (x.1.sockets : Int)).sum := by
      have := sum_le (l := worn.eraseIdx k) (f := fun _ => 0) (g := fun x => (x.1.sockets : Int)) fun _ _ => by omega
      rw [sum_const] at this; omega
    simp only [Case.leaf, Case.without, full, bare, List.map_cons, List.sum_cons] at *; omega
  · refine S.whole_agree (S.fewer (fun y hy => ?_) h.agree)
    simp only [Case.without, List.map_nil, List.nil_append] at hy ⊢
    exact List.mem_of_mem_eraseIdx hy
  · have := h.meets i
    have := hq i
    rw [sum_eraseIdx (f := (·.1.row[i])) hk, sum_eraseIdx (f := (·.2[i])) hk] at *
    simp only [Case.leaf, Case.without, full, bare, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Row.add_get, Row.sub_get] at *
    omega

/-- A lane with the right numbers. -/
def Lane.Good (W : World K) (l : Lane K) : Prop := (∀ i : Fin K, 0 ≤ l.price[i]) ∧ l = W.lane l.price

/-- What a lane needs to close a case. -/
theorem lane_sound {l : Lane K} (good : l.Good W) {base q : Row K} {free n : Nat} (h : l.over base free + l.price.worth q + l.socket * n < 0)
    {G : List (Row K)} (hG : ∀ g ∈ G, g ∈ W.gems) (len : G.length ≤ free + n) :
    ¬ ∀ i : Fin K, W.need[i] ≤ base[i] + q[i] + (G.map (·[i])).sum := fun meets => by
  obtain ⟨g1, g2⟩ := good
  have := duality g1 (rows := []) (base := base.add q) hG len (fun i => by rw [Row.add_get]; simpa using meets i)
  rw [g2] at h
  simp only [Lane.over, World.lane, worth_add, List.map_nil, List.sum_nil, Int.natCast_add, Int.mul_add] at *
  omega

/-- The lanes a job comes with say what they leave of its case. -/
def Fine (W : World K) (c : Case K) (x : List (Int × Lane K)) : Prop := ∀ y ∈ x, y.2.Good W ∧ y.1 = y.2.over c.base c.free

theorem pick_fine {lanes : Array (Lane K)} (good : ∀ l ∈ lanes, l.Good W) (c : Case K) (l : List Nat) : Fine W c (pickLanes lanes c l) := by
  intro y hy
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp hy
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨good x (Array.mem_of_getElem? h1), rfl⟩

theorem closes_sound {c : Case K} {x : List (Int × Lane K)} (fine : Fine W c x) {p : Cand K} (h : closes x p = true) {G : List (Row K)}
    (hG : ∀ g ∈ G, g ∈ W.gems) (len : G.length ≤ c.free + p.sockets) : ¬ ∀ i : Fin K, W.need[i] ≤ c.base[i] + p.row[i] + (G.map (·[i])).sum := by
  obtain ⟨y, h1, h2⟩ := List.any_eq_true.mp h
  obtain ⟨h3, h4⟩ := fine y h1
  simp only [Cand.worth] at h2
  have h2 := of_decide_eq_true h2
  exact lane_sound h3 (by omega) hG len

theorem closes_leaf {c : Case K} {x : List (Int × Lane K)} (fine : Fine W c x) {p : Cand K} (h : closes x p = true) : Closed S (c.leaf p) := by
  intro l worn extra hs
  obtain rfl := hs.empty rfl
  obtain ⟨G, h1, h2, h3⟩ := hs.gather
  exact closes_sound fine h h1 h2 fun i => by
    have := h3 i
    simp only [Case.leaf, Row.add_get, List.map_nil, List.sum_nil] at this; omega

theorem firstLeft_none {c : Case K} {x : List (Int × Lane K)} (fine : Fine W c x) {l : List (Cand K)} (h : firstLeft x l = none) :
    ∀ p ∈ l, Closed S (c.leaf p) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    unfold firstLeft at h
    split at h
    · next hq =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact closes_leaf fine hq
      · exact ih h p hp
    · simp at h

theorem firstLeft_some {c : Case K} {x : List (Int × Lane K)} (fine : Fine W c x) {l m : List (Cand K)} {q : Cand K} (h : firstLeft x l = some (q, m))
    (h1 : Closed S (c.leaf q)) (h2 : ∀ p ∈ m, Closed S (c.leaf p)) : ∀ p ∈ l, Closed S (c.leaf p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    unfold firstLeft at h
    intro p hp
    split at h
    · next hq =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact closes_leaf fine hq
      · exact ih h p hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact h2 p hp

/-! ## Known cases -/

theorem covers_sound {k : Known K} {c : Case K} (h : k.covers c = true) (closed : Closed S (k.start W)) : Closed S c := by
  intro l worn extra hs
  simp only [Known.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨G, g1, g2, g3⟩ := hs.gather
  refine closed (l.map fun x => { x with entry := ⟨x.entry.cand, []⟩ }) [] G
    ⟨?_, by simpa using hs.known, by simpa using hs.holds, by rw [List.pairwise_map]; exact hs.fits, rfl, by simp, g1, by simpa [Known.start] using Nat.le_trans g2 h2,
      S.fewer (fun x hx => ?_) hs.agree, by simp [Known.start], fun i => ?_⟩
  · simp only [Known.start, ← h1, List.map_map]
    refine Along.map (R := Has) _ _ (hs.slots.imp fun s _ x hx h => ⟨h.1, h.2.1, ?_, by simp [Over]⟩)
    show _ ∈ W.entries s.group
    rw [h.2.1]; exact hs.known x hx
  · simp only [Known.start, List.append_nil, List.map_map, List.mem_map, Function.comp_apply, List.mem_append] at hx ⊢
    exact .inl hx
  · have := g3 i
    have := atMost_iff.mp h3 i
    simp only [Known.start, List.map_nil, List.sum_nil, List.map_map, Function.comp_def]
    omega

/-- Nothing open: then it is about jewels only. -/
theorem closed_gems {k : Known K} (hs : k.slots = []) (h : ∀ G : List (Row K), (∀ g ∈ G, g ∈ W.gems) → G.length ≤ k.free →
    ¬ ∀ i : Fin K, W.need[i] ≤ k.base[i] + (G.map (·[i])).sum) : Closed S (k.start W) := by
  intro l worn extra hl
  obtain rfl := hl.empty (by simp [Known.start, hs])
  obtain ⟨G, g1, g2, g3⟩ := hl.gather
  exact h G g1 g2 fun i => by simpa [Known.start] using g3 i

/-! ## The tree -/

def Job.Closed (S : Sound W) : Job K → Prop
  | .case c => BuildProof.Closed S c
  | .each c l _ => ∀ p ∈ l, BuildProof.Closed S (c.leaf p)

def Job.Fine (W : World K) : Job K → Prop
  | .case _ => True
  | .each c _ x => BuildProof.Fine W c x

theorem check_sound (S : Sound W) {lanes : Array (Lane K)} (good : ∀ l ∈ lanes, l.Good W) {known : Array (Known K)}
    (hk : ∀ k ∈ known, Closed S (k.start W)) : ∀ {t : Tree K} {j : Job K}, j.Fine W → check W lanes known t j = true → j.Closed S
  | .price p next, .case c, _, h => by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, h⟩ := h
    intro l worn extra hs
    obtain ⟨m, hm⟩ := hs.price (fun i => hp i (List.mem_finRange i))
    refine closed_of_settle (fun d hd => ?_) m worn extra hm.tighten
    rw [hd] at h
    exact check_sound S good hk (j := .case d) trivial h
  | .wear k child next, .case c, _, h => by
    simp only [check] at h
    split at h
    · simp at h
    next s hk' =>
    intro l worn extra hs
    obtain ⟨x, h1, h2, h3⟩ := hs.at hk'
    split at h
    · next hn => exact next_none hk' hn hs h1 h2.2.2.1
    · next d L hn =>
      simp only [Bool.and_eq_true] at h
      exact check_sound S good hk (j := .case _) trivial h.2 l worn extra (h3 L (next_some hk' hn (check_sound S good hk (j := .case d) trivial h.1) hs h1 h2.2.2.1))
  | .done k, .case c, _, h => by
    simp only [check] at h
    split at h
    · simp at h
    next s hk' =>
    intro l worn extra hs
    obtain ⟨x, h1, h2, -⟩ := hs.at hk'
    exact next_none hk' (Option.isNone_iff_eq_none.mp h) hs h1 h2.2.2.1
  | .use i, .case c, _, h => by
    simp only [check] at h
    split at h
    · simp at h
    next x hx => exact covers_sound h (hk x (Array.mem_of_getElem? hx))
  | .last l next, .case c, _, h => by
    simp only [check] at h
    split at h
    · next s hs' =>
      have closed := check_sound S good hk (j := .each c _ _) (pick_fine good c l) h
      intro m worn extra hs
      have := hs.slots
      rw [hs'] at this
      cases this with
      | cons h1 h2 =>
        obtain rfl := h2.nil_left
        exact closed _ (List.mem_map_of_mem h1.2.2.1) _ _ _ (hs.leaf rfl)
    · simp at h
  | .fill k exact l next, .case c, _, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · simp at h
    next p hp =>
    have fine := pick_fine good (c.without k p) l
    have closed := check_sound S good hk (j := .each (c.without k p) _ _) fine h
    intro m worn extra hs
    obtain rfl := hs.empty (List.isEmpty_iff.mp h0)
    rw [← hs.same, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨⟨p, r⟩, hk', rfl⟩ := hp
    rcases S.fill (exact := exact) (prune := fun r n => closes (pickLanes lanes (c.without k p) l) (bare n r)) (hs.wornHolds _ (List.mem_of_getElem? hk'))
      with ⟨q, h1, h2⟩ | ⟨q, n, G, h1, h2, h3, h4⟩
    · exact closed _ (List.mem_map_of_mem h1) _ _ _ (hs.refill hk' h2)
    · obtain ⟨H, h5, h6, h7⟩ := worn_gems S (worn := worn.eraseIdx k) fun x hx => hs.wornHolds x (List.mem_of_mem_eraseIdx hx)
      refine closes_sound fine h1 (G := extra ++ H ++ G) (fun g hg => ?_) ?_ fun i => ?_
      · simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact hs.gems g hg
        · exact h5 g hg
        · exact h2 g hg
      · have := hs.free
        rw [sum_eraseIdx hk'] at this
        simp only [Case.without, bare, List.length_append] at *; omega
      · have := hs.meets i
        have := h7 i
        have := h4 i
        rw [sum_eraseIdx (f := (·.1.row[i])) hk', sum_eraseIdx (f := (·.2[i])) hk'] at *
        simp only [Case.without, bare, Row.sub_get, List.map_append, List.sum_append, List.map_nil, List.sum_nil] at *
        omega
  | .one child next, .each c l x, fine, h => by
    simp only [check] at h
    split at h
    · next hn => exact firstLeft_none fine hn
    · next p m hn =>
      simp only [Bool.and_eq_true] at h
      exact firstLeft_some fine hn (check_sound S good hk (j := .case (c.leaf p)) trivial h.1) (check_sound (j := .each c m x) S good hk fine h.2)
  | .rest, .each c l x, fine, h => by
    simp only [check] at h
    exact firstLeft_none fine (Option.isNone_iff_eq_none.mp h)

/-! ## Jewels only

When everything is worn, what is left is a choice of jewels. The number of prices this takes is small, and there are few
different cases, so these trees look at the jewels again at every step. -/

inductive Gems (K : Nat) where
  /-- Use these prices, and go on with the jewels they leave. -/
  | price (p : Row K) (next : Gems K)
  /-- Builds with this jewel, and builds without it. -/
  | gem (i : Nat) (yes no : Gems K)
  /-- Nothing is left to do. -/
  | stop

def checkGems (need : Row K) : Gems K → Row K → Nat → List (Row K) → Bool
  | .price p next, base, free, gems =>
    let l := gems.map fun g => (p.worth g, g)
    let socket := max 0 (most l)
    let room := p.worth base + socket * free - p.worth need
    (List.finRange K).all (fun i => 0 ≤ p[i]) &&
      if room < 0 then true else checkGems need next base free ((l.filter fun x => socket - x.1 ≤ room).map (·.2))
  | .gem i yes no, base, free, gems => match gems[i]? with
    | none => false
    | some g => (free = 0 || checkGems need yes (base.add g) (free - 1) gems) && checkGems need no base free (gems.eraseIdx i)
  | .stop, _, _, _ => false

theorem checkGems_sound {need : Row K} {t : Gems K} {base : Row K} {free : Nat} {gems : List (Row K)} (h : checkGems need t base free gems = true) :
    ∀ G : List (Row K), (∀ g ∈ G, g ∈ gems) → G.length ≤ free → ¬ ∀ i : Fin K, need[i] ≤ base[i] + (G.map (·[i])).sum := by
  induction t generalizing base free gems with
  | stop => simp [checkGems] at h
  | price p next ih =>
    simp only [checkGems, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, h⟩ := h
    generalize hs : max 0 (most (gems.map fun g => (p.worth g, g))) = socket at h
    intro G hG len meets
    have h1 : p.worth need ≤ p.worth base + (G.map p.worth).sum := by
      rw [← worth_sum, ← worth_add]
      exact worth_mono (fun i => hp i (List.mem_finRange i)) fun i => by rw [Row.add_get, sum_get]; exact meets i
    have h2 : ∀ g ∈ G, p.worth g ≤ socket := fun g hg => by
      have := le_most (List.mem_map_of_mem (f := fun g => (p.worth g, g)) (hG g hg))
      dsimp only at this; omega
    have h3 := sum_le (f := p.worth) (g := fun _ => socket) h2
    rw [sum_const] at h3
    have h4 : socket * G.length ≤ socket * free := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    split at h
    · omega
    · refine ih h G (fun g hg => ?_) len meets
      have := gap_le (f := p.worth) (g := fun _ => socket) h2 hg
      rw [sum_const] at this
      exact List.mem_map.mpr ⟨(p.worth g, g), List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun g => (p.worth g, g)) (hG g hg), by simp only [decide_eq_true_eq]; omega⟩, rfl⟩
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
      · refine ih1 hy (G.eraseIdx j) (fun x hx => hG x (List.mem_of_mem_eraseIdx hx)) ?_ fun k => ?_
        · rw [List.length_eraseIdx, ite_eq_left hlt]; omega
        · have := meets k
          rw [sum_eraseIdx (f := (·[k])) hj] at this
          rw [Row.add_get]; omega
    · exact ih2 hn G (fun x hx => (mem_eraseIdx hi (hG x hx)).resolve_left fun e => hg (e ▸ hx)) len meets

/-! ## One case after the other -/

/-- How a known case is closed. -/
inductive Step (K : Nat) where
  | gems (t : Gems K)
  | cases (t : Tree K)

def Step.check (W : World K) (lanes : Array (Lane K)) (known : Array (Known K)) (k : Known K) : Step K → Bool
  | .gems t => k.slots.isEmpty && checkGems W.need t k.base k.free W.gems
  | .cases t => BuildProof.check W lanes known t (.case (k.start W))

/-- Closes the cases of a list, where each can use those before it. `last`: what the closed cases have to show. -/
def checkAll (W : World K) (lanes : Array (Lane K)) (last : Array (Known K) → Bool) : List (Known K × Step K) → Array (Known K) → Bool
  | [], known => last known
  | (k, s) :: l, known => s.check W lanes known k && checkAll W lanes last l (known.push k)

theorem checkAll_sound (S : Sound W) {lanes : Array (Lane K)} (good : ∀ l ∈ lanes, l.Good W) {last : Array (Known K) → Bool} {l : List (Known K × Step K)}
    {known : Array (Known K)} (hk : ∀ k ∈ known, Closed S (k.start W)) (h : checkAll W lanes last l known = true) :
    ∃ known : Array (Known K), (∀ k ∈ known, Closed S (k.start W)) ∧ last known = true := by
  induction l generalizing known with
  | nil => exact ⟨known, hk, h⟩
  | cons x l ih =>
    obtain ⟨k, s⟩ := x
    simp only [checkAll, Bool.and_eq_true] at h
    refine ih (fun x hx => ?_) h.2
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hk x hx
    · match s with
      | .gems t =>
        simp only [Step.check, Bool.and_eq_true] at h
        exact closed_gems (List.isEmpty_iff.mp h.1.1) (checkGems_sound h.1.2)
      | .cases t => exact check_sound S good hk (j := .case _) trivial h.1

end BuildProof
