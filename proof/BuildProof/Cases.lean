/-!
# The case analysis

This file knows nothing about items. A *choice* takes one candidate from each of several lists and then some gems,
and every candidate and gem has a row of whole numbers. The question is whether the rows of some choice can add up
to at least `need` in every column. `check` goes through a tree of cases that somebody else has found, and
`check_sound` proves that if it says yes, no choice can.

Column 0 will be the goal and the others the rules, so "no choice can" will mean "no build that meets the rules
reaches the target".
-/

namespace BuildProof

variable {K : Nat}

/-- One number per column. -/
abbrev Row (K : Nat) := Vector Int K

def Row.zero : Row K := Vector.replicate K 0
def Row.add (x y : Row K) : Row K := Vector.zipWith (· + ·) x y

/-- The sum of `f i` over all columns. -/
def total : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => total k (fun i => f i.castSucc) + f (Fin.last k)

/-- What a row is worth at some prices, one per column. -/
def Row.worth (price x : Row K) : Int := total K fun i => price[i] * x[i]

/-- Something that can go in a slot. `family`: things of the same family can't be worn together. `none`: nothing is worn. -/
structure Cand (K : Nat) where
  family : Option Nat
  sockets : Nat
  row : Row K

/-- `rank` 0: goes with everything. Slots with other ranks hold things whose families go up with the rank, with the
empty ones at the end. That way no family comes twice, and only one order of the same things is looked at. -/
structure Slot (K : Nat) where
  rank : Nat
  cands : List (Cand K)

/-- A case: what is decided so far, and what is still open. -/
structure Case (K : Nat) where
  base : Row K
  /-- Sockets of what is decided. -/
  free : Nat
  slots : List (Slot K)
  gems : List (Row K)

/-- Do the families go up? -/
def before (p q : Cand K) : Bool := match p.family, q.family with
  | _, none => true
  | some a, some b => a < b
  | none, some _ => false

/-- Can `p` in a slot of rank `r` go with `q` in one of rank `t`? -/
def fits (r : Nat) (p : Cand K) (t : Nat) (q : Cand K) : Bool :=
  if r = 0 ∨ t = 0 then true else if r < t then before p q else if t < r then before q p else true

/-! ## Choices -/

/-- A choice: a candidate for each slot, together with that slot, and the gems. -/
structure Choice (c : Case K) (picks : List (Slot K × Cand K)) (gems : List (Row K)) : Prop where
  slots : picks.map (·.1) = c.slots
  mem : ∀ x ∈ picks, x.2 ∈ x.1.cands
  fit : picks.Pairwise fun x y => fits x.1.rank x.2 y.1.rank y.2
  known : ∀ g ∈ gems, g ∈ c.gems
  room : gems.length ≤ c.free + (picks.map (·.2.sockets)).sum

/-- What the choice adds up to in one column. -/
def reach (c : Case K) (picks : List (Slot K × Cand K)) (gems : List (Row K)) (i : Fin K) : Int :=
  c.base[i] + (picks.map (·.2.row[i])).sum + (gems.map (·[i])).sum

/-- Does it reach what is needed in every column? -/
def Meets (need : Row K) (c : Case K) (picks : List (Slot K × Cand K)) (gems : List (Row K)) : Prop :=
  ∀ i : Fin K, need[i] ≤ reach c picks gems i

/-- No choice does. This is what a closed case means. -/
def Closed (need : Row K) (c : Case K) : Prop := ∀ picks gems, Choice c picks gems → ¬ Meets need c picks gems

/-! ## Closing and splitting cases -/

/-- The largest of the numbers in front. -/
def most : List (Int × α) → Int
  | [] => 0
  | x :: l => l.foldl (fun m y => max m y.1) x.1

/-- What a candidate is worth, if each of its sockets holds a gem worth `socket`. -/
def Cand.worth (price : Row K) (socket : Int) (p : Cand K) : Int := price.worth p.row + socket * p.sockets

/-- The candidates of a slot with what they are worth, behind the best of these numbers. -/
def Slot.weigh (price : Row K) (socket : Int) (s : Slot K) : Int × Nat × List (Int × Cand K) :=
  let l := s.cands.map fun p => (p.worth price socket, p)
  (most l, s.rank, l)

/-- What the prices leave of a case. Every choice is worth at most the sum of the best candidates and the best gems. If that
is less than what is needed, the case is closed (`none`). If not, whatever lowers that sum below it can go. -/
def sieve (need : Row K) (price : Row K) (c : Case K) : Option (Case K) :=
  let gems := c.gems.map fun g => (price.worth g, g)
  let socket := max 0 (most gems)
  let slots := c.slots.map (·.weigh price socket)
  let slack := price.worth c.base + socket * c.free + (slots.map (·.1)).sum - price.worth need
  if slack < 0 ∨ c.slots.any (·.cands.isEmpty) then none else some {
    base := c.base
    free := c.free
    slots := slots.map fun x => ⟨x.2.1, (x.2.2.filter fun y => x.1 - y.1 ≤ slack).map (·.2)⟩
    gems := (gems.filter fun x => socket - x.1 ≤ slack).map (·.2) }

/-- Is every number of `x` at most that of `y`? `cols`: all columns. -/
def atMost (cols : List (Fin K)) (x y : Row K) : Bool := cols.all fun i => x[i] ≤ y[i]

/-- Can `q` always take the place of `p`? In a slot with a rank it has to be of the same family for that. -/
def beats (cols : List (Fin K)) (rank : Nat) (q p : Cand K) : Bool :=
  (rank = 0 || q.family == p.family) && p.sockets ≤ q.sockets && atMost cols p.row q.row

/-- Goes through a list and leaves out what something before it beats. The rest comes out in the opposite order. -/
def sweep (better : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun out p => if out.any (better · p) then out else p :: out) []
def thin (better : α → α → Bool) (l : List α) : List α := sweep better (sweep better l)

/-- The case without the candidates and gems that others beat. -/
def Case.thin (c : Case K) : Case K :=
  let cols := List.finRange K
  { c with
    slots := c.slots.map fun s => ⟨s.rank, BuildProof.thin (beats cols s.rank) s.cands⟩
    gems := BuildProof.thin (fun y x => atMost cols x y) c.gems }

/-- The tree of cases. -/
inductive Tree (K : Nat) where
  /-- Some slot has no candidates left. -/
  | empty
  /-- Use these prices, and go on with what they leave. -/
  | price (p : Row K) (next : Tree K)
  /-- Leave out what something else beats. -/
  | thin (next : Tree K)
  /-- Is candidate `i` of slot `k` used? One tree for yes, one for no. -/
  | cand (k i : Nat) (yes no : Tree K)
  /-- All slots are decided. Is gem `i` used, perhaps once more? -/
  | gem (i : Nat) (yes no : Tree K)

/-- The case in which slot `k` holds `p`. -/
def Case.wear (c : Case K) (k : Nat) (rank : Nat) (p : Cand K) : Case K where
  base := c.base.add p.row
  free := c.free + p.sockets
  slots := (c.slots.eraseIdx k).map fun s => { s with cands := s.cands.filter (fits rank p s.rank) }
  gems := c.gems

/-- The case in which slot `k`, which is `s`, does not hold its candidate `i`. -/
def Case.without (c : Case K) (k : Nat) (s : Slot K) (i : Nat) : Case K :=
  { c with slots := c.slots.set k { s with cands := s.cands.eraseIdx i } }

/-- Goes through a tree. `true`: every case is closed. -/
def check (need : Row K) : Tree K → Case K → Bool
  | .empty, c => c.slots.any (·.cands.isEmpty)
  | .price p next, c => (List.finRange K).all (fun i => 0 ≤ p[i]) && match sieve need p c with
    | none => true
    | some c => check need next c
  | .thin next, c => check need next c.thin
  | .cand k i yes no, c => match c.slots[k]? with
    | none => false
    | some s => match s.cands[i]? with
      | none => false
      | some p => check need yes (c.wear k s.rank p) && check need no (c.without k s i)
  | .gem i yes no, c => c.slots.isEmpty && match c.gems[i]? with
    | none => false
    | some g => (c.free = 0 || check need yes { c with base := c.base.add g, free := c.free - 1 })
      && check need no { c with gems := c.gems.eraseIdx i }

/-! ## Sums -/

theorem total_add : ∀ {k : Nat} (f g : Fin k → Int), total k (fun i => f i + g i) = total k f + total k g
  | 0, _, _ => rfl
  | k + 1, f, g => by simp only [total]; rw [total_add]; omega

theorem total_le : ∀ {k : Nat} {f g : Fin k → Int}, (∀ i, f i ≤ g i) → total k f ≤ total k g
  | 0, _, _, _ => Int.le_refl _
  | k + 1, f, g, h => by
    simp only [total]
    have := total_le (fun i => h i.castSucc)
    have := h (Fin.last k)
    omega

theorem total_zero : ∀ {k : Nat}, total k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp only [total]; rw [total_zero]; rfl

theorem worth_add (p x y : Row K) : p.worth (x.add y) = p.worth x + p.worth y := by
  unfold Row.worth
  rw [← total_add]
  congr 1; funext i
  simp [Row.add, Int.mul_add]

theorem worth_zero (p : Row K) : p.worth .zero = 0 := by
  unfold Row.worth
  rw [← total_zero (k := K)]
  congr 1; funext i
  simp [Row.zero]

/-- A sum of rows. -/
def Row.sum (l : List (Row K)) : Row K := l.foldr Row.add .zero

theorem sum_get (l : List (Row K)) (i : Fin K) : (Row.sum l)[i] = (l.map (·[i])).sum := by
  induction l with
  | nil => simp [Row.sum, Row.zero]
  | cons a l ih => simp only [Row.sum, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [← ih]; simp [Row.add]

theorem worth_sum (p : Row K) (l : List (Row K)) : p.worth (Row.sum l) = (l.map p.worth).sum := by
  induction l with
  | nil => simp [Row.sum, worth_zero]
  | cons a l ih => simp only [Row.sum, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [worth_add, ih]

/-- Prices are not negative, so what meets the needs is worth at least as much as they are. -/
theorem worth_mono {p x y : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i]) (h : ∀ i : Fin K, x[i] ≤ y[i]) : p.worth x ≤ p.worth y :=
  total_le fun i => Int.mul_le_mul_of_nonneg_left (h i) (hp i)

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

theorem sum_le {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]; omega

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

theorem sum_const (l : List α) (c : Int) : (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; rw [Int.natCast_add, Int.mul_add]; omega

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

/-! ## The ceiling

This is weak duality. For any prices that are not negative, a choice that meets the needs is worth at least as much as the
needs are, and it is worth at most the sum of the bounds `most`. So the gap between those two sums is not negative, and it
is at least what any single part of the choice falls short of its bound. -/

theorem ceiling {need price : Row K} {c : Case K} {gems} (hp : ∀ i : Fin K, 0 ≤ price[i]) {l : List α} {pick : α → Slot K × Cand K}
    (hc : Choice c (l.map pick) gems) (hm : Meets need c (l.map pick) gems) {socket : Int} (h0 : 0 ≤ socket)
    (hg : ∀ g ∈ gems, price.worth g ≤ socket) (most : α → Int) (hs : ∀ x ∈ l, (pick x).2.worth price socket ≤ most x) :
    let slack := price.worth c.base + socket * c.free + (l.map most).sum - price.worth need
    0 ≤ slack ∧ (∀ x ∈ l, most x - (pick x).2.worth price socket ≤ slack) ∧ (∀ g ∈ gems, socket - price.worth g ≤ slack) := by
  intro slack
  have e1 : price.worth need ≤ price.worth c.base + ((l.map fun x => (pick x).2.row).map price.worth).sum + (gems.map price.worth).sum := by
    rw [← worth_sum, ← worth_sum, ← worth_add, ← worth_add]
    refine worth_mono hp fun i => ?_
    have := hm i
    simp only [Row.add, Fin.getElem_fin, Vector.getElem_zipWith]
    have s1 := sum_get (l.map fun x => (pick x).2.row) i
    have s2 := sum_get gems i
    simp only [reach, Fin.getElem_fin, List.map_map] at *
    rw [s1, s2]; exact this
  have room := hc.room
  rw [List.map_map] at room
  have e2 : ((l.map fun x => (pick x).2.row).map price.worth).sum + socket * ((l.map ((·.2.sockets) ∘ pick)).sum : Nat)
      = (l.map fun x => (pick x).2.worth price socket).sum := by
    clear e1 hs hm hc slack room
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Cand.worth, Int.natCast_add, Int.mul_add, Function.comp_apply] at *; omega
  have e3 := sum_const gems socket
  have e4 : socket * gems.length ≤ socket * (c.free + (l.map ((·.2.sockets) ∘ pick)).sum : Nat) :=
    Int.mul_le_mul_of_nonneg_left (by omega) h0
  rw [Int.natCast_add, Int.mul_add] at e4
  have g1 := sum_le hs
  have g2 := sum_le hg
  refine ⟨by omega, fun x hx => ?_, fun g hx => ?_⟩
  · have := gap_le hs hx; omega
  · have := gap_le (g := fun _ => socket) hg hx; omega

/-! ## Every step is sound -/

/-- What the sums and the order of the families depend on. -/
def view (x : Slot K × Cand K) : Nat × Cand K := (x.1.rank, x.2)

/-- A choice that meets the needs is also one in every case with the same candidates and gems, so that case is not closed. -/
theorem Choice.refute {need : Row K} {c c' : Case K} {picks picks' : List (Slot K × Cand K)} {gems}
    (hc : Choice c picks gems) (hm : Meets need c picks gems)
    (closed : Closed need c') (base : c'.base = c.base) (free : c'.free = c.free) (same : picks'.map view = picks.map view)
    (slots : picks'.map (·.1) = c'.slots) (mem : ∀ x ∈ picks', x.2 ∈ x.1.cands) (known : ∀ g ∈ gems, g ∈ c'.gems) : False := by
  have by_view {β : Type} (f : Cand K → β) : picks'.map (fun x => f x.2) = picks.map (fun x => f x.2) := by
    have := congrArg (List.map fun v => f v.2) same
    simpa [view, Function.comp_def] using this
  refine closed picks' gems ⟨slots, mem, ?_, known, ?_⟩ fun i => ?_
  · have h := hc.fit
    have e (l : List (Slot K × Cand K)) : (l.Pairwise fun x y => fits x.1.rank x.2 y.1.rank y.2) ↔ (l.map view).Pairwise fun v w => fits v.1 v.2 w.1 w.2 := by
      rw [List.pairwise_map]; rfl
    rw [e] at h ⊢
    rw [same]; exact h
  · rw [by_view Cand.sockets, free]; exact hc.room
  · have := hm i
    unfold reach at *
    rw [base, by_view fun p => p.row[i]]; exact this

/-- Two lists that agree in what `f` and `g` say, side by side. -/
theorem side_by_side {l : List α} {m : List β} {f : α → γ} {g : β → γ} (h : l.map f = m.map g) :
    ∃ z : List (α × β), z.map (·.1) = l ∧ z.map (·.2) = m ∧ ∀ x ∈ z, f x.1 = g x.2 := by
  induction l generalizing m with
  | nil => cases m with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons b m => simp at h
  | cons a l ih => cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨z, h1, h2, h3⟩ := ih h.2
      refine ⟨(a, b) :: z, by simp [h1], by simp [h2], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact h3 x hx

/-- Leaving out what falls short by more than the slack. `l` has the slots of the case, each with a bound on what its
candidates are worth and with the candidates that stay. -/
theorem narrow_sound {need price : Row K} {c : Case K} (hp : ∀ i : Fin K, 0 ≤ price[i]) (l : List (Slot K × Int × List (Cand K)))
    (hl : c.slots = l.map (·.1)) {socket slack : Int} (h0 : 0 ≤ socket) (hg : ∀ g ∈ c.gems, price.worth g ≤ socket)
    (top : ∀ x ∈ l, ∀ p ∈ x.1.cands, p.worth price socket ≤ x.2.1)
    (hs : price.worth c.base + socket * c.free + (l.map (·.2.1)).sum - price.worth need ≤ slack) {gems' : List (Row K)}
    (keepGems : ∀ g ∈ c.gems, socket - price.worth g ≤ slack → g ∈ gems')
    (keep : ∀ x ∈ l, ∀ p ∈ x.1.cands, x.2.1 - p.worth price socket ≤ slack → p ∈ x.2.2)
    (closed : 0 ≤ slack → Closed need { c with slots := l.map fun x => ⟨x.1.rank, x.2.2⟩, gems := gems' }) : Closed need c := by
  intro picks gems hc hm
  obtain ⟨z, rfl, rfl, same⟩ := side_by_side (hc.slots.trans hl)
  have mem (x) (hx : x ∈ z) : x.1.2 ∈ x.2.1.cands := by
    have := hc.mem x.1 (List.mem_map_of_mem hx)
    rwa [same x hx] at this
  obtain ⟨g0, g1, g2⟩ := ceiling hp hc hm h0 (fun g h => hg g (hc.known g h)) (fun x => x.2.2.1) fun x hx =>
    top x.2 (List.mem_map_of_mem hx) x.1.2 (mem x hx)
  rw [List.map_map] at hs
  simp only [Function.comp_def] at hs
  refine hc.refute hm (closed (by omega)) (picks' := z.map fun x => (⟨x.2.1.rank, x.2.2.2⟩, x.1.2)) rfl rfl ?_ ?_ ?_ ?_
  · simp only [List.map_map]
    exact List.map_congr_left fun x hx => by simp [view, same x hx]
  · simp only [List.map_map]; rfl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact keep x.2 (List.mem_map_of_mem hx) x.1.2 (mem x hx) (by have := g1 x hx; omega)
  · exact fun g h => keepGems g (hc.known g h) (by have := g2 g h; omega)

/-- A slot without candidates has no choice. -/
theorem closed_empty {need : Row K} {c : Case K} {s : Slot K} (hs : s ∈ c.slots) (he : s.cands = []) : Closed need c := by
  intro picks gems hc _
  rw [← hc.slots] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have := hc.mem x hx
  rw [he] at this; simp at this

theorem sieve_sound {need price : Row K} {c : Case K} (hp : ∀ i : Fin K, 0 ≤ price[i])
    (h : ∀ c', sieve need price c = some c' → Closed need c') : Closed need c := by
  unfold sieve at h
  dsimp only at h
  generalize hso : max 0 (most (c.gems.map fun g => (price.worth g, g))) = socket at h
  generalize hsl : price.worth c.base + socket * c.free + ((c.slots.map (·.weigh price socket)).map (·.1)).sum - price.worth need = slack at h
  refine narrow_sound hp (slack := slack) (socket := socket) 
    (gems' := ((c.gems.map fun g => (price.worth g, g)).filter fun x => socket - x.1 ≤ slack).map (·.2))
    (c.slots.map fun s => (s, (s.weigh price socket).1, ((s.weigh price socket).2.2.filter fun y => (s.weigh price socket).1 - y.1 ≤ slack).map (·.2)))
    (by simp [Function.comp_def]) (by omega) (fun g hg => ?_) (fun x hx p hq => ?_) ?_ (fun g hg hs => ?_) (fun x hx p hq hs => ?_) fun h0 => ?_
  · have := le_most (List.mem_map_of_mem (f := fun g => (price.worth g, g)) hg)
    omega
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact le_most (List.mem_map_of_mem (f := fun p : Cand K => (p.worth price socket, p)) hq)
  · rw [← hsl]; simp only [List.map_map]; exact Int.le_refl _
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(price.worth g, g), ⟨⟨g, hg, rfl⟩, hs⟩, rfl⟩
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(p.worth price socket, p), ⟨List.mem_map_of_mem (f := fun p : Cand K => (p.worth price socket, p)) hq, hs⟩, rfl⟩
  · split at h
    · next he =>
      rcases he with he | he
      · omega
      · simp only [List.any_eq_true] at he
        obtain ⟨s, hs, he⟩ := he
        refine closed_empty (s := ⟨s.rank, _⟩) (List.mem_map.mpr ⟨_, List.mem_map_of_mem hs, rfl⟩) ?_
        simp [Slot.weigh, List.isEmpty_iff.mp he]
    · have := h _ rfl
      simp only [List.map_map] at this ⊢
      exact this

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

theorem atMost_iff {x y : Row K} : atMost (List.finRange K) x y = true ↔ ∀ i : Fin K, x[i] ≤ y[i] := by
  simp [atMost]

theorem beats_iff {rank : Nat} {q p : Cand K} : beats (List.finRange K) rank q p = true ↔
    (rank = 0 ∨ q.family = p.family) ∧ p.sockets ≤ q.sockets ∧ ∀ i : Fin K, p.row[i] ≤ q.row[i] := by
  simp only [beats, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, atMost_iff, and_assoc]

/-- What has been beaten can be replaced, so it is enough to look at the rest. -/
theorem thin_sound {need : Row K} {c : Case K} (closed : Closed need c.thin) : Closed need c := by
  intro picks gems hc hm
  have ex : ∀ x : Slot K × Cand K, ∃ q, x.2 ∈ x.1.cands →
      q ∈ thin (beats (List.finRange K) x.1.rank) x.1.cands ∧ beats (List.finRange K) x.1.rank q x.2 = true := fun x => by
    by_cases h : x.2 ∈ x.1.cands
    · obtain ⟨q, h1, h2⟩ := thin_spec (better := beats (List.finRange K) x.1.rank)
        (fun x => by simp [beats_iff]) (fun x y z h1 h2 => by rw [beats_iff] at *; grind) _ h
      exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x.2, fun h' => absurd h' h⟩
  have exg : ∀ x : Row K, ∃ y, x ∈ c.gems → y ∈ thin (fun y x => atMost (List.finRange K) x y) c.gems ∧ ∀ i : Fin K, x[i] ≤ y[i] := fun x => by
    by_cases h : x ∈ c.gems
    · obtain ⟨y, h1, h2⟩ := thin_spec (better := fun y x => atMost (List.finRange K) x y)
        (fun x => by simp [atMost_iff]) (fun x y z h1 h2 => by rw [atMost_iff] at *; grind) _ h
      exact ⟨y, fun _ => ⟨h1, atMost_iff.mp h2⟩⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  obtain ⟨up, hup⟩ := Classical.axiomOfChoice ex
  obtain ⟨upg, hupg⟩ := Classical.axiomOfChoice exg
  have good := fun x hx => hup x (hc.mem x hx)
  refine closed (picks.map fun x => (⟨x.1.rank, thin (beats (List.finRange K) x.1.rank) x.1.cands⟩, up x)) (gems.map upg)
    ⟨?_, ?_, ?_, ?_, ?_⟩ fun i => ?_
  · simp only [Case.thin, ← hc.slots, List.map_map]; rfl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (good x hx).1
  · rw [List.pairwise_map]
    refine hc.fit.imp_of_mem fun {x y} hx hy h => ?_
    have h1 := (beats_iff.mp (good x hx).2).1
    have h2 := (beats_iff.mp (good y hy).2).1
    revert h
    unfold fits before
    dsimp only
    rcases h1 with h1 | h1
    · simp [h1]
    rcases h2 with h2 | h2
    · simp [h2]
    rw [h1, h2]; exact id
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hupg x (hc.known x hx)).1
  · have room := hc.room
    have := sum_le (f := fun x : Slot K × Cand K => (x.2.sockets : Int)) (g := fun x => ((up x).sockets : Int)) (l := picks) fun x hx => by
      have := (beats_iff.mp (good x hx).2).2.1; omega
    have cast (l : List (Slot K × Cand K)) (f : Slot K × Cand K → Nat) : (l.map fun x => (f x : Int)).sum = ((l.map f).sum : Nat) := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [cast, cast] at this
    simp only [List.length_map, List.map_map, Function.comp_def, Case.thin]
    omega
  · have := hm i
    have s1 := sum_le (f := fun x : Slot K × Cand K => x.2.row[i]) (g := fun x => (up x).row[i]) (l := picks) fun x hx =>
      (beats_iff.mp (good x hx).2).2.2 i
    have s2 := sum_le (f := fun x : Row K => x[i]) (g := fun x => (upg x)[i]) (l := gems) fun x hx => (hupg x (hc.known x hx)).2 i
    unfold reach at *
    simp only [List.map_map, Function.comp_def, Case.thin]
    omega

theorem wear_sound {need : Row K} {c : Case K} {k : Nat} {s : Slot K} {p : Cand K}
    (closed : Closed need (c.wear k s.rank p)) {picks gems} (hc : Choice c picks gems) (hx : picks[k]? = some (s, p)) :
    ¬ Meets need c picks gems := by
  intro hm
  let thin (x : Slot K × Cand K) : Slot K × Cand K := ({ x.1 with cands := x.1.cands.filter (fits s.rank p x.1.rank) }, x.2)
  have hfit : ∀ y ∈ picks.eraseIdx k, fits s.rank p y.1.rank y.2 := fun y hy =>
    pairwise_eraseIdx (R := fun x y => fits x.1.rank x.2 y.1.rank y.2) (fun x y h => by rw [fits_symm]; exact h) hc.fit hx hy
  refine closed ((picks.eraseIdx k).map thin) gems ⟨?_, ?_, ?_, hc.known, ?_⟩ fun i => ?_
  · simp only [Case.wear, ← hc.slots, map_eraseIdx, List.map_map]; rfl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    simp only [thin, List.mem_filter]
    exact ⟨hc.mem x (List.mem_of_mem_eraseIdx hx), hfit x hx⟩
  · rw [List.pairwise_map]
    exact hc.fit.sublist (List.eraseIdx_sublist ..)
  · have room := hc.room
    have e := sum_eraseIdx (f := fun x => (x.2.sockets : Int)) hx
    have cast (l : List (Slot K × Cand K)) : (l.map fun x => (x.2.sockets : Int)).sum = ((l.map (·.2.sockets)).sum : Nat) := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [cast, cast] at e
    simp only [Case.wear, List.map_map, Function.comp_def, thin]
    dsimp only at e
    omega
  · have := hm i
    unfold reach at *
    rw [sum_eraseIdx (f := fun x => x.2.row[i]) hx] at this
    simp only [Case.wear, Row.add, List.map_map, Function.comp_def, thin, Fin.getElem_fin, Vector.getElem_zipWith] at *
    omega

theorem without_sound {need : Row K} {c : Case K} {k i : Nat} {s : Slot K}
    (closed : Closed need (c.without k s i)) {picks gems} (hc : Choice c picks gems) {q : Cand K} (hx : picks[k]? = some (s, q))
    (hq : q ∈ s.cands.eraseIdx i) : ¬ Meets need c picks gems := by
  intro hm
  refine hc.refute hm closed (picks' := picks.set k ({ s with cands := s.cands.eraseIdx i }, q)) rfl rfl ?_ ?_ ?_ hc.known
  · rw [List.map_set]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    split
    · next h =>
      subst h
      obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hx
      simp [hlt, e, view]
    · rfl
  · simp [Case.without, ← hc.slots, List.map_set]
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hc.mem y hy
    · exact hq

/-- If the checker says yes, then no choice meets the needs. -/
theorem check_sound {need : Row K} : ∀ {t : Tree K} {c : Case K}, check need t c = true → Closed need c
  | .empty, c, h => by
    simp only [check, List.any_eq_true] at h
    obtain ⟨s, hs, he⟩ := h
    exact closed_empty hs (List.isEmpty_iff.mp he)
  | .price p next, c, h => by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine sieve_sound (fun i => h.1 i (List.mem_finRange i)) fun c' e => ?_
    have h := h.2
    rw [e] at h
    exact check_sound h
  | .thin next, c, h => by
    simp only [check] at h
    exact thin_sound (check_sound h)
  | .cand k i yes no, c, h => by
    simp only [check] at h
    split at h
    · simp at h
    next s hk =>
    split at h
    · simp at h
    next p hi =>
    simp only [Bool.and_eq_true] at h
    intro picks gems hc
    have hk' := hk
    rw [← hc.slots, List.getElem?_map, Option.map_eq_some_iff] at hk'
    obtain ⟨⟨s', q⟩, hx, rfl⟩ := hk'
    rcases mem_eraseIdx hi (hc.mem _ (List.mem_of_getElem? hx)) with e | hq
    · subst e; exact wear_sound (check_sound h.1) hc hx
    · exact without_sound (check_sound h.2) hc hx hq
  | .gem i yes no, c, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    split at h
    · simp at h
    next g hi =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hy, hn⟩ := h
    intro picks gems hc hm
    have hs : c.slots = [] := List.isEmpty_iff.mp he
    have hp : picks = [] := by have := hc.slots; rw [hs] at this; simpa using this
    subst hp
    by_cases hg : g ∈ gems
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
      have room := hc.room
      have len := List.length_eraseIdx (l := gems) (i := j)
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hj
      rw [ite_eq_left hlt] at len
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at room
      rcases hy with hy | hy
      · omega
      · refine check_sound hy [] (gems.eraseIdx j) ⟨by simp [hs], by simp, by simp, fun x hx => hc.known x (List.mem_of_mem_eraseIdx hx), ?_⟩ fun k => ?_
        · simp only [List.map_nil, List.sum_nil, Nat.add_zero]; omega
        · have := hm k
          unfold reach at *
          rw [sum_eraseIdx hj] at this
          simp only [Row.add, Fin.getElem_fin, Vector.getElem_zipWith, List.map_nil, List.sum_nil] at *
          omega
    · refine hc.refute hm (check_sound hn) rfl rfl rfl (by simp [hs]) (by simp) fun x hx => ?_
      rcases mem_eraseIdx hi (hc.known x hx) with e | h
      · subst e; exact absurd hx hg
      · exact h

end BuildProof
