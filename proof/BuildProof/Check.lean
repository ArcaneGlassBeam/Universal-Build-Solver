import BuildProof.Fills
import BuildProof.Asks
/-!
# The checker

A certificate has a part for each set of rules. It gives prices for a first step over all pieces, and then a list of cases,
each with a tree that closes it. The last ones are the builds as a whole. `verify` checks it, and `verify_sound` is the
theorem all of this is for: if `verify` says yes, no allowed build beats the answer.
-/

namespace BuildProof

variable {K : Nat}

/-- What somebody else has worked out for one set of rules. None of it is trusted. -/
structure Piecework (K : Nat) where
  /-- The prices of the first step, and what the best piece of each group is worth at them. -/
  price : Row K
  top : Group → Int
  /-- How far those are above what is needed. A certificate for another question has the wrong number here, and it is
  better to notice that before going through all pieces. -/
  slack : Int
  /-- More prices for all pieces, now that the jewels are known better. -/
  filters : List (Row K)
  /-- Prices that close many cases. -/
  lanes : List (Row K)
  /-- The cases, in an order in which each only needs those before it. -/
  steps : List (Known K × Step K)

/-- An empty slot. -/
def nothing : Cand K := bare 0 .zero

/-- The slots of a build with or without an amulet and a helmet: the rank and the group of each. The accessories that are
left go up with their family, because their order does not matter. -/
def places (shields amulet helmet : Bool) : List (Nat × Group) :=
  [(0, .chest), (0, .legs)] ++ (if shields then [(0, .shield)] else []) ++ (if amulet then [(0, .amulet)] else []) ++
    (if helmet then [(0, .helmet)] else []) ++ (List.range (3 - amulet.toNat - helmet.toNat)).map fun k => (k + 1, .other)

def patterns : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

/-- The largest slack of the first step, over all patterns. -/
def firstSlack (shields : Bool) (top : Group → Int) (need : Int) : Int :=
  patterns.foldl (fun s x => max s (((places shields x.1 x.2).map fun y => top y.2).sum - need)) 0

/-- One value for each group, worked out once. -/
structure Table (β : Type) where
  chest : β
  legs : β
  shield : β
  amulet : β
  helmet : β
  other : β

def Table.of (f : Group → β) : Table β := ⟨f .chest, f .legs, f .shield, f .amulet, f .helmet, f .other⟩
def Table.get (t : Table β) : Group → β
  | .chest => t.chest | .legs => t.legs | .shield => t.shield | .amulet => t.amulet | .helmet => t.helmet | .other => t.other

theorem Table.get_of (f : Group → β) : (Table.of f).get = f := by funext g; cases g <;> rfl

/-- `picks` for all combinations that come up, worked out once. -/
abbrev PickTable (K : Nat) := List ((List Stat × Option Stat) × List (Stone K))
def pickTable (stones : List (Stone K)) (makes : List (Group × Make K)) : PickTable K :=
  let keys := makes.foldl (fun l x => if x.2.needs.isEmpty || l.contains (x.2.needs, x.2.avoid) then l else (x.2.needs, x.2.avoid) :: l) []
  keys.map fun k => (k, picks stones k.1 k.2)
def PickTable.get (t : PickTable K) (stones : List (Stone K)) (needs : List Stat) (avoid : Option Stat) : List (Stone K) :=
  match t.find? (·.1 = (needs, avoid)) with
  | some x => x.2
  | none => picks stones needs avoid

theorem PickTable.get_eq (stones : List (Stone K)) (makes : List (Group × Make K)) (needs : List Stat) (avoid : Option Stat) :
    (pickTable stones makes).get stones needs avoid = picks stones needs avoid := by
  unfold PickTable.get
  split
  · next x hx =>
    have h1 := List.mem_of_find?_eq_some hx
    have h2 := List.find?_some hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp h1
    have h2 := of_decide_eq_true h2
    dsimp only at h2 ⊢; rw [h2]
  · rfl

/-- What can go in the slots of a group: the pieces with the jewels they need, and nothing. `least`: what a slot has to be worth. -/
def candidates (S : Setup K) (table : PickTable K) (price : Row K) (socket : Int) (makes : List (Make K)) (least : Int) : List (Entry K) :=
  ((makes.flatMap fun m : Make K => m.cands (if m.needs.isEmpty then [] else table.get S.stones m.needs m.avoid) fun r n => price.worth r + socket * n < least).filter
    (!clash S.magics S.styles [] ·) ++ [nothing]).map (⟨·, []⟩)

/-- Leaves the candidates that are not too far from the best one of their group at these prices. -/
def sift (shields : Bool) (W : World K) (t : Table (List (Entry K))) (p : Row K) : Table (List (Entry K)) :=
  let socket := W.socket p
  let l := Table.of fun g => (t.get g).map fun e => (e.cand.worth p socket, e)
  let top := Table.of fun g => most (l.get g)
  let slack := firstSlack shields top.get (p.worth W.need)
  Table.of fun g => ((l.get g).filter fun x => top.get g - x.1 ≤ slack).map (·.2)

/-- Is this the case of all builds of a pattern? -/
def Known.isRoot (k : Known K) (l : List (Nat × Group)) : Bool := k.slots = l && Row.zero.atMost k.base

def verifyPart (d : Site) (a : Ask) (rules : Vector Rule K) (c : Piecework K) : Bool :=
  let need : Row K := rules.map (·.need)
  let jewels := allJewels d a
  let all := jewels.map fun x => let r := jewelRow rules x.2; (c.price.worth r, (⟨x.1, x.2, r⟩ : Stone K))
  let socket := max 0 (most all)
  let slack := firstSlack a.shields c.top (c.price.worth need)
  let even := Vector.ofFn fun s : Stat => jewels.all fun x => x.2[s] % 5 = 0
  let found := scan d a (fun s => even[s]) rules ⟨c.price, socket, c.top, slack⟩
  let makes := found.filterMap id
  let stones := (all.filter fun x => socket - x.1 ≤ slack).map (·.2)
  let S : Setup K := ⟨d, rules, stones, a.magics, a.styles⟩
  let table := pickTable stones makes
  let first := Table.of fun g => candidates S table c.price socket ((makes.filter (·.1 = g)).map (·.2)) (c.top g - slack)
  let entries := c.filters.foldl (sift a.shields (S.world need first.get)) first
  let W := S.world need entries.get
  d.imbued ≠ d.atlantean && d.gilded ≠ d.atlantean && (List.finRange K).all (fun i => 0 ≤ c.price[i]) &&
    jewels.all (fun x => jewelSmall x.2 && d.missingOrder.all fun s => 0 ≤ x.2[s]) &&
    found.all (·.isSome) && makes.all (fun x => x.2.worth c.price socket ≤ c.top x.1) &&
    0 ≤ c.top .chest && 0 ≤ c.top .legs && 0 ≤ c.top .shield && 0 ≤ c.top .other &&
    c.filters.all (fun p => (List.finRange K).all fun i => 0 ≤ p[i]) && c.lanes.all (fun p => (List.finRange K).all fun i => 0 ≤ p[i]) &&
    checkAll W (c.lanes.map W.lane).toArray (fun known => patterns.all fun x => known.any (·.isRoot (places a.shields x.1 x.2))) c.steps #[]

def ruleVector (l : List Rule) : Vector Rule l.length := ⟨l.toArray, by simp⟩

/-- A part for each set of rules. -/
def Parts : List (List Rule) → Type
  | [] => Unit
  | r :: l => Piecework r.length × Parts l

def verifyParts (d : Site) (a : Ask) : (sets : List (List Rule)) → Parts sets → Bool
  | [], _ => true
  | r :: l, (c, cs) => firstSlack a.shields c.top (c.price.worth ((ruleVector r).map (·.need))) = c.slack && verifyPart d a (ruleVector r) c && verifyParts d a l cs

structure Certificate (d : Site) (a : Ask) (top : Option Rat) where
  /-- Look at builds with more warding or insanity than the site counts by themselves, even where that isn't necessary? -/
  always : Bool
  parts : Parts (ruleSets d a top always)

/-- Checks a certificate. -/
def verify (d : Site) (a : Ask) (top : Option Rat) (c : Certificate d a top) : Bool := rulesOk d a top && verifyParts d a _ c.parts

/-! ## A build as a choice -/

/-- A candidate and what it brings with its jewels. -/
abbrev Pick (K : Nat) := Cand K × Row K
def noPick : Pick K := (nothing, .zero)

/-- Accessories in the slots with a rank. -/
def ranked : Nat → List (Pick K) → List ((Nat × Group) × Pick K)
  | _, [] => []
  | k, p :: l => ((k + 1, .other), p) :: ranked (k + 1) l

theorem ranked_cands (k : Nat) (l : List (Pick K)) : (ranked k l).map (·.2) = l := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih => simp [ranked, ih]

theorem ranked_group {k : Nat} {l : List (Pick K)} {e} (h : e ∈ ranked k l) : e.1.2 = .other ∧ k < e.1.1 ∧ e.2 ∈ l := by
  induction l generalizing k with
  | nil => simp [ranked] at h
  | cons p l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      exact ⟨this.1, by omega, by simp [this.2.2]⟩

theorem ranked_places (k : Nat) (l : List (Pick K)) : (ranked k l).map (·.1) = (List.range l.length).map fun i => (k + i + 1, .other) := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih =>
    simp only [ranked, List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun i _ => by simp; omega

theorem ranked_fit {k : Nat} {l : List (Pick K)} (h : l.Pairwise fun p q => before p.1 q.1 = true) :
    (ranked k l).Pairwise fun x y => fits x.1.1 x.2.1 y.1.1 y.2.1 := by
  induction l generalizing k with
  | nil => exact .nil
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨fun e he => ?_, ih h2⟩
    obtain ⟨-, g2, g3⟩ := ranked_group he
    have := h1 e.2 g3
    unfold fits
    split
    · rfl
    · exact this

/-- What is worn in a slot, or nothing. -/
def orNothing (cand : Worn → Pick K) : Option Worn → Pick K
  | some w => cand w
  | none => noPick

def famNumber (d : Site) (w : Worn) : Nat := (familyOf d w).getD 0

/-- The accessories that are neither amulets nor helmets, by family. -/
def sorted (d : Site) (l : List Worn) : List Worn := (l.filter (subOf d · = .plain)).mergeSort fun v w => famNumber d v ≤ famNumber d w

/-- A build as a list of candidates in the places of its pattern. -/
def entries (d : Site) (shields : Bool) (b : Build) (cand : Worn → Pick K) : List ((Nat × Group) × Pick K) :=
  let amulets := b.accessories.filter (subOf d · = .amulet)
  let helmets := b.accessories.filter (subOf d · = .helmet)
  let others := sorted d b.accessories
  [((0, .chest), orNothing cand b.chest), ((0, .legs), orNothing cand b.legs)] ++
    (if shields then [((0, .shield), orNothing cand b.shield)] else []) ++
    amulets.map (fun w => ((0, .amulet), cand w)) ++ helmets.map (fun w => ((0, .helmet), cand w)) ++
    ranked 0 (others.map cand ++ List.replicate (3 - amulets.length - helmets.length - others.length) noPick)

/-- Amulets, helmets and the rest are all accessories. -/
theorem split_sum (d : Site) (l : List Worn) (f : Worn → Int) :
    ((l.filter (subOf d · = .amulet)).map f).sum + ((l.filter (subOf d · = .helmet)).map f).sum + ((sorted d l).map f).sum = (l.map f).sum := by
  rw [show ((sorted d l).map f).sum = ((l.filter (subOf d · = .plain)).map f).sum from perm_sum ((List.mergeSort_perm _ _).map f)]
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    match h : subOf d w with
    | .plain => simp; omega
    | .amulet => simp; omega
    | .helmet => simp; omega

theorem entries_sum {d : Site} {shields : Bool} {b : Build} (hs : ∀ w ∈ b.shield, shields = true) (cand : Worn → Pick K) (f : Pick K → Int)
    (h0 : f noPick = 0) : ((entries d shields b cand).map fun e => f e.2).sum = (b.worn.map fun w => f (cand w)).sum := by
  have opt (o : Option Worn) : f (orNothing cand o) = ([o].filterMap id |>.map fun w => f (cand w)).sum := by
    cases o <;> simp [orNothing, h0]
  have zeros (n : Nat) : ((List.replicate n (noPick : Pick K)).map f).sum = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, h0]
  have acc := split_sum d b.accessories fun w => f (cand w)
  have worn : (b.worn.map fun w => f (cand w)).sum = (b.accessories.map fun w => f (cand w)).sum
      + f (orNothing cand b.chest) + f (orNothing cand b.legs) + f (orNothing cand b.shield) := by
    rw [opt, opt, opt]
    have : b.worn = b.accessories ++ [b.chest].filterMap id ++ [b.legs].filterMap id ++ [b.shield].filterMap id := by
      unfold Build.worn Build.accessories
      rw [← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append]; rfl
    rw [this]
    simp only [List.map_append, List.sum_append]
  have shield : ((if shields = true then [((0, Group.shield), orNothing cand b.shield)] else []).map fun e => f e.2).sum = f (orNothing cand b.shield) := by
    split
    · simp
    · match h : b.shield with
      | none => simp [orNothing, h0]
      | some w => exact absurd (hs w h) (by assumption)
  have others (k : Nat) (l : List (Pick K)) : ((ranked k l).map fun e => f e.2) = l.map f := by
    conv => rhs; rw [← ranked_cands k l]
    rw [List.map_map]; rfl
  rw [worn]
  unfold entries
  dsimp only
  simp only [List.map_append, List.sum_append, others, zeros, shield, List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem few {d : Site} {l : List Worn} (h : l.Pairwise (Together d)) (s : Sub) (hs : s ≠ .plain) : (l.filter (subOf d · = s)).length ≤ 1 := by
  have h := (h.sublist (List.filter_sublist (p := fun w => decide (subOf d w = s))))
  have all : ∀ w ∈ l.filter (subOf d · = s), subOf d w = s := fun w hw => by simpa using (List.mem_filter.mp hw).2
  match hl : l.filter (subOf d · = s) with
  | [] => simp
  | [_] => simp
  | v :: w :: _ =>
    rw [hl] at h all
    have := (List.pairwise_cons.mp h).1 w (by simp)
    have h1 := all v (by simp)
    have h2 := all w (by simp)
    rcases this.2 with h | h
    · exact absurd (h1.symm.trans h) hs
    · exact absurd (h1.trans h2.symm) h

theorem split_length (d : Site) (l : List Worn) :
    (l.filter (subOf d · = .amulet)).length + (l.filter (subOf d · = .helmet)).length + (sorted d l).length = l.length := by
  have := split_sum d l fun _ => 1
  simp only [sum_const] at this
  omega

theorem entries_places {d : Site} {shields : Bool} {b : Build} {cand : Worn → Pick K} (h : b.accessories.Pairwise (Together d)) :
    ∃ x ∈ patterns, (entries d shields b cand).map (·.1) = places shields x.1 x.2 := by
  have h1 := few h .amulet (by decide)
  have h2 := few h .helmet (by decide)
  have h3 := split_length d b.accessories
  have h4 : b.accessories.length ≤ 3 := List.length_filterMap_le ..
  unfold entries places
  dsimp only
  generalize b.accessories.filter (subOf d · = .amulet) = am at *
  generalize b.accessories.filter (subOf d · = .helmet) = he at *
  generalize sorted d b.accessories = others at *
  have shield : ((if shields = true then [((0, Group.shield), orNothing cand b.shield)] else []).map (·.1)) = if shields = true then [(0, .shield)] else [] := by
    split <;> rfl
  have len : (others.map cand ++ List.replicate (3 - am.length - he.length - others.length) noPick).length = 3 - am.length - he.length := by
    simp; omega
  refine ⟨(decide (am.length = 1), decide (he.length = 1)), by cases decide (am.length = 1) <;> cases decide (he.length = 1) <;> simp [patterns], ?_⟩
  simp only [List.map_append, ranked_places, shield, len, List.map_map, Function.comp_def]
  match am, he with
  | [], [] => simp
  | [], [_] => simp
  | [_], [] => simp
  | [_], [_] => simp
  | _ :: _ :: _, _ => simp at h1
  | _, _ :: _ :: _ => simp at h2

theorem entries_fit {d : Site} {shields : Bool} {b : Build} {cand : Worn → Pick K} (h : b.accessories.Pairwise (Together d))
    (family : ∀ w ∈ b.accessories, (cand w).1.family = some (famNumber d w) ∧ (familyOf d w).isSome) :
    (entries d shields b cand).Pairwise fun x y => fits x.1.1 x.2.1 y.1.1 y.2.1 := by
  have zero {x y : (Nat × Group) × Pick K} (h : x.1.1 = 0) : fits x.1.1 x.2.1 y.1.1 y.2.1 = true := by simp [fits, h]
  unfold entries
  dsimp only
  refine List.pairwise_append.mpr ⟨?_, ranked_fit ?_, fun x hx y _ => zero ?_⟩
  · refine List.pairwise_of_forall_mem_list fun x hx y _ => zero ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with (((rfl | rfl) | hx) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · rfl
    · rfl
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl
      · simp at hx
    · rfl
    · rfl
  · have mem : ∀ w ∈ sorted d b.accessories, w ∈ b.accessories := fun w hw => by
      have := (List.mergeSort_perm _ _).mem_iff.mp hw
      exact (List.mem_filter.mp this).1
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      have le : (sorted d b.accessories).Pairwise fun v w => famNumber d v ≤ famNumber d w := by
        have := List.pairwise_mergeSort (le := fun v w => decide (famNumber d v ≤ famNumber d w)) (fun a b c h1 h2 => by simp at *; omega)
          (fun a b => by simp; omega) (b.accessories.filter (subOf d · = .plain))
        exact this.imp fun h => by simpa using h
      have ne : (sorted d b.accessories).Pairwise (Together d) := by
        refine (List.Perm.pairwise_iff (fun {x y} h => ?_) (List.mergeSort_perm _ _)).mpr (h.sublist (List.filter_sublist))
        exact ⟨h.1.symm, by
          rcases h.2 with h' | h'
          · by_cases e : subOf d x = subOf d y
            · exact .inl (e ▸ h')
            · exact .inr fun e' => e e'.symm
          · exact .inr h'.symm⟩
      refine (le.and ne).imp_of_mem fun {v w} hv hw h => ?_
      have f1 := family v (mem v hv)
      have f2 := family w (mem w hw)
      unfold before
      rw [f1.1, f2.1]
      have : famNumber d v ≠ famNumber d w := fun e => h.2.1 (by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp f1.2
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp f2.2
        simp only [famNumber, hx, hy, Option.getD_some] at e
        rw [hx, hy, e])
      simp only [decide_eq_true_eq]; omega
    · refine List.pairwise_of_forall_mem_list fun x _ y hy => ?_
      rw [(List.mem_replicate.mp hy).2]; unfold before noPick nothing bare; split <;> simp_all
    · intro x _ y hy
      rw [(List.mem_replicate.mp hy).2]; unfold before noPick nothing bare; split <;> simp_all
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with (((rfl | rfl) | hx) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · rfl
    · rfl
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl
      · simp at hx
    · rfl
    · rfl

/-! ## The theorem -/

theorem slack_ge {shields : Bool} {top : Group → Int} {need : Int} : 0 ≤ firstSlack shields top need ∧
    ∀ x ∈ patterns, ((places shields x.1 x.2).map fun y => top y.2).sum - need ≤ firstSlack shields top need := by
  unfold firstSlack
  generalize patterns = l
  have key (l : List (Bool × Bool)) (s : Int) :
      s ≤ l.foldl (fun s x => max s (((places shields x.1 x.2).map fun y => top y.2).sum - need)) s ∧
      ∀ x ∈ l, ((places shields x.1 x.2).map fun y => top y.2).sum - need
        ≤ l.foldl (fun s x => max s (((places shields x.1 x.2).map fun y => top y.2).sum - need)) s := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max s (((places shields a.1 a.2).map fun y => top y.2).sum - need))
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro x (rfl | hx)
      · omega
      · exact h2 x hx
  exact key l 0

theorem value_sum (r : Rule) (l : List Worn) (f : Worn → Stat → Int) :
    r.value (fun s => (l.map fun w => f w s).sum) = (l.map fun w => r.value (f w)).sum := by
  unfold Rule.value
  induction l with
  | nil => simp; induction r.terms with
    | nil => rfl
    | cons x l ih => simp [ih]
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    induction r.terms with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, Int.mul_add] at *; omega

theorem kind_is {d : Site} {a : Ask} {kind : Kind} {w : Worn} {it : Item} (h : WornOk d a kind w) (hi : d.items[w.item]? = some it) : it.kind = kind := by
  obtain ⟨it', hi', ok⟩ := h.item
  have : some it' = some it := hi'.symm.trans hi
  cases this; exact ok.kind

theorem entries_from {d : Site} {shields : Bool} {b : Build} {cand : Worn → Pick K} {e : (Nat × Group) × Pick K} (h : e ∈ entries d shields b cand) :
    (e.2 = noPick ∧ (e.1.2 = .chest ∨ e.1.2 = .legs ∨ shields = true ∧ e.1.2 = .shield ∨ e.1.2 = .other)) ∨ ∃ w ∈ b.worn, e.2 = cand w ∧
      (e.1.2 = .chest ∧ b.chest = some w ∨ e.1.2 = .legs ∧ b.legs = some w ∨ e.1.2 = .shield ∧ b.shield = some w ∨
        w ∈ b.accessories ∧ e.1.2 = match subOf d w with | .amulet => .amulet | .helmet => .helmet | .plain => .other) := by
  have sub : ∀ w ∈ b.accessories, w ∈ b.worn := fun w hw => by
    simp only [Build.accessories, Build.worn, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    obtain ⟨o, h, e⟩ := hw
    exact ⟨o, by rcases h with h | h | h <;> simp [h], e⟩
  have slot (g : Group) (o : Option Worn) (ho : o ∈ [b.acc1, b.acc2, b.acc3, b.chest, b.legs, b.shield]) (hg : g = .chest ∧ o = b.chest ∨ g = .legs ∧ o = b.legs ∨ shields = true ∧ g = .shield ∧ o = b.shield)
      (he : e = ((0, g), orNothing cand o)) : (e.2 = noPick ∧ (e.1.2 = .chest ∨ e.1.2 = .legs ∨ shields = true ∧ e.1.2 = .shield ∨ e.1.2 = .other)) ∨ ∃ w ∈ b.worn, e.2 = cand w ∧
      (e.1.2 = .chest ∧ b.chest = some w ∨ e.1.2 = .legs ∧ b.legs = some w ∨ e.1.2 = .shield ∧ b.shield = some w ∨
        w ∈ b.accessories ∧ e.1.2 = match subOf d w with | .amulet => .amulet | .helmet => .helmet | .plain => .other) := by
    subst he
    match o with
    | none => refine .inl ⟨rfl, ?_⟩; rcases hg with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h, -⟩ <;> simp [*]
    | some w =>
      refine .inr ⟨w, List.mem_filterMap.mpr ⟨_, ho, rfl⟩, rfl, ?_⟩
      rcases hg with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, h, e⟩
      · exact .inl ⟨h, e.symm⟩
      · exact .inr (.inl ⟨h, e.symm⟩)
      · exact .inr (.inr (.inl ⟨h, e.symm⟩))
  have acc (s : Sub) (w) (hw : w ∈ b.accessories.filter (subOf d · = s)) : w ∈ b.accessories ∧ subOf d w = s := by simpa using hw
  simp only [entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
  rcases h with ((((h | h) | h) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | h
  · exact slot _ _ (by simp) (.inl ⟨rfl, rfl⟩) h
  · exact slot _ _ (by simp) (.inr (.inl ⟨rfl, rfl⟩)) h
  · split at h
    · next hs => exact slot _ _ (by simp) (.inr (.inr ⟨hs, rfl, rfl⟩)) (by simpa using h)
    · simp at h
  · obtain ⟨h1, h2⟩ := acc _ w hw
    exact .inr ⟨w, sub w h1, rfl, .inr (.inr (.inr ⟨h1, by rw [h2]⟩))⟩
  · obtain ⟨h1, h2⟩ := acc _ w hw
    exact .inr ⟨w, sub w h1, rfl, .inr (.inr (.inr ⟨h1, by rw [h2]⟩))⟩
  · obtain ⟨g1, -, g3⟩ := ranked_group h
    rcases List.mem_append.mp g3 with g3 | g3
    · obtain ⟨w, hw, e2⟩ := List.mem_map.mp g3
      obtain ⟨h1, h2⟩ := acc _ w ((List.mergeSort_perm _ _).mem_iff.mp hw)
      exact .inr ⟨w, sub w h1, e2.symm, .inr (.inr (.inr ⟨h1, by rw [h2]; exact g1⟩))⟩
    · exact .inl ⟨(List.mem_replicate.mp g3).2, by simp [g1]⟩

theorem Along.same {R : β → γ → Prop} {f : α → β} {g : α → γ} {l : List α} (h : ∀ x ∈ l, R (f x) (g x)) : Along R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem slots_le (d : Site) (cls : String) : (abilitySlots d cls).1 + (abilitySlots d cls).2 ≤ 2 := by
  unfold abilitySlots
  split
  · split
    · decide
    · split
      · decide
      · dsimp only; split <;> split <;> decide
  · decide

/-- What the first step needs to know about a piece that is worn. `p`: its candidate and what it brings. -/
structure Placed (W : World K) (S : Sound W) (price : Row K) (slack : Int) (top : Group → Int) (it : Item) (p : Pick K) : Prop where
  family : p.1.family = some it.family
  ability : p.1.ability = abilityOf it
  worth : price.worth p.2 ≤ top (groupOf it)
  near : top (groupOf it) - price.worth p.2 ≤ slack → ⟨p.1, []⟩ ∈ W.entries (groupOf it) ∧ S.holds p.1 p.2

theorem sift_keeps {W : World K} (S : Sound W) {shields : Bool} {t : Table (List (Entry K))} {p : Row K} (hp : ∀ i : Fin K, 0 ≤ p[i])
    {E : List ((Nat × Group) × Pick K)} {x : Bool × Bool} (hx : x ∈ patterns) (hpl : E.map (·.1) = places shields x.1 x.2)
    (holds : ∀ e ∈ E, S.holds e.2.1 e.2.2) (meets : ∀ i : Fin K, W.need[i] ≤ (E.map fun e => e.2.2[i]).sum)
    (h : ∀ e ∈ E, ⟨e.2.1, []⟩ ∈ t.get e.1.2) : ∀ e ∈ E, ⟨e.2.1, []⟩ ∈ (sift shields W t p).get e.1.2 := by
  intro e he
  have cover : ∀ e ∈ E, p.worth e.2.2 ≤ e.2.1.worth p (W.socket p) := fun e he => by
    obtain ⟨G, g1, g2, g3⟩ := S.covered (holds e he)
    have h1 : p.worth e.2.2 ≤ p.worth e.2.1.row + (G.map p.worth).sum := by
      rw [← worth_sum, ← worth_add]
      exact worth_mono hp fun i => by rw [Row.add_get, sum_get]; exact g3 i
    have h2 := sum_le (f := p.worth) (g := fun _ => W.socket p) fun g hg => gem_worth (p := p) (g1 g hg)
    rw [sum_const] at h2
    have : W.socket p * G.length ≤ W.socket p * e.2.1.sockets := Int.mul_le_mul_of_nonneg_left (by omega) (by unfold World.socket; omega)
    unfold Cand.worth; omega
  have total : p.worth W.need ≤ (E.map fun e => p.worth e.2.2).sum := by
    have e := worth_sum p (E.map (·.2.2))
    rw [List.map_map] at e
    have e' : (E.map fun e => p.worth e.2.2).sum = p.worth (Row.sum (E.map (·.2.2))) := e.symm
    rw [e']
    exact worth_mono hp fun i => by rw [sum_get, List.map_map]; exact meets i
  unfold sift
  simp only [Table.get_of]
  generalize htop : (fun g => most ((t.get g).map fun e => (e.cand.worth p (W.socket p), e))) = top
  have best : ∀ e ∈ E, e.2.1.worth p (W.socket p) ≤ top e.1.2 := fun e he => by
    rw [← htop]
    exact le_most (List.mem_map_of_mem (f := fun e : Entry K => (e.cand.worth p (W.socket p), e)) (h e he))
  have slackAll := (slack_ge (shields := shields) (top := top) (need := p.worth W.need)).2 x hx
  rw [← hpl, List.map_map] at slackAll
  have h1 := gap_le (f := fun e : (Nat × Group) × Pick K => e.2.1.worth p (W.socket p)) (g := fun e => top e.1.2) best he
  have h2 := sum_le cover
  simp only [Function.comp_def] at slackAll
  refine List.mem_map.mpr ⟨(e.2.1.worth p (W.socket p), ⟨e.2.1, []⟩), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, h e he, rfl⟩, ?_⟩, rfl⟩
  have e1 := congrFun htop e.1.2
  dsimp only at e1 ⊢
  rw [e1]
  simp only [decide_eq_true_eq]
  omega

/-- What one accepted part shows: an allowed build misses one of its rules. -/
theorem verifyPart_sound {d : Site} {a : Ask} {rules : Vector Rule K} {c : Piecework K}
    (hs : firstSlack a.shields c.top (c.price.worth (rules.map (·.need))) = c.slack) (h : verifyPart d a rules c = true) {b : Build} (legal : Legal d a b) :
    (∀ w ∈ b.worn, ∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
    ¬ ∀ i : Fin K, rules[i].need ≤ (b.worn.map fun w => (slotRow d rules w)[i]).sum := by
  unfold verifyPart at h
  dsimp only at h
  generalize hneed : rules.map (·.need) = need at *
  generalize hall : ((allJewels d a).map fun x => (c.price.worth (jewelRow rules x.2), (⟨x.1, x.2, jewelRow rules x.2⟩ : Stone K))) = all at h
  generalize hso : max 0 (most all) = socket at h
  rw [hs] at h
  have hev : (fun s : Stat => (Vector.ofFn fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0))[s]) = fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0) := by
    funext s; simp
  rw [hev] at h
  generalize heven : (fun s : Stat => (allJewels d a).all fun x => decide (x.2[s] % 5 = 0)) = even at h
  generalize hfound : scan d a even rules ⟨c.price, socket, c.top, c.slack⟩ = found at h
  generalize hst : (all.filter fun x => socket - x.1 ≤ c.slack).map (·.2) = stones at h
  generalize hS : (⟨d, rules, stones, a.magics, a.styles⟩ : Setup K) = S at h
  have hstones : S.stones = stones := by rw [← hS]
  generalize hfirst : (Table.of fun g => candidates S (pickTable stones (found.filterMap id)) c.price socket (((found.filterMap id).filter (·.1 = g)).map (·.2)) (c.top g - c.slack)) = first at h
  generalize hlast : c.filters.foldl (sift a.shields (S.world need first.get)) first = last at h
  have hkept : (fun g => candidates S (pickTable stones (found.filterMap id)) c.price socket (((found.filterMap id).filter (·.1 = g)).map (·.2)) (c.top g - c.slack)) = first.get := by
    rw [← hfirst, Table.get_of]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, t1⟩, t2⟩, t3⟩, t4⟩, hf⟩, h7⟩, h8⟩ := h
  have hp : ∀ i : Fin K, 0 ≤ c.price[i] := fun i => h3 i (List.mem_finRange i)
  -- the jewels
  have stone (j : Jewel) (hj : JewelOk d a j) : (c.price.worth (jewelRow rules (.ofFn (jewelTenths d j))), (⟨j, .ofFn (jewelTenths d j), jewelRow rules (.ofFn (jewelTenths d j))⟩ : Stone K)) ∈ all := by
    rw [← hall]
    exact List.mem_map.mpr ⟨_, jewel_there hj, rfl⟩
  have small : ∀ j, JewelOk d a j → ∀ s, (-4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096) ∧ (even s = true → jewelTenths d j s % 5 = 0) ∧
      (s ∈ d.missingOrder → 0 ≤ jewelTenths d j s) := fun j hj s => by
    have there := jewel_there hj
    obtain ⟨h9, h10⟩ := h4 _ there
    refine ⟨jewelSmall_spec h9 s, fun e => ?_, fun hs => by simpa using h10 s hs⟩
    rw [← heven] at e
    simpa using List.all_eq_true.mp e _ there
  have right : S.Right := by
    intro x hx
    rw [hstones, ← hst] at hx
    rw [← hS]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy := (List.mem_filter.mp hy).1
    rw [← hall] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ⟨jewel_eq hz, rfl⟩
  let snd := S.sound right need first.get
  have least : ∀ x ∈ all, x.1 ≤ socket := fun x hx => by have := le_most hx; omega
  have s0 : 0 ≤ socket := by omega
  obtain ⟨kit, hkit⟩ := legal.kit
  have lens := slots_le d (classOf d kit.points)
  have able (w) (hw : w ∈ b.worn) (it) (hi : d.items[w.item]? = some it) : ∀ n ∈ abilityOf it, Able kit.magics kit.styles n := by
    intro n hn
    obtain ⟨⟨s1, s2, s3, s4⟩, -⟩ := hkit.suits w hw it hi
    unfold abilityOf at hn
    dsimp only at hn
    split at hn
    · simp at hn
    · simp only [Option.mem_def, Option.some.injEq] at hn
      subst hn
      exact ⟨fun h => s1 (by simp at h; exact h.1) (by simp at h; exact h.2), s2, fun h => s3 (by simp at h; exact h.1) (by simp at h; exact h.2), s4⟩
  have agree (l : List (Cand K)) (hl : ∀ p ∈ l, p.ability = none ∨ ∃ w ∈ b.worn, ∃ it, d.items[w.item]? = some it ∧ p.ability = abilityOf it) : Agree a.magics a.styles l :=
    ⟨kit.magics, kit.styles, by have := hkit.magics; have := hkit.styles; omega, hkit.ownMagics, hkit.ownStyles, fun p hp n hn => by
      rcases hl p hp with h | ⟨w, hw, it, hi, h⟩
      · rw [h] at hn; exact absurd hn (by simp)
      · rw [h] at hn; exact able w hw it hi n hn⟩
  -- a candidate for every piece of the build
  have cands : ∀ w, ∃ q : Cand K, (w ∈ b.worn ∧ ∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true)) →
      (∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
      ∃ it, d.items[w.item]? = some it ∧ Placed _ snd c.price c.slack c.top it (q, slotRow d rules w) := fun w => by
    by_cases hw : w ∈ b.worn ∧ ∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true)
    case neg => exact ⟨nothing, fun h => absurd h hw⟩
    obtain ⟨hb, kind, hw, shield⟩ := hw
    obtain ⟨it, m, hi, -, cover, there⟩ := scan_spec (rules := rules) (even := even) (first := ⟨c.price, socket, c.top, c.slack⟩) hp h1 h2
      (fun hn => by rw [hfound] at hn; simpa using h5 _ hn) small hw shield
    rw [hfound] at there
    let l : List (Stone K) := w.jewels.map fun j => ⟨j, .ofFn (jewelTenths d j), jewelRow rules (.ofFn (jewelTenths d j))⟩
    have hrow (i : Fin K) : (slotRow d rules w)[i] ≤ m.row[i] + (l.map (·.row[i])).sum := by
      have := cover.rows i
      simpa [l, List.map_map, Function.comp_def] using this
    have le (x) (hx : x ∈ l) : c.price.worth x.row ≤ socket := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact least _ (stone j (hw.jewels j hj))
    have worthRow {row : Row K} {k : List (Stone K)} (hk : ∀ i : Fin K, (slotRow d rules w)[i] ≤ row[i] + (k.map (·.row[i])).sum) :
        c.price.worth (slotRow d rules w) ≤ c.price.worth row + (k.map fun x => c.price.worth x.row).sum := by
      have e := worth_sum c.price (k.map (·.row))
      rw [List.map_map] at e
      have e' : (k.map fun x => c.price.worth x.row).sum = c.price.worth (Row.sum (k.map (·.row))) := e.symm
      rw [e', ← worth_add]
      refine worth_mono hp fun i => ?_
      rw [Row.add_get, sum_get, List.map_map]; exact hk i
    have h9 := worthRow hrow
    have h10 := sum_le le
    rw [sum_const] at h10
    have len : l.length ≤ m.sockets := by simpa [l] using cover.sockets
    have h11 : socket * l.length ≤ socket * m.sockets := Int.mul_le_mul_of_nonneg_left (by omega) s0
    have hworth : c.price.worth (slotRow d rules w) ≤ m.worth c.price socket := by unfold Make.worth; omega
    by_cases near : c.top (groupOf it) - c.slack ≤ m.worth c.price socket ∧ c.top (groupOf it) - c.price.worth (slotRow d rules w) ≤ c.slack
    case neg =>
      refine ⟨⟨some it.family, abilityOf it, 0, .zero, none⟩, fun _ => ⟨cover.size, it, hi, rfl, rfl, ?_, fun h => ?_⟩⟩
      · have slack0 := (slack_ge (shields := a.shields) (top := c.top) (need := c.price.worth need)).1
        dsimp only
        by_cases h : c.top (groupOf it) - c.slack ≤ m.worth c.price socket
        · have := h6 (groupOf it, m) (List.mem_filterMap.mpr ⟨_, there h, rfl⟩)
          dsimp only at this; omega
        · omega
      · dsimp only at h; exact absurd ⟨by omega, h⟩ near
    obtain ⟨near1, near2⟩ := near
    have found_ : (groupOf it, m) ∈ found.filterMap id := List.mem_filterMap.mpr ⟨_, there near1, rfl⟩
    have htop := h6 _ found_
    dsimp only at htop
    have inside : ∀ x ∈ l, x ∈ S.stones ∧ x.lacks m.avoid = true := fun x hx => by
      have gap := gap_le (f := fun x : Stone K => c.price.worth x.row) (g := fun _ => socket) le hx
      rw [sum_const] at gap
      unfold Make.worth at htop
      have hx' := hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      refine ⟨?_, ?_⟩
      · rw [hstones, ← hst]
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨stone j (hw.jewels j hj), by simp only [decide_eq_true_eq]; dsimp only at gap; omega⟩, rfl⟩
      · unfold Stone.lacks
        match ha : m.avoid with
        | none => rfl
        | some s => simpa using cover.asks.2 s ha _ (List.mem_map_of_mem hj)
    have fit : Fits S.stones m.avoid (slotRow d rules w) m.row m.sockets l := ⟨inside, len, hrow⟩
    obtain ⟨q, q1, q2, q3, q4, k, q5⟩ := cands_spec (far := fun r n => decide (c.price.worth r + socket * n < c.top (groupOf it) - c.slack))
      (fun row n hf k hk => by
        have hf := of_decide_eq_true hf
        have h12 := worthRow hk.2.2
        have h13 := sum_le (l := k) (f := fun x => c.price.worth x.row) (g := fun _ => socket) fun x hx => by
          have := (hk.1 x hx).1
          rw [hstones, ← hst] at this
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
          have hy := (List.mem_filter.mp hy).1
          have hy' := hy
          rw [← hall] at hy'
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy'
          exact least _ hy
        rw [sum_const] at h13
        have h14 : socket * k.length ≤ socket * n := Int.mul_le_mul_of_nonneg_left (by have := hk.2.1; omega) s0
        omega) fit fun s hs => by
        obtain ⟨k, hk, h0⟩ := cover.asks.1 s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        exact ⟨_, List.mem_map_of_mem hj, by simpa using h0⟩
    have holds : S.Holds q (slotRow d rules w) := by
      unfold Setup.Holds
      rw [q4]
      refine ⟨l, ?_, fit, k, q5⟩
      have : l.map (·.jewel) = w.jewels := by simp [l, List.map_map, Function.comp_def]
      rw [this, ← hS]; exact cover.same.symm
    refine ⟨q, fun _ => ⟨cover.size, it, hi, by rw [q2, cover.family], by rw [q3, cover.ability], by dsimp only; omega, fun _ => ⟨?_, holds⟩⟩⟩
    show _ ∈ first.get (groupOf it)
    rw [← hkept]
    refine List.mem_map.mpr ⟨q, List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨m, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨found_, by simp⟩, rfl⟩, ?_⟩, ?_⟩), rfl⟩
    · rw [hstones, PickTable.get_eq, ← hstones]
      have : m.cands (if m.needs.isEmpty then [] else picks S.stones m.needs m.avoid) (fun r n => decide (c.price.worth r + socket * n < c.top (groupOf it) - c.slack)) =
          m.cands (picks S.stones m.needs m.avoid) fun r n => decide (c.price.worth r + socket * n < c.top (groupOf it) - c.slack) := by
        unfold Make.cands
        match m.needs with
        | [] => rfl
        | _ :: _ => rfl
      rw [this]; exact q1
    · match hc : clash S.magics S.styles [] q with
      | false => rfl
      | true =>
        refine absurd ?_ (clash_spec hc)
        rw [← hS]
        exact agree [q] fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact .inr ⟨w, hb, it, hi, by rw [q3, cover.ability]⟩
  obtain ⟨cand, hcand⟩ := Classical.axiomOfChoice cands
  have accOk : ∀ w ∈ b.accessories, WornOk d a .accessory w := fun w hw => by
    simp only [Build.accessories, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hw
    obtain ⟨o, rfl | rfl | rfl, hw⟩ := hw
    · exact legal.acc1 w hw
    · exact legal.acc2 w hw
    · exact legal.acc3 w hw
  have wornOk : ∀ w ∈ b.worn, ∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true) := fun w hw => by
    simp only [Build.worn, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hw
    obtain ⟨o, rfl | rfl | rfl | rfl | rfl | rfl, hw⟩ := hw
    · exact ⟨_, legal.acc1 w hw, by simp⟩
    · exact ⟨_, legal.acc2 w hw, by simp⟩
    · exact ⟨_, legal.acc3 w hw, by simp⟩
    · exact ⟨_, legal.chest w hw, by simp⟩
    · exact ⟨_, legal.legs w hw, by simp⟩
    · exact ⟨_, (legal.shield w hw).1, fun _ => (legal.shield w hw).2⟩
  have good := fun w hw => hcand w ⟨hw, wornOk w hw⟩
  refine ⟨fun w hw => (good w hw).1, fun meets => ?_⟩
  -- the build as a choice
  let pick (w : Worn) : Pick K := (cand w, slotRow d rules w)
  have shield : ∀ w ∈ b.shield, a.shields = true := fun w hw => (legal.shield w hw).2
  obtain ⟨x, hx, hpl⟩ := entries_places (shields := a.shields) (cand := pick) legal.together
  have accSub : ∀ w ∈ b.accessories, w ∈ b.worn := fun w hw => by
    simp only [Build.accessories, Build.worn, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    obtain ⟨o, h, e⟩ := hw
    exact ⟨o, by rcases h with h | h | h <;> simp [h], e⟩
  have fit := entries_fit (shields := a.shields) (cand := pick) legal.together fun w hw => by
    obtain ⟨-, it, hi, hg⟩ := good w (accSub w hw)
    exact ⟨by simp only [pick, famNumber, familyOf, hi, Option.map_some, Option.getD_some]; exact hg.family, by simp [familyOf, hi]⟩
  -- every candidate is where it belongs
  have place : ∀ e ∈ entries d a.shields b pick, c.price.worth e.2.2 ≤ c.top e.1.2 ∧
      (c.top e.1.2 - c.price.worth e.2.2 ≤ c.slack → ⟨e.2.1, []⟩ ∈ first.get e.1.2 ∧ S.Holds e.2.1 e.2.2) := by
    intro e he
    rcases entries_from he with ⟨h9, hg⟩ | ⟨w, hw, h9, hg⟩
    · rw [h9]
      have : 0 ≤ c.top e.1.2 := by rcases hg with h | h | ⟨-, h⟩ | h <;> rw [h] <;> assumption
      refine ⟨by simp only [noPick, worth_zero]; exact this, fun _ => ⟨?_, rfl⟩⟩
      rw [← hkept]
      exact List.mem_map.mpr ⟨nothing, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · obtain ⟨-, it, hi, hgood⟩ := good w hw
      have hgroup : groupOf it = e.1.2 := by
        rcases hg with ⟨h, o⟩ | ⟨h, o⟩ | ⟨h, o⟩ | ⟨h, o⟩
        · rw [h]; simp [groupOf, kind_is (legal.chest w o) hi]
        · rw [h]; simp [groupOf, kind_is (legal.legs w o) hi]
        · rw [h]; simp [groupOf, kind_is (legal.shield w o).1 hi]
        · rw [o]
          have := kind_is (accOk w h) hi
          simp only [subOf, hi, Option.map_some, Option.getD_some, groupOf, this]
          cases it.sub <;> rfl
      rw [h9, ← hgroup]
      exact ⟨hgood.worth, hgood.near⟩
  have rows (i : Fin K) : ((entries d a.shields b pick).map fun e => e.2.2[i]).sum = (b.worn.map fun w => (slotRow d rules w)[i]).sum :=
    entries_sum (d := d) shield pick (fun p => p.2[i]) (Row.zero_get i)
  have need_le (i : Fin K) : need[i] ≤ ((entries d a.shields b pick).map fun e => e.2.2[i]).sum := by
    rw [rows, ← hneed]; have := meets i; simpa using this
  -- it is worth enough, so no piece falls short by more than the slack
  have total : c.price.worth need ≤ ((entries d a.shields b pick).map fun e => c.price.worth e.2.2).sum := by
    have e := worth_sum c.price ((entries d a.shields b pick).map (·.2.2))
    rw [List.map_map] at e
    have e' : ((entries d a.shields b pick).map fun e => c.price.worth e.2.2).sum = c.price.worth (Row.sum ((entries d a.shields b pick).map (·.2.2))) := e.symm
    rw [e']
    refine worth_mono hp fun i => ?_
    rw [sum_get, List.map_map]; exact need_le i
  have slackAll := (slack_ge (shields := a.shields) (top := c.top) (need := c.price.worth need)).2 x hx
  rw [hs, ← hpl, List.map_map] at slackAll
  have near (e) (he : e ∈ entries d a.shields b pick) : ⟨e.2.1, []⟩ ∈ first.get e.1.2 ∧ S.Holds e.2.1 e.2.2 := by
    refine (place e he).2 ?_
    have := gap_le (f := fun e : (Nat × Group) × Pick K => c.price.worth e.2.2) (g := fun e => c.top e.1.2) (fun e he => (place e he).1) he
    simp only [Function.comp_def] at slackAll
    omega
  -- nor at the other prices
  have near2 : ∀ e ∈ entries d a.shields b pick, ⟨e.2.1, []⟩ ∈ last.get e.1.2 := by
    rw [← hlast]
    have key (l : List (Row K)) (hl : ∀ p ∈ l, ∀ i : Fin K, 0 ≤ p[i]) (t : Table (List (Entry K))) (ht : ∀ e ∈ entries d a.shields b pick, ⟨e.2.1, []⟩ ∈ t.get e.1.2) :
        ∀ e ∈ entries d a.shields b pick, ⟨e.2.1, []⟩ ∈ (l.foldl (sift a.shields (S.world need first.get)) t).get e.1.2 := by
      induction l generalizing t with
      | nil => exact ht
      | cons p l ih => exact ih (fun q hq => hl q (by simp [hq])) _ (sift_keeps snd (hl p (by simp)) hx hpl (fun e he => (near e he).2) need_le ht)
    exact key _ (fun p hp' i => hf p hp' i (List.mem_finRange i)) _ fun e he => (near e he).1
  obtain ⟨known, closed, roots⟩ := checkAll_sound (S.sound right need last.get) (fun l hl => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hl)
    exact ⟨fun i => h7 p hp' i (List.mem_finRange i), rfl⟩) (fun k hk => absurd hk (by simp)) h8
  have roots := List.all_eq_true.mp roots x hx
  obtain ⟨k, hk, root⟩ := Array.any_eq_true'.mp roots
  simp only [Known.isRoot, Bool.and_eq_true, decide_eq_true_eq] at root
  obtain ⟨r1, r2⟩ := root
  refine closed k hk ((entries d a.shields b pick).map fun e => ⟨e.1.1, e.1.2, ⟨e.2.1, []⟩, e.2.2⟩) [] []
    ⟨?_, ?_, ?_, ?_, rfl, by simp, by simp, by simp, ?_, by simp [Known.start], fun i => ?_⟩
  · simp only [Known.start, r1, ← hpl, List.map_map]
    exact Along.same fun e he => ⟨rfl, rfl, near2 e he, by simp [Over]⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact near2 e he
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact (near e he).2
  · rw [List.pairwise_map]; exact fit
  · show Agree S.magics S.styles _
    rw [← hS]
    refine agree _ fun p hp => ?_
    simp only [Known.start, List.append_nil, List.map_map, List.mem_map, Function.comp_apply] at hp
    obtain ⟨e, he, rfl⟩ := hp
    rcases entries_from he with ⟨h9, -⟩ | ⟨w, hw, h9, -⟩
    · rw [h9]; exact .inl rfl
    · obtain ⟨-, it, hi, hg⟩ := good w hw
      rw [h9]; exact .inr ⟨w, hw, it, hi, hg.ability⟩
  · have := need_le i
    have := atMost_iff.mp r2 i
    rw [Row.zero_get] at this
    simp only [Known.start, List.map_nil, List.sum_nil, List.map_map, Function.comp_def]
    show need[i] + 0 ≤ _
    omega

theorem verifyParts_sound {d : Site} {a : Ask} {b : Build} (legal : Legal d a b) : ∀ {sets : List (List Rule)} {c : Parts sets}, verifyParts d a sets c = true →
    (sets ≠ [] → ∀ w ∈ b.worn, ∀ s, -262144 ≤ slotTenths d w d.spiritMax s ∧ slotTenths d w d.spiritMax s ≤ 262144) ∧
    ∀ rs ∈ sets, ¬ ∀ r ∈ rs, r.need ≤ (b.worn.map fun w => r.value (slotTenths d w d.spiritMax) + r.count w.item).sum
  | [], _, _ => ⟨by simp, by simp⟩
  | r :: l, (c, cs), h => by
    simp only [verifyParts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨s1, s2⟩ := verifyPart_sound h1 h2 legal
    refine ⟨fun _ => s1, fun rs hrs => ?_⟩
    rcases List.mem_cons.mp hrs with rfl | hrs
    · intro all
      refine s2 fun i => ?_
      have := all (rs[i.val]) (List.getElem_mem _)
      simpa [slotRow, ruleVector] using this
    · exact (verifyParts_sound legal h3).2 rs hrs

/-- **The theorem.** If the checker accepts a certificate, then no allowed build has a goal above `top`. Without a number:
there is no allowed build. -/
theorem verify_sound {d : Site} {a : Ask} {top : Option Rat} {c : Certificate d a top} (h : verify d a top c = true) {b : Build}
    (legal : Legal d a b) (more : ∀ v ∈ top, v < goalOf d a b) : False := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨sizes, none_⟩ := verifyParts_sound legal h.2
  have sizes := sizes (ruleSets_some d a top c.always)
  -- the total is the sum of the slots
  have raw : ∀ s, b.rawTenths d d.spiritMax s = (b.worn.map fun w => slotTenths d w d.spiritMax s).sum := fun s => by
    have := raw_eq (ts := b.worn.map fun w => slotTenths d w d.spiritMax s) (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      exact sizes w hw s) (by rw [List.length_map]; exact List.length_filterMap_le ..)
    rw [List.map_map] at this
    exact this
  obtain ⟨rs, h1, h2⟩ := rules_hold h.1 legal more raw
  refine none_ rs h1 fun r hr => ?_
  have := h2 r hr
  unfold Rule.Met at this
  rw [show b.rawTenths d d.spiritMax = _ from funext raw, value_sum, List.map_map] at this
  rw [sum_add]; exact this

end BuildProof
