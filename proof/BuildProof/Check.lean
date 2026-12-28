import BuildProof.Jewels
import BuildProof.Asks
/-!
# The checker

A certificate gives prices for a first step over all pieces, and a tree of cases for what that step leaves. `verify`
checks it, and `verify_sound` is the theorem all of this is for: if `verify` says yes, no allowed build beats the answer.
-/

namespace BuildProof

variable {K : Nat}

/-- What somebody else has worked out. None of it is trusted. -/
structure Certificate (K : Nat) where
  /-- The prices of the first step, and what the best piece of each group is worth at them. -/
  price : Row K
  top : Group → Int
  /-- How far those are above what is needed. A certificate for another question has the wrong number here, and it is
  better to notice that before going through all pieces. -/
  slack : Int
  /-- The cases, for builds with and without an amulet and with and without a helmet. -/
  trees : Bool → Bool → Tree K

/-- An empty slot. -/
def nothing : Cand K := ⟨none, 0, .zero⟩

/-- The slots of a build with or without an amulet and a helmet: the rank and the group of each. The accessories that are
left go up with their family, because their order does not matter. -/
def places (shields amulet helmet : Bool) : List (Nat × Group) :=
  [(0, .chest), (0, .legs)] ++ (if shields then [(0, .shield)] else []) ++ (if amulet then [(0, .amulet)] else []) ++
    (if helmet then [(0, .helmet)] else []) ++ (List.range (3 - amulet.toNat - helmet.toNat)).map fun k => (k + 1, .other)

def startCase (kept : Group → List (Cand K)) (gems : List (Row K)) (places : List (Nat × Group)) : Case K :=
  ⟨.zero, 0, places.map fun x => ⟨x.1, kept x.2⟩, gems⟩

def patterns : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

/-- The largest slack of the first step, over all patterns. -/
def firstSlack (shields : Bool) (top : Group → Int) (need : Int) : Int :=
  patterns.foldl (fun s x => max s (((places shields x.1 x.2).map fun y => top y.2).sum - need)) 0

def verifyWith (d : Site) (a : Ask) (rules : Vector Rule K) (c : Certificate K) : Bool :=
  let need : Row K := rules.map (·.need)
  let jewels := allJewels d a
  let gems := jewels.map fun k => let r := jewelRow rules k; (c.price.worth r, r)
  let socket := max 0 (most gems)
  let slack := firstSlack a.shields c.top (c.price.worth need)
  let found := scan d a rules ⟨c.price, socket, c.top, slack⟩
  let pieces := found.filterMap id
  let kept (g : Group) := (pieces.filter (·.1 = g)).map (·.2) ++ [nothing]
  let gems := (gems.filter fun x => socket - x.1 ≤ slack).map (·.2)
  d.imbued ≠ d.atlantean && d.gilded ≠ d.atlantean && (List.finRange K).all (fun i => 0 ≤ c.price[i]) && jewels.all jewelSmall &&
    found.all (·.isSome) && pieces.all (fun x => x.2.worth c.price socket ≤ c.top x.1) &&
    0 ≤ c.top .chest && 0 ≤ c.top .legs && 0 ≤ c.top .shield && 0 ≤ c.top .other &&
    patterns.all fun x => check need (c.trees x.1 x.2) (startCase kept gems (places a.shields x.1 x.2))

def allRules (d : Site) (a : Ask) (best : Rat) : Vector Rule (rulesOf d a best).length := ⟨(rulesOf d a best).toArray, by simp⟩

/-- Checks a certificate. -/
def verify (d : Site) (a : Ask) (best : Rat) (c : Certificate (rulesOf d a best).length) : Bool :=
  rulesOk d a best && firstSlack a.shields c.top (c.price.worth ((allRules d a best).map (·.need))) = c.slack && verifyWith d a (allRules d a best) c

/-! ## A build as a choice -/

theorem worth_nothing (price : Row K) (socket : Int) : (nothing : Cand K).worth price socket = 0 := by
  simp [nothing, Cand.worth, worth_zero]

/-- The first step, for a single build that is given as the candidates and gems it uses. -/
theorem build_closed {need price : Row K} {kept : Group → List (Cand K)} {top : Group → Int} {gems gems' : List (Row K)} {socket slack : Int}
    (hp : ∀ i : Fin K, 0 ≤ price[i]) (h0 : 0 ≤ socket) (entries : List ((Nat × Group) × Cand K))
    (hg : ∀ g ∈ gems, price.worth g ≤ socket ∧ (socket - price.worth g ≤ slack → g ∈ gems'))
    (he : ∀ e ∈ entries, e.2.worth price socket ≤ top e.1.2 ∧ (top e.1.2 - e.2.worth price socket ≤ slack → e.2 ∈ kept e.1.2))
    (fit : entries.Pairwise fun x y => fits x.1.1 x.2 y.1.1 y.2) (room : gems.length ≤ (entries.map (·.2.sockets)).sum)
    (hs : ((entries.map (·.1)).map fun x => top x.2).sum - price.worth need ≤ slack)
    (closed : Closed need (startCase kept gems' (entries.map (·.1))))
    (meets : ∀ i : Fin K, need[i] ≤ (entries.map (·.2.row[i])).sum + (gems.map (·[i])).sum) : False := by
  let c : Case K := ⟨.zero, 0, entries.map fun e => ⟨e.1.1, [e.2]⟩, gems⟩
  have hc : Closed need c := by
    refine narrow_sound hp (entries.map fun e => (⟨e.1.1, [e.2]⟩, top e.1.2, kept e.1.2)) (by simp [c, Function.comp_def]) h0 (fun g h => (hg g h).1)
      ?_ ?_ (fun g h => (hg g h).2) ?_ fun _ => ?_
    · intro x hx p hq
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact (he e h).1
    · simp only [c, worth_zero, List.map_map, Function.comp_def] at hs ⊢
      simpa using hs
    · intro x hx p hq
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact (he e h).2
    · simpa [startCase, c, Function.comp_def] using closed
  refine hc (entries.map fun e => (⟨e.1.1, [e.2]⟩, e.2)) gems ⟨by simp [c, Function.comp_def], ?_, ?_, fun _ h => h, ?_⟩ fun i => ?_
  · intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    simp
  · rw [List.pairwise_map]; exact fit
  · simpa [c, Function.comp_def] using room
  · have := meets i
    simp only [reach, c, List.map_map, Function.comp_def, Row.zero, Fin.getElem_fin, Vector.getElem_replicate] at this ⊢
    omega

/-- Accessories in the slots with a rank. -/
def ranked : Nat → List (Cand K) → List ((Nat × Group) × Cand K)
  | _, [] => []
  | k, p :: l => ((k + 1, .other), p) :: ranked (k + 1) l

theorem ranked_cands (k : Nat) (l : List (Cand K)) : (ranked k l).map (·.2) = l := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih => simp [ranked, ih]

theorem ranked_group {k : Nat} {l : List (Cand K)} {e} (h : e ∈ ranked k l) : e.1.2 = .other ∧ k < e.1.1 ∧ e.2 ∈ l := by
  induction l generalizing k with
  | nil => simp [ranked] at h
  | cons p l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      exact ⟨this.1, by omega, by simp [this.2.2]⟩

theorem ranked_places (k : Nat) (l : List (Cand K)) : (ranked k l).map (·.1) = (List.range l.length).map fun i => (k + i + 1, .other) := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih =>
    simp only [ranked, List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun i _ => by simp; omega

theorem ranked_fit {k : Nat} {l : List (Cand K)} (h : l.Pairwise fun p q => before p q = true) :
    (ranked k l).Pairwise fun x y => fits x.1.1 x.2 y.1.1 y.2 := by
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
def orNothing (cand : Worn → Cand K) : Option Worn → Cand K
  | some w => cand w
  | none => nothing

def famNumber (d : Site) (w : Worn) : Nat := (familyOf d w).getD 0

/-- The accessories that are neither amulets nor helmets, by family. -/
def sorted (d : Site) (l : List Worn) : List Worn := (l.filter (subOf d · = .plain)).mergeSort fun v w => famNumber d v ≤ famNumber d w

/-- A build as a list of candidates in the places of its pattern. -/
def entries (d : Site) (shields : Bool) (b : Build) (cand : Worn → Cand K) : List ((Nat × Group) × Cand K) :=
  let amulets := b.accessories.filter (subOf d · = .amulet)
  let helmets := b.accessories.filter (subOf d · = .helmet)
  let others := sorted d b.accessories
  [((0, .chest), orNothing cand b.chest), ((0, .legs), orNothing cand b.legs)] ++
    (if shields then [((0, .shield), orNothing cand b.shield)] else []) ++
    amulets.map (fun w => ((0, .amulet), cand w)) ++ helmets.map (fun w => ((0, .helmet), cand w)) ++
    ranked 0 (others.map cand ++ List.replicate (3 - amulets.length - helmets.length - others.length) nothing)

theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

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

theorem entries_sum {d : Site} {shields : Bool} {b : Build} (hs : ∀ w ∈ b.shield, shields = true) (cand : Worn → Cand K) (f : Cand K → Int)
    (h0 : f nothing = 0) : ((entries d shields b cand).map fun e => f e.2).sum = (b.worn.map fun w => f (cand w)).sum := by
  have opt (o : Option Worn) : f (orNothing cand o) = ([o].filterMap id |>.map fun w => f (cand w)).sum := by
    cases o <;> simp [orNothing, h0]
  have zeros (n : Nat) : ((List.replicate n (nothing : Cand K)).map f).sum = 0 := by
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
  have others (k : Nat) (l : List (Cand K)) : ((ranked k l).map fun e => f e.2) = l.map f := by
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

theorem entries_places {d : Site} {shields : Bool} {b : Build} {cand : Worn → Cand K} (h : b.accessories.Pairwise (Together d)) :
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
  have len : (others.map cand ++ List.replicate (3 - am.length - he.length - others.length) nothing).length = 3 - am.length - he.length := by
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

theorem entries_fit {d : Site} {shields : Bool} {b : Build} {cand : Worn → Cand K} (h : b.accessories.Pairwise (Together d))
    (family : ∀ w ∈ b.accessories, (cand w).family = some (famNumber d w) ∧ (familyOf d w).isSome) :
    (entries d shields b cand).Pairwise fun x y => fits x.1.1 x.2 y.1.1 y.2 := by
  have zero {x y : (Nat × Group) × Cand K} (h : x.1.1 = 0) : fits x.1.1 x.2 y.1.1 y.2 = true := by simp [fits, h]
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
      rw [(List.mem_replicate.mp hy).2]; unfold before nothing; split <;> simp_all
    · intro x _ y hy
      rw [(List.mem_replicate.mp hy).2]; unfold before nothing; split <;> simp_all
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

theorem flat_sum (l : List Worn) (f : Worn → List (Row K)) (g : Row K → Int) :
    ((l.flatMap f).map g).sum = (l.map fun w => ((f w).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem cast_sum (l : List α) (f : α → Nat) : (((l.map f).sum : Nat) : Int) = (l.map fun x => (f x : Int)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega

theorem sum_add (l : List α) (f g : α → Int) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem kind_is {d : Site} {a : Ask} {kind : Kind} {w : Worn} {it : Item} (h : WornOk d a kind w) (hi : d.items[w.item]? = some it) : it.kind = kind := by
  obtain ⟨it', hi', ok⟩ := h.item
  have : some it' = some it := hi'.symm.trans hi
  cases this; exact ok.kind

/-- `p` stands for `w`, and the first step knows what to do with it. -/
structure Good (d : Site) (rules : Vector Rule K) (price : Row K) (socket slack : Int) (top : Group → Int) (kept : Group → List (Cand K))
    (w : Worn) (it : Item) (p : Cand K) : Prop where
  item : d.items[w.item]? = some it
  covers : Covers d rules w it p
  worth : p.worth price socket ≤ top (groupOf it)
  kept : top (groupOf it) - p.worth price socket ≤ slack → p ∈ kept (groupOf it)

/-- **The theorem.** If the checker accepts a certificate, then no allowed build has a goal above `best`. -/
theorem verify_sound {d : Site} {a : Ask} {best : Rat} {c : Certificate (rulesOf d a best).length} (h : verify d a best c = true) :
    NothingBeats d a best := by
  intro b legal
  refine Rat.not_lt.mp fun more => ?_
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨rok, -⟩, h⟩ := h
  generalize hrules : allRules d a best = rules at h
  unfold verifyWith at h
  dsimp only at h
  generalize hso : max 0 (most ((allJewels d a).map fun k => (c.price.worth (jewelRow rules k), jewelRow rules k))) = socket at h
  generalize hsl : firstSlack a.shields c.top (c.price.worth (rules.map (·.need))) = slack at h
  generalize hfound : scan d a rules ⟨c.price, socket, c.top, slack⟩ = found at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, t1⟩, t2⟩, t3⟩, t4⟩, h7⟩ := h
  have hp : ∀ i : Fin (rulesOf d a best).length, 0 ≤ c.price[i] := fun i => h3 i (List.mem_finRange i)
  have small : ∀ j, JewelOk d a j → ∀ s, -4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096 := fun j hj s =>
    jewelSmall_spec (h4 _ (jewel_there hj)) s
  have ⟨slack0, slackAll⟩ := slack_ge (shields := a.shields) (top := c.top) (need := c.price.worth (rules.map (·.need)))
  rw [hsl] at slack0 slackAll
  generalize hkept : (fun g : Group => ((found.filterMap id).filter (·.1 = g)).map (·.2) ++ [nothing]) = kept at h7
  -- a candidate for every slot of the build
  have cands : ∀ w, ∃ p, (∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true)) →
      ∃ it, Good d rules c.price socket slack c.top kept w it p := fun w => by
    by_cases hw : ∃ kind, WornOk d a kind w ∧ (kind = .shield → a.shields = true)
    · obtain ⟨kind, hw, shield⟩ := hw
      obtain ⟨it, p, hi, -, cover, there⟩ := scan_spec (rules := rules) (first := ⟨c.price, socket, c.top, slack⟩) hp h1 h2
        (fun hn => by rw [hfound] at hn; simpa using h5 _ hn) small hw shield
      rw [hfound] at there
      have near (h : c.top (groupOf it) - slack ≤ p.worth c.price socket) : (groupOf it, p) ∈ found.filterMap id :=
        List.mem_filterMap.mpr ⟨_, there h, rfl⟩
      refine ⟨p, fun _ => ⟨it, hi, cover, ?_, fun h => ?_⟩⟩
      · by_cases h : c.top (groupOf it) - slack ≤ p.worth c.price socket
        · exact h6 _ (near h)
        · omega
      · rw [← hkept]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨near (by omega), by simp⟩, rfl⟩)
    · exact ⟨nothing, fun h => absurd h hw⟩
  obtain ⟨cand, hcand⟩ := Classical.axiomOfChoice cands
  have accOk : ∀ w ∈ b.accessories, WornOk d a .accessory w := fun w hw => by
    simp only [Build.accessories, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hw
    obtain ⟨o, rfl | rfl | rfl, hw⟩ := hw
    · exact legal.acc1 w hw
    · exact legal.acc2 w hw
    · exact legal.acc3 w hw
  have good : ∀ w ∈ b.worn, (∀ j ∈ w.jewels, JewelOk d a j) ∧ ∃ it, Good d rules c.price socket slack c.top kept w it (cand w) := fun w hw => by
    simp only [Build.worn, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hw
    obtain ⟨o, rfl | rfl | rfl | rfl | rfl | rfl, hw⟩ := hw
    · exact ⟨(legal.acc1 w hw).jewels, hcand w ⟨_, legal.acc1 w hw, by simp⟩⟩
    · exact ⟨(legal.acc2 w hw).jewels, hcand w ⟨_, legal.acc2 w hw, by simp⟩⟩
    · exact ⟨(legal.acc3 w hw).jewels, hcand w ⟨_, legal.acc3 w hw, by simp⟩⟩
    · exact ⟨(legal.chest w hw).jewels, hcand w ⟨_, legal.chest w hw, by simp⟩⟩
    · exact ⟨(legal.legs w hw).jewels, hcand w ⟨_, legal.legs w hw, by simp⟩⟩
    · exact ⟨(legal.shield w hw).1.jewels, hcand w ⟨_, (legal.shield w hw).1, fun _ => (legal.shield w hw).2⟩⟩
  -- the total is the sum of the slots, so the build meets all rows
  have raw : ∀ s, b.rawTenths d 1 s = (b.worn.map fun w => slotTenths d w 1 s).sum := fun s => by
    have := raw_eq (ts := b.worn.map fun w => slotTenths d w 1 s) (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      obtain ⟨-, it, hg⟩ := good w hw
      exact hg.covers.size s) (by rw [List.length_map]; exact List.length_filterMap_le ..)
    rw [List.map_map] at this
    exact this
  have holds := rules_hold rok legal more raw
  -- the build as a choice
  obtain ⟨x, hx, hpl⟩ := entries_places (shields := a.shields) (cand := cand) legal.together
  have closed := check_sound (h7 x hx)
  rw [← hpl] at closed
  have shield : ∀ w ∈ b.shield, a.shields = true := fun w hw => (legal.shield w hw).2
  refine build_closed (price := c.price) (socket := socket) (slack := slack) (top := c.top) (gems := b.worn.flatMap fun w => w.jewels.map fun j => jewelRow rules (.ofFn (jewelTenths d j)))
    hp (by omega) (entries d a.shields b cand) ?_ ?_ (entries_fit legal.together ?_) ?_ (by rw [hpl]; exact slackAll x hx) closed fun i => ?_
  · intro g hg
    obtain ⟨w, hw, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have there := List.mem_map_of_mem (f := fun k => (c.price.worth (jewelRow rules k), jewelRow rules k)) (jewel_there ((good w hw).1 j hj))
    have := le_most there
    refine ⟨by dsimp only at this; omega, fun h => List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨there, by simpa using h⟩, rfl⟩⟩
  · -- every candidate is where it belongs
    have empty (g : Group) (h : 0 ≤ c.top g) : (nothing : Cand _).worth c.price socket ≤ c.top g ∧
        (c.top g - (nothing : Cand _).worth c.price socket ≤ slack → nothing ∈ kept g) := by
      rw [worth_nothing, ← hkept]
      exact ⟨h, fun _ => List.mem_append_right _ List.mem_cons_self⟩
    have slot (g : Group) (h : 0 ≤ c.top g) (o : Option Worn) (ho : ∀ w ∈ o, ∃ it, Good d rules c.price socket slack c.top kept w it (cand w) ∧ groupOf it = g) :
        (orNothing cand o).worth c.price socket ≤ c.top g ∧ (c.top g - (orNothing cand o).worth c.price socket ≤ slack → orNothing cand o ∈ kept g) := by
      match o with
      | none => exact empty g h
      | some w =>
        obtain ⟨it, hg, rfl⟩ := ho w rfl
        exact ⟨hg.worth, hg.kept⟩
    have acc (w) (hw : w ∈ b.accessories) : ∃ it, Good d rules c.price socket slack c.top kept w it (cand w) ∧
        groupOf it = match subOf d w with | .amulet => .amulet | .helmet => .helmet | .plain => .other := by
      obtain ⟨it, hg⟩ := hcand w ⟨_, accOk w hw, by simp⟩
      refine ⟨it, hg, ?_⟩
      have := kind_is (accOk w hw) hg.item
      simp only [subOf, hg.item, Option.map_some, Option.getD_some, groupOf, this]
      cases it.sub <;> rfl
    have accIn (s : Sub) (w) (hw : w ∈ b.accessories.filter (subOf d · = s)) := acc w (List.mem_filter.mp hw).1
    intro e he
    simp only [entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with ((((rfl | rfl) | he) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | he
    · refine slot _ t1 _ fun w hw => ?_
      obtain ⟨it, hg⟩ := hcand w ⟨_, legal.chest w hw, by simp⟩
      exact ⟨it, hg, by simp [groupOf, kind_is (legal.chest w hw) hg.item]⟩
    · refine slot _ t2 _ fun w hw => ?_
      obtain ⟨it, hg⟩ := hcand w ⟨_, legal.legs w hw, by simp⟩
      exact ⟨it, hg, by simp [groupOf, kind_is (legal.legs w hw) hg.item]⟩
    · split at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        refine slot _ t3 _ fun w hw => ?_
        obtain ⟨it, hg⟩ := hcand w ⟨_, (legal.shield w hw).1, fun _ => (legal.shield w hw).2⟩
        exact ⟨it, hg, by simp [groupOf, kind_is (legal.shield w hw).1 hg.item]⟩
      · simp at he
    · obtain ⟨it, hg, hgr⟩ := accIn _ w hw
      rw [show subOf d w = .amulet by simpa using (List.mem_filter.mp hw).2] at hgr
      dsimp only at hgr ⊢; rw [← hgr]; exact ⟨hg.worth, hg.kept⟩
    · obtain ⟨it, hg, hgr⟩ := accIn _ w hw
      rw [show subOf d w = .helmet by simpa using (List.mem_filter.mp hw).2] at hgr
      dsimp only at hgr ⊢; rw [← hgr]; exact ⟨hg.worth, hg.kept⟩
    · obtain ⟨g1, -, g3⟩ := ranked_group he
      rw [g1]
      rcases List.mem_append.mp g3 with g3 | g3
      · obtain ⟨w, hw, e2⟩ := List.mem_map.mp g3
        have hw := (List.mergeSort_perm _ _).mem_iff.mp hw
        obtain ⟨it, hg, hgr⟩ := accIn _ w hw
        rw [show subOf d w = .plain by simpa using (List.mem_filter.mp hw).2] at hgr
        rw [← e2]
        dsimp only at hgr ⊢; rw [← hgr]; exact ⟨hg.worth, hg.kept⟩
      · rw [(List.mem_replicate.mp g3).2]; exact empty _ t4
  · intro w hw
    obtain ⟨it, hg⟩ := hcand w ⟨_, accOk w hw, by simp⟩
    simp [famNumber, familyOf, hg.item, hg.covers.family]
  · have h1 := entries_sum (shields := a.shields) (d := d) shield cand (fun p => (p.sockets : Int)) rfl
    rw [← cast_sum _ fun e : (Nat × Group) × Cand _ => e.2.sockets] at h1
    have h2 : (((b.worn.flatMap fun w => w.jewels.map fun j => jewelRow rules (.ofFn (jewelTenths d j))).length : Nat) : Int)
        ≤ (b.worn.map fun w => ((cand w).sockets : Int)).sum := by
      rw [List.length_flatMap, cast_sum]
      refine sum_le fun w hw => ?_
      obtain ⟨-, it, hg⟩ := good w hw
      have := hg.covers.sockets
      rw [List.length_map]; omega
    omega
  · have hr : rules[i] ∈ rulesOf d a best := by rw [← hrules]; simp [allRules]
    have h := holds _ hr
    rw [show b.rawTenths d 1 = _ from funext raw, value_sum] at h
    have h1 := entries_sum (shields := a.shields) (d := d) shield cand (fun p => p.row[i]) (by simp [nothing, Row.zero])
    have h2 : (b.worn.map fun w => rules[i].value (slotTenths d w 1)).sum ≤ (b.worn.map fun w => (cand w).row[i]).sum
        + (b.worn.map fun w => ((w.jewels.map fun j => jewelRow rules (.ofFn (jewelTenths d j))).map (·[i])).sum).sum := by
      rw [← sum_add]
      refine sum_le fun w hw => ?_
      obtain ⟨-, it, hg⟩ := good w hw
      have := hg.covers.rows i
      rw [List.map_map]
      simpa only [Function.comp_def, jewelRow_get] using this
    rw [flat_sum, h1]
    simp only [Fin.getElem_fin, Vector.getElem_map] at *
    omega

end BuildProof
