import BuildProof.Rows
/-!
# The goal and the rules in whole numbers

`rulesOf` turns what the player asked for into `Rule`s. The first one says that the goal is higher than the answer.
`rules_hold` proves that an allowed build that beats the answer meets all of them.
-/

namespace BuildProof

/-- The sum of a function over all stats. -/
def over (f : Stat → Rat) : Rat := ((List.finRange 12).map f).sum

/-- The rule that `c`, times the stats in tenths, adds up to at least `least`, or to more than that, with all numbers
multiplied by `times`. The second part of the result says that this gave whole numbers. -/
def scaled (times : Nat) (c : Stats) (least : Rat) (more : Bool) : Rule × Bool :=
  (⟨(List.finRange 12).filterMap fun s => let k := (c s * times).floor; if k = 0 then none else some (s, k),
    if more then (least * times).floor + 1 else -(-(least * times)).floor⟩,
   0 < times && (List.finRange 12).all fun s => ((c s * times).floor : Rat) = c s * times)

/-- The same with a common denominator of all numbers. -/
def wholeRule (c : Stats) (least : Rat) (more : Bool) : Rule × Bool :=
  let v := Vector.ofFn c
  scaled ((List.finRange 12).foldl (fun n s => n.lcm v[s].den) 1) (fun s => v[s]) least more

theorem scaled_spec {times : Nat} {c : Stats} {least : Rat} {more : Bool} (ok : (scaled times c least more).2 = true) {t : Stat → Int}
    (h : if more then least < over (fun s => c s * t s) else least ≤ over (fun s => c s * t s)) :
    (scaled times c least more).1.need ≤ (scaled times c least more).1.value t := by
  simp only [scaled, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨pos, ok⟩ := ok
  have value : (((scaled times c least more).1.value t : Int) : Rat) = over (fun s => c s * t s) * times := by
    unfold Rule.value over scaled
    dsimp only
    generalize List.finRange 12 = l at ok ⊢
    induction l with
    | nil => simp
    | cons s l ih =>
      have e := ok s (by simp)
      have ih := ih fun s hs => ok s (by simp [hs])
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      split
      · next h0 =>
        split at h0
        · next z => rw [ih]; rw [z] at e; grind
        · simp at h0
      · next x h0 =>
        split at h0
        · simp at h0
        · simp only [Option.some.injEq] at h0
          subst h0
          simp only [List.map_cons, List.sum_cons, Rat.intCast_add, Rat.intCast_mul, ih, e]
          grind
  have hpos : (0 : Rat) < times := by exact_mod_cast pos
  generalize (scaled times c least more).1.value t = v at *
  simp only [scaled]
  cases more with
  | true =>
    simp only [ite_true] at h ⊢
    have : (least * times).floor < v := Rat.floor_lt_iff.mpr (by rw [value]; exact Rat.mul_lt_mul_of_pos_right h hpos)
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    have : -v ≤ (-(least * times)).floor := Rat.le_floor_iff.mpr (by
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)
      rw [Rat.intCast_neg, value]; grind)
    omega

theorem wholeRule_spec {c : Stats} {least : Rat} {more : Bool} (ok : (wholeRule c least more).2 = true) {t : Stat → Int}
    (h : if more then least < over (fun s => c s * t s) else least ≤ over (fun s => c s * t s)) :
    (wholeRule c least more).1.need ≤ (wholeRule c least more).1.value t :=
  scaled_spec ok (by simpa using h)

/-! ## The goal and the limits -/

/-- One stat, times `x`. -/
def only (s : Stat) (x : Rat) : Stats := fun t => if t = s then x else 0
/-- What a tenth of each stat adds to the goal, and to EP. -/
def goalStats (d : Site) (a : Ask) (s : Stat) : Rat := (((a.goal.filter (·.1 = s)).map (·.2)).sum + a.goalEP * d.epWeight s) / 10
def epStats (d : Site) (s : Stat) : Rat := d.epWeight s / 10
/-- The site shows EP with two decimals. So it shows more than `v` if EP is at least half a hundredth above the last
number with two decimals that is not above `v`. -/
def epEdge (v : Rat) : Rat := ((v * 100).floor + 1/2) / 100

/-- The goal and the rules about totals. -/
def totalRules (d : Site) (a : Ask) (best : Rat) : List (Rule × Bool) :=
  [wholeRule (goalStats d a) best true] ++
  a.low.map (fun r => wholeRule (only r.1 (1/10)) r.2 false) ++
  a.high.map (fun r => wholeRule (only r.1 (-1/10)) (-r.2) false) ++
  a.lowEP.toList.map (fun v => wholeRule (epStats d) (epEdge v) false) ++
  a.highEP.toList.map (fun v => wholeRule (fun s => -epStats d s) (-epEdge v) true) ++
  a.drawback.toList.map (fun v => wholeRule (only Stat.drawback (-1/10)) (-v) false)

/-- The limit on insanity. It counts before the site's own limits on warding and insanity. -/
def insanityRule (a : Ask) : Rule := ⟨(Stat.insanity, -1) :: if a.warded then [(Stat.warding, 1)] else [], -10 * a.insanity⟩

/-- The rows count warding and insanity without the site's limits. Is that still on the safe side? -/
def capSafe (d : Site) (a : Ask) (r : Rule) : Bool := r.terms.all fun x =>
  0 ≤ x.2 || (x.1 ≠ Stat.warding && (x.1 ≠ Stat.insanity || !a.warded && a.insanity ≤ d.capInsanity))

def rulesOf (d : Site) (a : Ask) (best : Rat) : List Rule := (totalRules d a best).map (·.1) ++ [insanityRule a]
def rulesOk (d : Site) (a : Ask) (best : Rat) : Bool := (totalRules d a best).all fun r => r.2 && capSafe d a r.1

theorem over_only (s : Stat) (x : Rat) (f : Stat → Rat) : over (fun t => only s x t * f t) = x * f s := by
  have key : ∀ l : List Stat, l.Nodup → (l.map fun t => only s x t * f t).sum = if s ∈ l then x * f s else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.sum_cons, ih h2]
      by_cases h : t = s
      · subst h
        have : only t x t = x := by simp [only]
        rw [this]; simp [h1, Rat.add_zero]
      · have h' : ¬ s = t := fun e => h e.symm
        have : only s x t = 0 := by simp [only, h]
        rw [this]; simp [h', Rat.zero_add]
  unfold over
  rw [key _ (List.nodup_finRange 12), ite_eq_left (List.mem_finRange s)]

theorem over_add (f g : Stat → Rat) : over (fun s => f s + g s) = over f + over g := by
  unfold over
  induction List.finRange 12 with
  | nil => simp [Rat.add_zero]
  | cons s l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem over_mul (x : Rat) (f : Stat → Rat) : over (fun s => x * f s) = x * over f := by
  unfold over
  induction List.finRange 12 with
  | nil => simp
  | cons s l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem ep_eq (d : Site) (b : Build) : b.ep d 1 = over fun s => epStats d s * b.total d s := by
  unfold Build.ep over epStats
  congr 1
  exact List.map_congr_left fun s _ => by grind

theorem goal_eq (d : Site) (a : Ask) (b : Build) : goalOf d a b = over fun s => goalStats d a s * b.total d s := by
  have stats : (a.goal.map fun g => g.2 * (b.total d g.1 / 10 : Rat)).sum
      = over fun s => ((a.goal.filter (·.1 = s)).map (·.2)).sum * (b.total d s / 10 : Rat) := by
    induction a.goal with
    | nil =>
      have := over_mul 0 fun s => (b.total d s / 10 : Rat)
      simp only [List.map_nil, List.sum_nil, List.filter_nil] at this ⊢
      rw [this]; simp
    | cons g l ih =>
      rw [List.map_cons, List.sum_cons, ih, ← over_only g.1 g.2 fun s => (b.total d s / 10 : Rat), ← over_add]
      congr 1; funext s
      unfold only
      by_cases h : g.1 = s
      · subst h; simp; grind
      · have : ¬ s = g.1 := fun e => h e.symm
        simp [h, this, Rat.zero_add]
  unfold goalOf
  rw [stats, ep_eq, ← over_mul, ← over_add]
  congr 1; funext s
  unfold goalStats epStats; grind

theorem over_neg (f : Stat → Rat) : over (fun s => -f s) = -over f := by
  rw [show (fun s => -f s) = fun s => (-1 : Rat) * f s from funext fun s => by grind, over_mul]; grind

theorem ep_high {x v : Rat} (h : v < ((x * 100 + 1/2).floor : Rat) / 100) : epEdge v ≤ x := by
  have h1 := Rat.floor_le (x * 100 + 1/2)
  have : (v * 100).floor < (x * 100 + 1/2).floor := Rat.floor_lt_iff.mpr (by grind)
  have : (((v * 100).floor + 1 : Int) : Rat) ≤ (x * 100 + 1/2).floor := Rat.intCast_le_intCast.mpr this
  rw [Rat.intCast_add] at this
  unfold epEdge; grind

theorem ep_low {x v : Rat} (h : ((x * 100 + 1/2).floor : Rat) / 100 ≤ v) : x < epEdge v := by
  have h1 := Rat.lt_floor_add_one (x * 100 + 1/2)
  have : (x * 100 + 1/2).floor ≤ (v * 100).floor := Rat.le_floor_iff.mpr (by grind)
  have : ((x * 100 + 1/2).floor : Rat) ≤ (v * 100).floor := Rat.intCast_le_intCast.mpr this
  rw [Rat.intCast_add] at h1
  unfold epEdge; grind

/-- What an allowed build that beats the answer has, in whole numbers. -/
theorem total_rules_hold {d : Site} {a : Ask} {best : Rat} {b : Build} (legal : Legal d a b) (more : best < goalOf d a b)
    {r : Rule × Bool} (hr : r ∈ totalRules d a best) (ok : r.2 = true) : r.1.need ≤ r.1.value (b.total d) := by
  simp only [totalRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList] at hr
  rcases hr with ((((rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact wholeRule_spec ok (by rw [← goal_eq]; simpa using more)
  · refine wholeRule_spec ok ?_
    rw [over_only]; have := legal.low q hq
    simp only [Bool.false_eq_true, ite_false]; grind
  · refine wholeRule_spec ok ?_
    rw [over_only]; have := legal.high q hq
    simp only [Bool.false_eq_true, ite_false]; grind
  · refine wholeRule_spec ok ?_
    rw [← ep_eq]
    simpa using ep_high (legal.lowEP v hv)
  · refine wholeRule_spec ok ?_
    rw [show (fun s => -epStats d s * (b.total d s : Rat)) = fun s => -(epStats d s * (b.total d s : Rat)) from funext fun s => by grind, over_neg, ← ep_eq]
    have := ep_low (legal.highEP v hv)
    simp only [ite_true]; grind
  · refine wholeRule_spec ok ?_
    rw [over_only]; have := legal.drawback v hv
    simp only [Bool.false_eq_true, ite_false]; grind

theorem rules_hold {d : Site} {a : Ask} {best : Rat} {b : Build} (ok : rulesOk d a best = true) (legal : Legal d a b)
    (more : best < goalOf d a b) (raw : ∀ s, b.rawTenths d 1 s = (b.worn.map fun w => slotTenths d w 1 s).sum) :
    ∀ r ∈ rulesOf d a best, r.need ≤ r.value (b.rawTenths d 1) := by
  intro r hr
  have ins := legal.insanity
  rw [← raw, ← raw] at ins
  clear raw
  simp only [rulesOf, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨q, hq, rfl⟩ | rfl
  · have hok := List.all_eq_true.mp ok q hq
    simp only [Bool.and_eq_true] at hok
    refine Int.le_trans (total_rules_hold legal more hq hok.1) (sum_le fun x hx => ?_)
    have safe := List.all_eq_true.mp hok.2 x hx
    simp only [Build.total, Build.tenths]
    generalize b.rawTenths d 1 = raw at *
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at safe
    rcases safe with safe | ⟨s1, s2⟩
    · refine Int.mul_le_mul_of_nonneg_left ?_ safe
      split
      · omega
      · split <;> omega
    · rw [ite_eq_right s1]
      split
      · next e =>
        rcases s2 with s2 | ⟨s2, s3⟩
        · exact absurd e s2
        · rw [e]; simp only [s2, Bool.false_eq_true, ite_false] at ins
          have : min (raw Stat.insanity) (10 * d.capInsanity) = raw Stat.insanity := by omega
          rw [this]; exact Int.le_refl _
      · exact Int.le_refl _
  · unfold insanityRule Rule.value
    split at ins <;> simp_all <;> omega

end BuildProof
