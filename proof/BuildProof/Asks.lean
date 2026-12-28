import BuildProof.Rows
/-!
# The goal and the rules in whole numbers

`ruleSets` turns what the player asked for into `Rule`s. The first one says that the goal is higher than the answer.
`rules_hold` proves that an allowed build that beats the answer meets all rules of one of the sets.
-/

namespace BuildProof

/-- The sum of a function over all stats. -/
def over (f : Stat → Rat) : Rat := ((List.finRange 12).map f).sum

/-- The rule that `c`, times the stats in tenths, adds up to at least `least`, or to more than that, with all numbers
multiplied by `times`. The second part of the result says that this gave whole numbers. -/
def scaled (times : Nat) (c : Stats) (least : Rat) (more : Bool) : Rule × Bool :=
  (⟨(List.finRange 12).filterMap fun s => let k := (c s * times).floor; if k = 0 then none else some (s, k), [],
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

/-- The goal is higher than `top`. Without a number this is a rule that every build meets, so that the rules keep their places. -/
def goalRule (d : Site) (a : Ask) : Option Rat → Rule × Bool
  | some v => wholeRule (goalStats d a) v true
  | none => (⟨[], [], 0⟩, true)

/-- The goal and the rules about totals. -/
def totalRules (d : Site) (a : Ask) (top : Option Rat) : List (Rule × Bool) :=
  [goalRule d a top] ++
  a.low.map (fun r => wholeRule (only r.1 (1/10)) r.2 false) ++
  a.high.map (fun r => wholeRule (only r.1 (-1/10)) (-r.2) false) ++
  a.lowEP.toList.map (fun v => wholeRule (epStats d) (epEdge v) false) ++
  a.highEP.toList.map (fun v => wholeRule (fun s => -epStats d s) (-epEdge v) true) ++
  a.drawback.toList.map (fun v => wholeRule (only Stat.drawback (-1/10)) (-v) false)

/-- The limit on insanity. It counts before the site's own limits on warding and insanity. -/
def insanityRule (a : Ask) : Rule := ⟨(Stat.insanity, -1) :: if a.warded then [(Stat.warding, 1)] else [], [], -10 * a.insanity⟩
def forceRules (a : Ask) : List Rule := a.force.map fun l => ⟨[], l, 1⟩

/-- Does this stat count against the build here? -/
def lowers (s : Stat) (x : Stat × Int) : Bool := x.1 = s && x.2 < 0
/-- The rule for a build that has more of a stat than the site counts. -/
def Rule.capped (s : Stat) (cap : Int) (r : Rule) : Rule :=
  ⟨r.terms.filter (·.1 ≠ s), r.items, r.need - ((r.terms.filter (·.1 = s)).map (·.2)).sum * cap⟩

/-- The site stops counting warding and insanity at some point, but the rows can't. That is on the safe side where more of
them is better. If it is worse somewhere, there are two sets of rules: one for builds with at most `cap` tenths of the stat, and
one for builds with more, where it adds a fixed amount. `possible`: can an allowed build have more? `always`: there are two
sets anyway, which is more exact. -/
def split (s : Stat) (cap : Int) (possible always : Bool) (l : List Rule) : List (List Rule) :=
  if possible && (always || l.any (·.terms.any (lowers s))) then
    [l ++ [⟨[(s, -1)], [], -cap⟩], l.map (·.capped s cap) ++ [⟨[(s, 1)], [], cap + 1⟩]]
  else [l]

/-- An allowed build whose goal is above `top` meets all rules of one of these sets. -/
def ruleSets (d : Site) (a : Ask) (top : Option Rat) (always : Bool) : List (List Rule) :=
  (split Stat.insanity (10 * d.capInsanity) (a.warded || d.capInsanity < a.insanity) always ((totalRules d a top).map (·.1))
    |>.flatMap (split Stat.warding (10 * d.capWarding) true always)).map (· ++ insanityRule a :: forceRules a)

/-- Are all numbers in the rules whole? -/
def rulesOk (d : Site) (a : Ask) (top : Option Rat) : Bool := (totalRules d a top).all (·.2)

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

theorem ep_eq (d : Site) (b : Build) : b.ep d d.spiritMax = over fun s => epStats d s * b.total d s := by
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
theorem total_rules_hold {d : Site} {a : Ask} {top : Option Rat} {b : Build} (legal : Legal d a b) (more : ∀ v ∈ top, v < goalOf d a b)
    {r : Rule × Bool} (hr : r ∈ totalRules d a top) (ok : r.2 = true) : r.1.need ≤ r.1.value (b.total d) := by
  simp only [totalRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList] at hr
  rcases hr with ((((rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · match top with
    | none => simp [goalRule, Rule.value]
    | some v => exact wholeRule_spec ok (by rw [← goal_eq]; simpa using more v rfl)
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

/-- Does a build with these stats and items meet a rule? -/
def Rule.Met (r : Rule) (t : Stat → Int) (items : List Nat) : Prop := r.need ≤ r.value t + (items.map r.count).sum

theorem count_none {r : Rule} (h : r.items = []) (items : List Nat) : (items.map r.count).sum = 0 := by
  have : r.count = fun _ => 0 := by funext i; simp [Rule.count, h]
  rw [this, sum_const]; simp

theorem total_items {d : Site} {a : Ask} {top : Option Rat} {q : Rule × Bool} (h : q ∈ totalRules d a top) : q.1.items = [] := by
  simp only [totalRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
  rcases h with ((((rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> first | rfl | (cases top <;> rfl)

/-- One of the sets holds for the stats without the cap, if the rules hold with it. -/
theorem split_holds {s : Stat} {cap : Int} {possible always : Bool} {l : List Rule} {raw : Stat → Int}
    (hl : ∀ r ∈ l, r.items = [] ∧ r.need ≤ r.value fun u => if u = s then min (raw u) cap else raw u) (hp : possible = false → raw s ≤ cap) :
    ∃ m ∈ split s cap possible always l, ∀ r ∈ m, r.items = [] ∧ r.need ≤ r.value raw := by
  have weaker (x : Stat × Int) (h : lowers s x = false ∨ raw s ≤ cap) : x.2 * (if x.1 = s then min (raw x.1) cap else raw x.1) ≤ x.2 * raw x.1 := by
    split
    · next e =>
      rcases h with h | h
      · refine Int.mul_le_mul_of_nonneg_left (by omega) ?_
        simp only [lowers, e, decide_true, Bool.true_and, decide_eq_false_iff_not] at h; omega
      · rw [e, show min (raw s) cap = raw s by omega]; exact Int.le_refl _
    · exact Int.le_refl _
  have same (h : ∀ r ∈ l, ∀ x ∈ r.terms, lowers s x = false ∨ raw s ≤ cap) (r) (hr : r ∈ l) : r.items = [] ∧ r.need ≤ r.value raw :=
    ⟨(hl r hr).1, Int.le_trans (hl r hr).2 (sum_le fun x hx => weaker x (h r hr x hx))⟩
  have append {l : List Rule} {r : Rule} {P : Rule → Prop} (h1 : ∀ r ∈ l, P r) (h2 : P r) : ∀ q ∈ l ++ [r], P q := fun q hq =>
    (List.mem_append.mp hq).elim (h1 q) fun h => by rw [List.mem_singleton.mp h]; exact h2
  unfold split
  split
  · by_cases h : raw s ≤ cap
    · refine ⟨_, List.mem_cons_self, append (same fun _ _ _ _ => .inr h) ⟨rfl, ?_⟩⟩
      simp only [Rule.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, append (fun r hr => ?_) ⟨rfl, ?_⟩⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        refine ⟨(hl q hq).1, ?_⟩
        have key (t : List (Stat × Int)) : (t.map fun x => x.2 * (if x.1 = s then min (raw x.1) cap else raw x.1)).sum ≤
            ((t.filter (·.1 ≠ s)).map fun x => x.2 * raw x.1).sum + ((t.filter (·.1 = s)).map (·.2)).sum * cap := by
          induction t with
          | nil => simp
          | cons x t ih =>
            by_cases e : x.1 = s
            · simp only [List.filter_cons, ne_eq, e, not_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons,
                show min (raw s) cap = cap by omega, Int.add_mul]
              simp only [ne_eq] at ih; omega
            · simp only [List.filter_cons, ne_eq, e, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons]
              simp only [ne_eq] at ih; omega
        have := (hl q hq).2
        have := key q.terms
        unfold Rule.capped Rule.value at *
        dsimp only at *; omega
      · simp only [Rule.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · next hb =>
    refine ⟨_, List.mem_cons_self, same fun r hr x hx => ?_⟩
    cases possible with
    | false => exact .inr (hp rfl)
    | true =>
      refine .inl (Bool.eq_false_iff.mpr fun e => hb ?_)
      simp only [Bool.true_and, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨r, hr, x, hx, e⟩

theorem split_some (s : Stat) (cap : Int) (possible always : Bool) (l : List Rule) : split s cap possible always l ≠ [] := by unfold split; split <;> simp

theorem ruleSets_some (d : Site) (a : Ask) (top : Option Rat) (always : Bool) : ruleSets d a top always ≠ [] := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (split_some Stat.insanity (10 * d.capInsanity) (a.warded || d.capInsanity < a.insanity) always ((totalRules d a top).map (·.1)))
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ (split_some Stat.warding (10 * d.capWarding) true always m)
  exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hn⟩))

theorem rules_hold {d : Site} {a : Ask} {top : Option Rat} {always : Bool} {b : Build} (ok : rulesOk d a top = true) (legal : Legal d a b)
    (more : ∀ v ∈ top, v < goalOf d a b) (raw : ∀ s, b.rawTenths d d.spiritMax s = (b.worn.map fun w => slotTenths d w d.spiritMax s).sum) :
    ∃ rs ∈ ruleSets d a top always, ∀ r ∈ rs, r.Met (b.rawTenths d d.spiritMax) (b.worn.map (·.item)) := by
  have ins := legal.insanity
  rw [← raw, ← raw] at ins
  clear raw
  generalize hraw : b.rawTenths d d.spiritMax = raw at *
  -- the limit on insanity and the forced items
  have others : ∀ r ∈ insanityRule a :: forceRules a, r.Met raw (b.worn.map (·.item)) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · unfold Rule.Met
      rw [count_none rfl]
      unfold insanityRule Rule.value
      split at ins <;> simp_all <;> omega
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, hi⟩ := legal.force l hl
      unfold Rule.Met Rule.value
      have pos (l : List Nat) (r : Rule) : 0 ≤ (l.map r.count).sum := by
        have := sum_le (l := l) (f := fun _ => 0) (g := r.count) fun _ _ => by unfold Rule.count; split <;> omega
        rw [sum_const] at this; omega
      obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := (·.item)) hw)
      have := pos ((b.worn.map (·.item)).eraseIdx k) ⟨[], l, 1⟩
      rw [sum_eraseIdx hk]
      simp only [Rule.count, List.contains_eq_mem, hi, decide_true, ite_true, List.map_nil, List.sum_nil] at *
      omega
  -- first without the cap on insanity, then without both
  obtain ⟨m, hm, h1⟩ := split_holds (s := Stat.insanity) (cap := 10 * d.capInsanity) (possible := a.warded || d.capInsanity < a.insanity) (always := always)
    (l := (totalRules d a top).map (·.1)) (raw := fun u => if u = Stat.warding then min (raw u) (10 * d.capWarding) else raw u) (fun r hr => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      refine ⟨total_items hq, ?_⟩
      have h := total_rules_hold legal more hq (List.all_eq_true.mp ok q hq)
      rw [show b.total d = _ from funext fun s => show b.total d s = if s = Stat.insanity then min (if s = Stat.warding then min (raw s) (10 * d.capWarding) else raw s) (10 * d.capInsanity)
          else if s = Stat.warding then min (raw s) (10 * d.capWarding) else raw s by
        simp only [Build.total, Build.tenths, hraw]
        by_cases h1 : s = Stat.warding
        · subst h1; simp only [show ¬ Stat.warding = Stat.insanity by decide, ite_true, ite_false]
        · by_cases h2 : s = Stat.insanity
          · subst h2; simp only [show ¬ Stat.insanity = Stat.warding by decide, ite_true, ite_false]
          · simp only [h1, h2, ite_false]] at h
      exact h) (fun h => by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rw [h.1] at ins
      simp only [Bool.false_eq_true, ite_false, show ¬ Stat.insanity = Stat.warding by decide] at ins ⊢
      omega)
  obtain ⟨n, hn, h2⟩ := split_holds (s := Stat.warding) (possible := true) (always := always) h1 fun h => nomatch h
  refine ⟨_, List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hn⟩), fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨e, h⟩ := h2 r hr
    unfold Rule.Met
    rw [count_none e]; omega
  · exact others r hr

end BuildProof
