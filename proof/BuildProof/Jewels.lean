import BuildProof.Rows
/-!
# All jewels

Every gem in every tier, alone and fused with every other one.
-/

namespace BuildProof

variable {K : Nat}

/-- One gem in one tier, with its stats worked out: as a jewel of its own, and as one half of a fused one. -/
structure Worked where
  drawback : Rat
  alone : Vector Rat 12
  half : Vector Rat 12

def worked (d : Site) (h : Half) : Worked := ⟨gemDrawback d h, .ofFn (gemStat d h), .ofFn (halfStat d h)⟩

def halves (d : Site) (a : Ask) : List Half :=
  (List.range d.gems.size).flatMap fun g => (List.range (a.tier + 1)).map fun t => ⟨g, t⟩

/-- All jewels, each with its stats in tenths. -/
def allJewels (d : Site) (a : Ask) : List (Jewel × Vector Int 12) :=
  let l := (halves d a).map fun h => (h, worked d h)
  l.flatMap fun x => (⟨x.1, none⟩, .ofFn fun s => inTenths x.2.drawback x.2.alone[s] s) ::
    l.map fun y => let b := (x.2.drawback +ᶠ y.2.drawback) *ᶠ d.fuseDrawback
      (⟨x.1, some y.1⟩, .ofFn fun s => inTenths b (x.2.half[s] +ᶠ y.2.half[s]) s)

theorem alone_eq (d : Site) (h : Half) : (fun s => inTenths (worked d h).drawback (worked d h).alone[s] s) = jewelTenths d ⟨h, none⟩ := by
  funext s; simp [jewelTenths, worked]

theorem fused_eq (d : Site) (h f : Half) : (fun s => inTenths (((worked d h).drawback +ᶠ (worked d f).drawback) *ᶠ d.fuseDrawback)
    ((worked d h).half[s] +ᶠ (worked d f).half[s]) s) = jewelTenths d ⟨h, some f⟩ := by
  funext s; simp [jewelTenths, worked]

theorem jewel_there {d : Site} {a : Ask} {j : Jewel} (h : JewelOk d a j) : (j, .ofFn (jewelTenths d j)) ∈ allJewels d a := by
  have there (h : Half) (ok : HalfOk d a h) : (h, worked d h) ∈ (halves d a).map fun h => (h, worked d h) := by
    refine List.mem_map_of_mem (f := fun h => (h, worked d h)) (List.mem_flatMap.mpr ⟨h.gem, List.mem_range.mpr ok.1, List.mem_map.mpr ⟨h.tier, ?_, rfl⟩⟩)
    exact List.mem_range.mpr (by have := ok.2; omega)
  obtain ⟨main, fused⟩ := j
  refine List.mem_flatMap.mpr ⟨_, there main h.1, ?_⟩
  match fused with
  | none => rw [← alone_eq]; exact List.mem_cons_self
  | some f => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, there f (h.2 f rfl), by rw [← fused_eq]⟩)

theorem jewel_eq {d : Site} {a : Ask} {x : Jewel × Vector Int 12} (h : x ∈ allJewels d a) : x.2 = .ofFn (jewelTenths d x.1) := by
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hy
  rcases List.mem_cons.mp h with rfl | h
  · dsimp only; rw [← alone_eq]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hz
    dsimp only; rw [← fused_eq]

def jewelRow (rules : Vector Rule K) (k : Vector Int 12) : Row K := rules.map (·.jewel fun s => k[s])

/-- Are the numbers small enough for the rounding bounds? -/
def jewelSmall (k : Vector Int 12) : Bool := k.all fun x => -4096 ≤ x ∧ x ≤ 4096

theorem jewelRow_get (rules : Vector Rule K) (d : Site) (j : Jewel) (i : Fin K) :
    (jewelRow rules (.ofFn (jewelTenths d j)))[i] = rules[i].jewel (jewelTenths d j) := by
  simp [jewelRow]

theorem jewelSmall_spec {d : Site} {j : Jewel} (h : jewelSmall (.ofFn (jewelTenths d j)) = true) (s : Stat) :
    -4096 ≤ jewelTenths d j s ∧ jewelTenths d j s ≤ 4096 := by
  have := Vector.all_eq_true.mp h s.val s.isLt
  simpa using this

end BuildProof
