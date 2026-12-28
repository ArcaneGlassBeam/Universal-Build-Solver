import BuildProof.Pieces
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

/-- All jewels, in tenths. -/
def allJewels (d : Site) (a : Ask) : List (Vector Int 12) :=
  let l := (halves d a).map (worked d)
  l.flatMap fun x => .ofFn (fun s => inTenths x.drawback x.alone[s] s) ::
    l.map fun y => let b := (x.drawback +ᶠ y.drawback) *ᶠ d.fuseDrawback
      .ofFn fun s => inTenths b (x.half[s] +ᶠ y.half[s]) s

theorem jewel_there {d : Site} {a : Ask} {j : Jewel} (h : JewelOk d a j) : .ofFn (jewelTenths d j) ∈ allJewels d a := by
  have there (h : Half) (ok : HalfOk d a h) : worked d h ∈ (halves d a).map (worked d) := by
    refine List.mem_map_of_mem (List.mem_flatMap.mpr ⟨h.gem, List.mem_range.mpr ok.1, List.mem_map.mpr ⟨h.tier, ?_, rfl⟩⟩)
    exact List.mem_range.mpr (by have := ok.2; omega)
  refine List.mem_flatMap.mpr ⟨_, there j.main h.1, ?_⟩
  match hf : j.fused with
  | none =>
    refine List.mem_cons.mpr (.inl ?_)
    congr 1; funext s
    simp [jewelTenths, hf, worked]
  | some f =>
    refine List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_, there f (h.2 f hf), ?_⟩))
    rw [show jewelTenths d j = _ from funext fun s => by rw [jewelTenths, hf]]
    simp [worked]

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
