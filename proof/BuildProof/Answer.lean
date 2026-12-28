import BuildProof.Check
/-!
# The answer itself

`verify_sound` says that nothing beats a number. `accept` also checks that the build in the certificate is allowed and
reaches that number, so `accept_sound` says that this build is the best one.
-/

namespace BuildProof

def halfOk (d : Site) (a : Ask) (h : Half) : Bool := h.gem < d.gems.size && h.tier ≤ a.tier
def jewelOk (d : Site) (a : Ask) (j : Jewel) : Bool := halfOk d a j.main && j.fused.all (halfOk d a)

def wornOk (d : Site) (a : Ask) (kind : Kind) (w : Worn) : Bool :=
  (d.items[w.item]?.any fun it => it.kind = kind && it.gear = .normal && w.item ∉ a.ban && levelOk d it w.level &&
    w.modifier.all (· ∈ it.modifiers) && w.faction.all (· ∈ it.factions) &&
    w.jewels.length ≤ it.sockets + if w.modifier = some d.gilded then 1 else 0) &&
  w.enchant.all (fun e => e < d.enchants.size && kind ≠ .shield) &&
  (!w.modifier.isSome || !w.faction.isSome || w.modifier = some d.atlantean) && w.jewels.all (jewelOk d a)

def together (d : Site) (v w : Worn) : Bool := familyOf d v ≠ familyOf d w && (subOf d v = .plain || subOf d v ≠ subOf d w)

def apart (d : Site) : List Worn → Bool
  | [] => true
  | v :: l => l.all (together d v) && apart d l

/-- Is this build allowed? -/
def legal (d : Site) (a : Ask) (b : Build) : Bool :=
  b.acc1.all (wornOk d a .accessory) && b.acc2.all (wornOk d a .accessory) && b.acc3.all (wornOk d a .accessory) &&
  b.chest.all (wornOk d a .chest) && b.legs.all (wornOk d a .legs) && b.shield.all (fun w => wornOk d a .shield w && a.shields) &&
  apart d b.accessories && a.low.all (fun r => r.2 ≤ b.total d r.1 / 10) && a.high.all (fun r => (b.total d r.1 / 10 : Rat) ≤ r.2) &&
  a.lowEP.all (· < b.epShown d 1) && a.highEP.all (b.epShown d 1 ≤ ·) &&
  (b.worn.map fun w => slotTenths d w 1 Stat.insanity).sum
    - (if a.warded then (b.worn.map fun w => slotTenths d w 1 Stat.warding).sum else 0) ≤ 10 * a.insanity &&
  a.drawback.all ((b.total d Stat.drawback / 10 : Rat) ≤ ·)

theorem jewelOk_sound {d : Site} {a : Ask} {j : Jewel} (h : jewelOk d a j = true) : JewelOk d a j := by
  simp only [jewelOk, Bool.and_eq_true] at h
  have half {h : Half} (ok : halfOk d a h = true) : HalfOk d a h := by simpa [halfOk, HalfOk] using ok
  refine ⟨half h.1, fun f hf => half ?_⟩
  have := h.2
  rw [show j.fused = some f from hf] at this
  simpa using this

theorem wornOk_sound {d : Site} {a : Ask} {kind : Kind} {w : Worn} (h : wornOk d a kind w = true) : WornOk d a kind w := by
  simp only [wornOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, fun e he => ?_, fun h5 h6 => ?_, fun j hj => jewelOk_sound (List.all_eq_true.mp h4 j hj)⟩
  · match hi : d.items[w.item]? with
    | none => simp [hi] at h1
    | some it =>
    have h : _ := h1
    rw [hi, Option.any_some] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩ := h
    refine ⟨it, rfl, i1, i2, i3, levelOk_iff.mp i4, fun m hm => ?_, fun f hf => ?_, i7⟩
    · rw [show w.modifier = some m from hm] at i5; simpa using i5
    · rw [show w.faction = some f from hf] at i6; simpa using i6
  · rw [show w.enchant = some e from he] at h2; simpa using h2
  · simpa [h5, h6] using h3

theorem all_sound {o : Option Worn} {p : Worn → Bool} {q : Worn → Prop} (h : o.all p = true) (hq : ∀ w, p w = true → q w) : ∀ w ∈ o, q w :=
  fun w hw => hq w (by rw [show o = some w from hw] at h; simpa using h)

theorem apart_sound {d : Site} {l : List Worn} (h : apart d l = true) : l.Pairwise (Together d) := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    simp only [apart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun w hw => by simpa [together, Together] using h.1 w hw, ih h.2⟩

theorem legal_sound {d : Site} {a : Ask} {b : Build} (h : legal d a b = true) : Legal d a b := by
  simp only [legal, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact {
    acc1 := all_sound h1 fun _ => wornOk_sound
    acc2 := all_sound h2 fun _ => wornOk_sound
    acc3 := all_sound h3 fun _ => wornOk_sound
    chest := all_sound h4 fun _ => wornOk_sound
    legs := all_sound h5 fun _ => wornOk_sound
    shield := all_sound h6 fun _ h => by simp only [Bool.and_eq_true] at h; exact ⟨wornOk_sound h.1, h.2⟩
    together := apart_sound h7
    low := fun r hr => by simpa using List.all_eq_true.mp h8 r hr
    high := fun r hr => by simpa using List.all_eq_true.mp h9 r hr
    lowEP := fun v hv => by rw [show a.lowEP = some v from hv] at h10; simpa using h10
    highEP := fun v hv => by rw [show a.highEP = some v from hv] at h11; simpa using h11
    insanity := by simpa using h12
    drawback := fun v hv => by rw [show a.drawback = some v from hv] at h13; simpa using h13 }

/-- Checks that the build is allowed, that its goal is `best`, and the certificate that nothing beats it. -/
def accept (d : Site) (a : Ask) (b : Build) (best : Rat) (c : Certificate (rulesOf d a best).length) : Bool :=
  legal d a b && goalOf d a b = best && verify d a best c

/-- **The result.** If the checker accepts, the build is allowed, and no allowed build has a higher goal. -/
theorem accept_sound {d : Site} {a : Ask} {b : Build} {best : Rat} {c : Certificate (rulesOf d a best).length}
    (h : accept d a b best c = true) : Legal d a b ∧ ∀ b', Legal d a b' → goalOf d a b' ≤ goalOf d a b := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨legal_sound h1, by rw [h2]; exact verify_sound h3⟩

end BuildProof
