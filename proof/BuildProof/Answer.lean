import BuildProof.Check
/-!
# The answer itself

`verify_sound` says that nothing beats a number. `accept` also checks that the build in the certificate, if there is one, is
allowed and reaches that number, so `accept_sound` says that this build is the best one.
-/

namespace BuildProof

def halfOk (d : Site) (a : Ask) (h : Half) : Bool := h.gem < d.gems.size && h.tier ≤ a.tier
def jewelOk (d : Site) (a : Ask) (j : Jewel) : Bool := halfOk d a j.main && j.fused.all (halfOk d a)

def wornOk (d : Site) (a : Ask) (kind : Kind) (w : Worn) : Bool :=
  (d.items[w.item]?.any fun it => it.kind = kind && (it.gear = .normal || a.classGear) && w.item ∉ a.ban && levelOk d it w.level &&
    w.modifier.all (· ∈ it.modifiers) && w.faction.all (· ∈ it.factions) &&
    w.jewels.length ≤ it.sockets + if w.modifier = some d.gilded then 1 else 0) &&
  w.enchant.all (fun e => e < d.enchants.size && kind ≠ .shield) &&
  (!w.modifier.isSome || !w.faction.isSome || w.modifier = some d.atlantean) && w.jewels.all (jewelOk d a)

def together (d : Site) (v w : Worn) : Bool := familyOf d v ≠ familyOf d w && (subOf d v = .plain || subOf d v ≠ subOf d w)

def apart (d : Site) : List Worn → Bool
  | [] => true
  | v :: l => l.all (together d v) && apart d l

def suits (magics styles : List Nat) (it : Item) : Bool :=
  (it.gear ≠ .arcanium || !it.template || magics.isEmpty) && it.magic.all (· ∈ magics) &&
  (it.gear ≠ .strength || !it.template || styles.isEmpty) && it.style.all (· ∈ styles)

/-- Can someone with this kit wear the build? -/
def kitOk (d : Site) (a : Ask) (b : Build) (k : Kit) : Bool :=
  let slots := abilitySlots d (classOf d k.points)
  k.points.spent ≤ d.level * d.pointsPerLevel && k.magics.length ≤ slots.1 && k.styles.length ≤ slots.2 &&
  a.magics.all (k.magics = ·) && a.styles.all (k.styles = ·) &&
  b.worn.all fun w => d.items[w.item]?.all fun it => suits k.magics k.styles it && (it.gear ≠ .spirit || spiritScale d k.points = d.spiritMax)

/-- Is this build allowed? -/
def legal (d : Site) (a : Ask) (b : Build) (k : Kit) : Bool :=
  b.acc1.all (wornOk d a .accessory) && b.acc2.all (wornOk d a .accessory) && b.acc3.all (wornOk d a .accessory) &&
  b.chest.all (wornOk d a .chest) && b.legs.all (wornOk d a .legs) && b.shield.all (fun w => wornOk d a .shield w && a.shields) &&
  apart d b.accessories && a.low.all (fun r => r.2 ≤ b.total d r.1 / 10) && a.high.all (fun r => (b.total d r.1 / 10 : Rat) ≤ r.2) &&
  a.lowEP.all (· < b.epShown d d.spiritMax) && a.highEP.all (b.epShown d d.spiritMax ≤ ·) &&
  (b.worn.map fun w => slotTenths d w d.spiritMax Stat.insanity).sum
    - (if a.warded then (b.worn.map fun w => slotTenths d w d.spiritMax Stat.warding).sum else 0) ≤ 10 * a.insanity &&
  a.drawback.all ((b.total d Stat.drawback / 10 : Rat) ≤ ·) &&
  a.force.all (fun l => b.worn.any (·.item ∈ l)) && kitOk d a b k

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
    refine ⟨it, rfl, i1, by simpa using i2, i3, levelOk_iff.mp i4, fun m hm => ?_, fun f hf => ?_, i7⟩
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

theorem suits_sound {magics styles : List Nat} {it : Item} (h : suits magics styles it = true) : Suits magics styles it := by
  simp only [suits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun e t => ?_, fun m hm => ?_, fun e t => ?_, fun s hs => ?_⟩
  · simpa [e, t] using h1
  · rw [show it.magic = some m from hm] at h2; simpa using h2
  · simpa [e, t] using h3
  · rw [show it.style = some s from hs] at h4; simpa using h4

theorem kitOk_sound {d : Site} {a : Ask} {b : Build} {k : Kit} (h : kitOk d a b k = true) : KitOk d a b k := by
  simp only [kitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun l hl => ?_, fun l hl => ?_, fun w hw it hi => ?_⟩
  · rw [show a.magics = some l from hl] at h4; simpa using h4
  · rw [show a.styles = some l from hl] at h5; simpa using h5
  · have h := h6 w hw
    rw [show d.items[w.item]? = some it from hi, Option.all_some, Bool.and_eq_true] at h
    exact ⟨suits_sound h.1, fun e => by simpa [e] using h.2⟩

theorem legal_sound {d : Site} {a : Ask} {b : Build} {k : Kit} (h : legal d a b k = true) : Legal d a b := by
  simp only [legal, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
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
    drawback := fun v hv => by rw [show a.drawback = some v from hv] at h13; simpa using h13
    force := fun l hl => by
      obtain ⟨w, hw, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h14 l hl)
      exact ⟨w, hw, by simpa using h⟩
    kit := ⟨k, kitOk_sound h15⟩ }

/-- Checks a claim: with a build, that it is allowed for a player with this kit and has this goal, and always the certificate
that nothing beats the number. -/
def accept (d : Site) (a : Ask) (claim : Claim) (c : Certificate d a claim.top) : Bool :=
  (match claim with | .best b k v => legal d a b k && goalOf d a b = v | _ => true) && verify d a claim.top c

/-- **The result.** If the checker accepts a claim, it is true. -/
theorem accept_sound {d : Site} {a : Ask} {claim : Claim} {c : Certificate d a claim.top} (h : accept d a claim c = true) : claim.True d a := by
  unfold accept at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have below {v : Rat} (e : claim.top = some v) (b : Build) (legal : Legal d a b) : goalOf d a b ≤ v :=
    Rat.not_lt.mp fun more => verify_sound h2 legal fun w hw => by rw [e] at hw; cases hw; exact more
  match claim with
  | .best b k v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨legal_sound h1.1, h1.2, below rfl⟩
  | .atMost v => exact below rfl
  | .impossible => exact fun b legal => verify_sound h2 legal fun _ h => nomatch h

end BuildProof
