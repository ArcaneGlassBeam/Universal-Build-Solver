import BuildProof
open BuildProof Lean

/-- How much of its stats Spirit gear gives, for these stat points. -/
def spiritFor (m : Json) (level points : Nat) : Except String Rat := do
  let c ← Json.at m ["constants"]
  let most := level * (← Json.nat c ["statPointsPerLevel"])
  let x := (if most = 0 then 0 else (points : Rat) /ᶠ most) *ᶠ (← Json.double c ["spiritArmor", "ratioMultiplier"])
  return min (max x (← Json.double c ["spiritArmor", "minScale"])) (← Json.double c ["spiritArmor", "maxScale"])

/-- Compares the formulas with builds that the site itself has scored. -/
def compareWithSite (data tests : System.FilePath) : IO UInt32 := do
  let file ← IO.FS.readBinFile data
  let t ← IO.ofExcept (Json.parse (← IO.FS.readFile tests))
  let mut sites : Std.HashMap Nat (Site × Json) := {}
  let mut wrong := 0
  for group in ["current", "full"] do
    let mut right := 0
    let builds ← IO.ofExcept (Json.list t [group])
    for b in builds do
      let level ← if group == "full" then IO.ofExcept (Json.nat b ["level"]) else pure 175
      if !sites.contains level then sites := sites.insert level (← IO.ofExcept (readSite file level))
      let some (d, m) := sites[level]? | pure ()
      let spirit ← IO.ofExcept <| if group == "full" then do spiritFor m level (← (← (← Json.at b ["points"]).getArrVal? 3).getNat?) else spiritFor m level 0
      let find {α : Type} (l : Array α) (share : α → Nat) (j : Json) : Option Nat := match j.getNat? with
        | .ok n => if n = 0 then none else l.findIdx? (share · = n)
        | .error _ => none
      let slot (j : Json) : Except String (Option Worn) := do
        if j.isNull then return none
        let a ← j.getArr?
        let some item := find d.items (·.share) a[0]! | throw "unknown item"
        let jewels ← (← a[5]!.getArr?).toList.mapM fun j => do
          let g ← j.getArr?
          let gem (k : Nat) : Except String Nat := match find d.gems (·.share) g[k]! with | some k => .ok k | none => .error "unknown gem"
          if group == "full" then
            let fused ← if g.size > 2 then do pure (some (Half.mk (← gem 2) (← g[3]!.getNat?))) else pure none
            return Jewel.mk ⟨← gem 0, ← g[1]!.getNat?⟩ fused
          else
            let fused ← if g.size > 1 ∧ g[1]! != 0 then do pure (some (Half.mk (← gem 1) 5)) else pure none
            return Jewel.mk ⟨← gem 0, 5⟩ fused
        return some { item, level := ← a[1]!.getNat?, enchant := find d.enchants (·.share) a[2]!, modifier := find d.modifiers (·.share) a[3]!,
                      faction := find d.factions (·.share) a[4]!, jewels }
      let slots ← IO.ofExcept ((← IO.ofExcept (Json.list b ["slots"])).mapM slot)
      let w (k : Nat) : Option Worn := (slots[k]?).join
      let build : Build := ⟨w 0, w 1, w 2, w 3, w 4, w 5⟩
      let mut ok := build.epShown d spirit == (← IO.ofExcept (Json.exact b ["ep"]))
      let want ← IO.ofExcept (Json.at b ["totals"])
      for h : k in [0:12] do
        let s : Stat := ⟨k, h.upper⟩
        let v ← IO.ofExcept (if (Json.maybe want statNames[k]!).isSome then Json.exact want [statNames[k]!] else pure 0)
        ok := ok && (build.tenths d spirit s : Rat) == v * 10
      if ok then right := right + 1 else wrong := wrong + 1
    IO.println s!"{group}: {right} of {builds.size} builds have the stats and EP that the site shows"
  return if wrong = 0 then 0 else 1

/-- Checks a certificate. The answer is `accept`, which `accept_sound` is about. -/
def checkCertificate (data file : System.FilePath) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile file
  let start ← IO.monoMsNow
  let (h, pos) ← IO.ofExcept (header 0 bytes)
  let (d, _) ← IO.ofExcept (readSite (← IO.FS.readBinFile data) h.level)
  if d.version ≠ h.version then
    IO.println s!"REFUSED: the certificate is for data {h.version}, but the file has {d.version}"
    return 1
  let (c, _) ← IO.ofExcept (certificate (rulesOf d h.ask h.best).length pos bytes)
  IO.println s!"AO Gear data {d.version}, {d.items.size} items"
  for line in Ask.words d h.ask do IO.println line
  IO.println "Build:"
  for line in Build.words d h.build do IO.println s!"  {line}"
  (← IO.getStdout).flush
  let ok := accept d h.ask h.build h.best c
  if ok then IO.println s!"VERIFIED: the build is allowed, and no allowed build has a goal above {Rat.words h.best}"
  else if !legal d h.ask h.build then IO.println "REFUSED: the build is not allowed"
  else if goalOf d h.ask h.build ≠ h.best then IO.println s!"REFUSED: the goal of the build is {Rat.words (goalOf d h.ask h.build)}, not {Rat.words h.best}"
  else IO.println "REFUSED: the certificate does not show that nothing beats the build"
  IO.println s!"{(← IO.monoMsNow) - start} ms"
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--compare", data, tests] => compareWithSite data tests
  | [data, file] => checkCertificate data file
  | _ =>
    IO.println "check_proof DATA CERTIFICATE         check a certificate from ao_solver --certificate"
    IO.println "check_proof --compare DATA TESTS     compare the formulas with builds scored by the site"
    return 2
