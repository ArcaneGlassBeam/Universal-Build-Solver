import BuildProof
open BuildProof Lean

/-- Compares the formulas with builds that the site itself has scored. -/
def compareWithSite (data tests : System.FilePath) : IO UInt32 := do
  let file ← IO.FS.readBinFile data
  let t ← IO.ofExcept (Json.parse (← IO.FS.readFile tests))
  let mut sites : Std.HashMap Nat Site := {}
  let mut wrong := 0
  for group in ["current", "full"] do
    let mut right := 0
    let builds ← IO.ofExcept (Json.list t [group])
    for b in builds do
      let level ← if group == "full" then IO.ofExcept (Json.nat b ["level"]) else pure 175
      if !sites.contains level then sites := sites.insert level (← IO.ofExcept (readSite file level)).1
      let some d := sites[level]? | pure ()
      let points ← if group == "full" then IO.ofExcept do (← Json.list b ["points"]).mapM (·.getNat?) else pure #[0, 0, 0, 0]
      let spirit := spiritScale d ⟨points[0]!, points[1]!, points[2]!, points[3]!⟩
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

/-- Checks the certificates in a file. The answer is `accept`, which `accept_sound` is about. -/
def checkCertificates (data file : System.FilePath) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile file
  let blob ← IO.FS.readBinFile data
  let mut site : Option Site := none
  let mut pos := 0
  let mut refused := 0
  repeat
    let start ← IO.monoMsNow
    let (h, next) ← IO.ofExcept (header pos bytes)
    let d ← match site.filter (·.level = h.level) with
      | some d => pure d
      | none => pure (← IO.ofExcept (readSite blob h.level)).1
    if d.version ≠ h.version then
      IO.println s!"REFUSED: the certificate is for data {h.version}, but the file has {d.version}"
      return 1
    if site.isNone then IO.println s!"AO Gear data {d.version}, {d.items.size} items"
    site := d
    let (c, next) ← IO.ofExcept (certificate d h.ask h.claim.top next bytes)
    for line in Ask.words d h.ask do IO.println line
    if let .best b k _ := h.claim then
      IO.println "Build:"
      for line in Build.words d b ++ Kit.words d k do IO.println s!"  {line}"
    (← IO.getStdout).flush
    if accept d h.ask h.claim c then
      let claim := match h.claim with
        | .best _ _ v => s!"the build is allowed, and no allowed build has a goal above {Rat.about v}"
        | .atMost v => s!"no allowed build has a goal above {Rat.about v}"
        | .impossible => "no build meets these rules"
      IO.println s!"VERIFIED: {claim}"
    else
      refused := refused + 1
      let why := match h.claim with
        | .best b k v =>
          if !legal d h.ask b k then "the build is not allowed"
          else if goalOf d h.ask b ≠ v then s!"the goal of the build is {Rat.about (goalOf d h.ask b)}, not {Rat.about v}"
          else "the certificate does not show that nothing beats the build"
        | .atMost v => s!"the certificate does not show that no allowed build has a goal above {Rat.about v}"
        | .impossible => "the certificate does not show that no build meets these rules"
      IO.println s!"REFUSED: {why}"
    IO.println s!"{(← IO.monoMsNow) - start} ms"
    pos := next
    if finished bytes pos then break
  return if refused = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--compare", data, tests] => compareWithSite data tests
  | [data, file] => checkCertificates data file
  | _ =>
    IO.println "check_proof DATA CERTIFICATE         check what is in a file from ao_solver --certificate"
    IO.println "check_proof --compare DATA TESTS     compare the formulas with builds scored by the site"
    return 2
