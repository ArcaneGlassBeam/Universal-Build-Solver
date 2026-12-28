import BuildProof.Answer
import BuildProof.Read
/-!
# Reading a certificate

A certificate is a text of words with spaces between them. `certificate.hpp` in the solver writes it. Items, enchants and
the like are numbers of entries in the site's data. Nothing is proved here: `check_proof` prints what it has read and
accepted, in words.
-/

namespace BuildProof

/-- What comes before the prices: the question and the answer. -/
structure Header where
  version : String
  level : Nat
  ask : Ask
  best : Rat
  build : Build

abbrev Words := StateT Nat (ReaderT ByteArray (Except String))

/-- The next word. -/
partial def word : Words String := do
  let bytes ← read
  let rec skip (k : Nat) : Nat := if h : k < bytes.size then if bytes[k] ≤ 32 then skip (k + 1) else k else k
  let rec stop (k : Nat) : Nat := if h : k < bytes.size then if bytes[k] ≤ 32 then k else stop (k + 1) else k
  let from_ := skip (← get)
  let to := stop from_
  if from_ = to then throw "the certificate is cut short"
  set to
  match String.fromUTF8? (bytes.extract from_ to) with
  | some s => return s
  | none => throw "the certificate is damaged"

def expect (s : String) : Words Unit := do
  let w ← word
  if w ≠ s then throw s!"expected {s}, not {w}"
def int : Words Int := do
  let w ← word
  match w.toInt? with
  | some n => return n
  | none => throw s!"expected a whole number, not {w}"
def nat : Words Nat := do
  let n ← int
  if n < 0 then throw s!"expected a number that is not negative, not {n}" else return n.toNat
def fraction : Words Rat := do
  let w ← word
  match w.splitOn "/" with
  | [n, d] => match n.toInt?, d.toNat? with
    | some n, some d => if d = 0 then throw s!"division by zero: {w}" else return (n : Rat) / d
    | _, _ => throw s!"expected a fraction, not {w}"
  | _ => throw s!"expected a fraction, not {w}"
def stat : Words Stat := do
  let n ← nat
  if h : n < 12 then return ⟨n, h⟩ else throw s!"there is no stat {n}"
def flag : Words Bool := do return (← nat) ≠ 0
def times (one : Words α) : Words (List α) := do
  let mut out := #[]
  for _ in [0:← nat] do out := out.push (← one)
  return out.toList
/-- `-` stands for nothing. -/
def maybe (one : Words α) : Words (Option α) := do
  let pos ← get
  if (← word) = "-" then return none
  set pos
  some <$> one
def field (name : String) (one : Words α) : Words α := do expect name; one

def half : Words Half := do return ⟨← nat, ← nat⟩
def worn : Words Worn := do
  let item ← nat
  return { item, level := ← nat, enchant := ← maybe nat, modifier := ← maybe nat, faction := ← maybe nat, jewels := ← times do return ⟨← half, ← maybe half⟩ }

def header : Words Header := do
  expect "certificate"
  if (← nat) ≠ 1 then throw "this certificate has another format"
  let version ← field "data" word
  let level ← field "level" nat
  let limit : Words (Stat × Rat) := do return (← stat, ← fraction)
  let ask : Ask := {
    goal := ← field "goal" (times limit), goalEP := ← field "goalEP" fraction
    low := ← field "low" (times limit), high := ← field "high" (times limit)
    lowEP := ← field "lowEP" (maybe fraction), highEP := ← field "highEP" (maybe fraction)
    shields := ← field "shields" flag, insanity := ← field "insanity" nat, warded := ← field "warded" flag
    drawback := ← field "drawback" (maybe fraction), tier := ← field "tier" nat, ban := ← field "ban" (times nat) }
  let best ← field "best" fraction
  let slot := field "slot" (maybe worn)
  return { version, level, ask, best, build := ⟨← slot, ← slot, ← slot, ← slot, ← slot, ← slot⟩ }

def row (K : Nat) : Words (Row K) := do
  let mut out := #[]
  for _ in [0:K] do out := out.push (← int)
  if h : out.size = K then return ⟨out, h⟩ else throw "a row is too short"

/-- `e`: empty, `p`: prices, `t`: thin, `c`: a candidate, `g`: a gem. -/
partial def tree (K : Nat) : Words (Tree K) := do
  match ← word with
  | "e" => return .empty
  | "p" => return .price (← row K) (← tree K)
  | "t" => return .thin (← tree K)
  | "c" => return .cand (← nat) (← nat) (← tree K) (← tree K)
  | "g" => return .gem (← nat) (← tree K) (← tree K)
  | w => throw s!"unknown step {w}"

def certificate (K : Nat) : Words (Certificate K) := do
  if (← field "rules" nat) ≠ K then throw s!"there are {K} rules, but the certificate has another number of prices"
  let price ← field "prices" (row K)
  expect "best-pieces"
  let chest ← int; let legs ← int; let shield ← int; let amulet ← int; let helmet ← int; let other ← int
  let top : Group → Int := fun | .chest => chest | .legs => legs | .shield => shield | .amulet => amulet | .helmet => helmet | .other => other
  let slack ← field "slack" int
  let t00 ← field "cases" (tree K); let t10 ← field "cases" (tree K); let t01 ← field "cases" (tree K); let t11 ← field "cases" (tree K)
  expect "end"
  return ⟨price, top, slack, fun amulet helmet => if amulet then if helmet then t11 else t10 else if helmet then t01 else t00⟩

/-! ## In words -/

/-- A number with up to `n` decimals, if that is exact. -/
def Rat.words (x : Rat) (n : Nat := 6) : String := Id.run do
  for k in [0:n + 1] do
    let y := x * (10 ^ k : Nat)
    if y.den = 1 then
      let digits := toString y.num.natAbs
      let digits := "".pushn '0' (k + 1 - digits.length) ++ digits
      let sign := if y.num < 0 then "-" else ""
      if k = 0 then return sign ++ digits
      return sign ++ (digits.dropEnd k).toString ++ "." ++ (digits.takeEnd k).toString
  return s!"{x.num}/{x.den}"

def Stat.word (s : Stat) : String := statNames[s]!

def Ask.words (d : Site) (a : Ask) : List String :=
  let sum (l : List String) := " + ".intercalate l
  let part (w : Rat) (name : String) := if w = 1 then name else s!"{Rat.words w} x {name}"
  let goal := a.goal.map (fun g => part g.2 (Stat.word g.1)) ++ if a.goalEP = 0 then [] else [part a.goalEP "EP"]
  let rules := a.low.map (fun r => s!"{Stat.word r.1} at least {Rat.words r.2}") ++ a.high.map (fun r => s!"{Stat.word r.1} at most {Rat.words r.2}")
    ++ (a.lowEP.toList.map fun v => s!"EP above {Rat.words v}") ++ (a.highEP.toList.map fun v => s!"EP at most {Rat.words v}")
    ++ [s!"insanity at most {a.insanity}" ++ if a.warded then " after warding" else "",
        match a.drawback with | some v => s!"drawback at most {Rat.words v}" | none => "any drawback",
        if a.shields then "shields allowed" else "no shields", "no class gear", s!"jewels up to tier {a.tier + 1} of {d.tiers}"]
    ++ if a.ban.isEmpty then [] else [s!"{a.ban.length} items banned"]
  [s!"Goal: most {sum goal}, player level {d.level}", s!"Rules: {", ".intercalate rules}"]

def Worn.words (d : Site) (w : Worn) : String :=
  let name {α : Type} (l : Array α) (f : α → String) (k : Nat) : String := (l[k]?.map f).getD "?"
  let gem (h : Half) := name d.gems (·.name) h.gem ++ if h.tier + 1 = d.tiers then "" else s!" (tier {h.tier + 1})"
  let jewel (j : Jewel) := gem j.main ++ match j.fused with | some h => "-" ++ gem h | none => ""
  let some_ (l : List String) (none : String) := if l.isEmpty then none else " + ".intercalate l
  s!"{name d.items (·.name) w.item} (L{w.level}) | {some_ (w.enchant.toList.map (name d.enchants (·.name))) "no enchant"} | " ++
  s!"{some_ (w.modifier.toList.map (name d.modifiers (·.name)) ++ w.faction.toList.map (name d.factions (·.name))) "no modifier"} | " ++
  s!"{if w.jewels.isEmpty then "no jewels" else ", ".intercalate (w.jewels.map jewel)}"

def Build.words (d : Site) (b : Build) : List String :=
  let stats := (List.finRange 12).filterMap fun s => let t := b.total d s; if t = 0 then none else some s!"{Stat.word s} {Rat.words (t / 10)}"
  b.worn.map (Worn.words d) ++ [", ".intercalate (stats ++ [s!"EP {Rat.words (b.epShown d 1)}"])]

end BuildProof
