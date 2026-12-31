import BuildProof.Answer
import BuildProof.Read
/-!
# Reading a certificate

A certificate is a text of words with spaces between them. `certificate.hpp` in the solver writes it. Items, enchants and
the like are numbers of entries in the site's data. Nothing is proved here: `check_proof` prints what it has read and
accepted, in words.
-/

namespace BuildProof

/-- What comes before the prices: the question and the claim. -/
structure Header where
  version : String
  level : Nat
  ask : Ask
  claim : Claim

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

/-- Is there nothing left but spaces? -/
partial def finished (bytes : ByteArray) (k : Nat) : Bool := if h : k < bytes.size then bytes[k] ≤ 32 && finished bytes (k + 1) else true

def expect (s : String) : Words Unit := do
  let w ← word
  if w ≠ s then throw s!"expected {s}, not {w}"
/-- A whole number, without a detour through a text, because there can be millions of them. -/
partial def int : Words Int := do
  let bytes ← read
  let rec skip (k : Nat) : Nat := if h : k < bytes.size then if bytes[k] ≤ 32 then skip (k + 1) else k else k
  let rec digits (k n : Nat) : Nat × Nat := if h : k < bytes.size then
      if 48 ≤ bytes[k] && bytes[k] ≤ 57 then digits (k + 1) (n * 10 + (bytes[k].toNat - 48)) else (k, n)
    else (k, n)
  let start := skip (← get)
  let minus := bytes[start]? = some 45
  let first := if minus then start + 1 else start
  let (stop, n) := digits first 0
  if first = stop || (bytes[stop]?.any (32 < ·)) then throw s!"expected a whole number, not {← word}"
  set stop
  return if minus then -(n : Int) else n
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
  if (← nat) ≠ 4 then throw "this certificate has another format"
  let version ← field "data" word
  let level ← field "level" nat
  let limit : Words (Stat × Rat) := do return (← stat, ← fraction)
  let ask : Ask := {
    goal := ← field "goal" (times limit), goalEP := ← field "goalEP" fraction
    low := ← field "low" (times limit), high := ← field "high" (times limit)
    lowEP := ← field "lowEP" (maybe fraction), highEP := ← field "highEP" (maybe fraction)
    shields := ← field "shields" flag, insanity := ← field "insanity" nat, warded := ← field "warded" flag
    drawback := ← field "drawback" (maybe fraction), tier := ← field "tier" nat, ban := ← field "ban" (times nat)
    force := ← field "force" (times (times nat)), classGear := ← field "class-gear" flag
    magics := ← field "magics" (maybe (times nat)), styles := ← field "styles" (maybe (times nat)) }
  let points : Words Points := do return ⟨← nat, ← nat, ← nat, ← nat⟩
  let kit : Words Kit := do return ⟨← field "points" points, ← field "with-magics" (times nat), ← field "with-styles" (times nat)⟩
  let slot := field "slot" (maybe worn)
  let build : Words Build := do return ⟨← slot, ← slot, ← slot, ← slot, ← slot, ← slot⟩
  match ← field "claim" word with
  | "best" => do let v ← fraction; let k ← kit; return { version, level, ask, claim := .best (← build) k v }
  | "at-most" => return { version, level, ask, claim := .atMost (← fraction) }
  | "impossible" => return { version, level, ask, claim := .impossible }
  | w => throw s!"unknown claim {w}"

def row (K : Nat) : Words (Row K) := do
  let mut out := #[]
  for _ in [0:K] do out := out.push (← int)
  if h : out.size = K then return ⟨out, h⟩ else throw "a row is too short"

/-- `p`: prices, `x`: prices that close the case, `w`: a piece is worn, `b`: the same, and it is worth it to look at both cases
at the same time, `u`: known jewels, `l`: the last slot, `s`: a way to fill it that the prices leave, `f`: the sockets of a
piece, `o`: a way to fill them, `r`: nothing is left. -/
partial def tree : Words Tree := do
  match ← word with
  | "p" => return .price (← nat) (← tree)
  | "x" => return .price (← nat) .rest
  | "w" => return .wear (← nat) (← nat) (← tree) (← tree)
  | "b" => return .fork (← tree)
  | "u" => return .use (← nat)
  | "l" => return .last (← times nat) (← tree)
  | "s" => return .set (← times nat) (← tree) (← tree)
  | "f" => return .fill (← nat) (← flag) (← times nat) (← tree)
  | "o" => return .row (← tree) (← tree)
  | "r" => return .rest
  | w => throw s!"unknown step {w}"

def count (K : Nat) : Words (Count K) := do
  let rule ← nat
  if h : rule < K then return ⟨⟨rule, h⟩, ← int, ← int, ← int⟩ else throw s!"there is no rule {rule}"

/-- `p`, `x`: as above, `g`: with a jewel and without it. -/
partial def gems (K : Nat) : Words (Gems K) := do
  match ← word with
  | "p" => return .price (← row K) (← times (count K)) (← gems K)
  | "x" => return .price (← row K) (← times (count K)) .stop
  | "g" => return .gem (← nat) (← gems K) (← gems K)
  | w => throw s!"unknown step {w}"

def piecework (d : Site) (K : Nat) : Words (Piecework K) := do
  if (← field "rules" nat) ≠ K then throw s!"there are {K} rules, but the certificate has another number of prices"
  let price ← field "first" (row K)
  expect "best-pieces"
  let chest ← int
  let legs ← int
  let shield ← int
  expect "best-accessories"
  let key : Words Nat := do return ((← maybe nat).bind (d.items[·]?)).elim 0 keyOf
  let m1 ← int
  let f1 ← key
  let m2 ← int
  let f2 ← key
  return { price, chest, legs, shield, accessories := ⟨f1, f2, m1, m2, ← int⟩, slack := ← field "slack" int,
           prices := (← field "prices" (times (row K))).toArray, jewels := ← field "jewels" (times do return (⟨← row K, ← nat⟩, ← gems K)), tree := ← field "pieces" tree }

def parts (d : Site) : (sets : List (List Rule)) → Words (Parts sets)
  | [] => return ()
  | r :: l => return (← piecework d r.length, ← parts d l)

def certificate (d : Site) (a : Ask) (top : Option Rat) : Words (Certificate d a top) := do
  let always ← field "always" flag
  let sets := ruleSets d a top always
  if (← field "parts" nat) ≠ sets.length then throw s!"there are {sets.length} sets of rules, but the certificate has another number of parts"
  let out ← parts d sets
  expect "end"
  return ⟨always, out⟩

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

/-- The same, with the closest number with two decimals after a fraction. -/
def Rat.about (x : Rat) : String :=
  if (x * 1000000).den = 1 then Rat.words x else s!"{Rat.words x} (about {Rat.words ((x * 100 + 1/2).floor / 100)})"

def Stat.word (s : Stat) : String := statNames[s]!

def Ask.words (d : Site) (a : Ask) : List String :=
  let sum (l : List String) := " + ".intercalate l
  let some_ (l : List String) := if l.isEmpty then "none" else sum l
  let part (w : Rat) (name : String) := if w = 1 then name else s!"{Rat.words w} x {name}"
  let goal := a.goal.map (fun g => part g.2 (Stat.word g.1)) ++ if a.goalEP = 0 then [] else [part a.goalEP "EP"]
  let rules := a.low.map (fun r => s!"{Stat.word r.1} at least {Rat.words r.2}") ++ a.high.map (fun r => s!"{Stat.word r.1} at most {Rat.words r.2}")
    ++ (a.lowEP.toList.map fun v => s!"EP above {Rat.words v}") ++ (a.highEP.toList.map fun v => s!"EP at most {Rat.words v}")
    ++ [s!"insanity at most {a.insanity}" ++ if a.warded then " after warding" else "",
        match a.drawback with | some v => s!"drawback at most {Rat.words v}" | none => "any drawback",
        if a.shields then "shields allowed" else "no shields", if a.classGear then "class gear allowed" else "no class gear", s!"jewels up to tier {a.tier + 1} of {d.tiers}"]
    ++ (a.magics.toList.map fun l => "magics: " ++ some_ (l.map (d.magics.getD · "?"))) ++ (a.styles.toList.map fun l => "styles: " ++ some_ (l.map (d.styles.getD · "?")))
    ++ (a.force.map fun l => "with " ++ (match l with | [] => "nothing" | k :: _ => (d.items[k]?.map (·.name)).getD "?") ++ if l.length > 1 then s!" or {l.length - 1} more" else "")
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

def Kit.words (d : Site) (k : Kit) : List String :=
  let uses := k.magics.map (d.magics.getD · "?") ++ k.styles.map (d.styles.getD · "?")
  if uses.isEmpty && k.points.spent = 0 then [] else
    [s!"For a {classOf d k.points} with {k.points.magic} Magic, {k.points.strength} Strength, {k.points.weapons} Weapons, {k.points.spirit} Spirit"
      ++ if uses.isEmpty then "" else ": " ++ ", ".intercalate uses]

def Build.words (d : Site) (b : Build) : List String :=
  let stats := (List.finRange 12).filterMap fun s => let t := b.total d s; if t = 0 then none else some s!"{Stat.word s} {Rat.words (t / 10)}"
  b.worn.map (Worn.words d) ++ [", ".intercalate (stats ++ [s!"EP {Rat.words (b.epShown d d.spiritMax)}"])]

end BuildProof
