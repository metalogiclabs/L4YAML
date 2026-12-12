import Tests.AdversarialInstantiation
open L4YAML L4YAML.Scanner Tests.AdversarialInstantiation
set_option maxHeartbeats 10000000
namespace Check624
def stopAt (ts : Array (Positioned YamlToken)) (c : Int) : Option Nat :=
  (List.range ts.size).reverse.find? fun j =>
    (ts[j]!.val == .key || ts[j]!.val == .value) && (ts[j]!.pos.col : Int) <= c
def own : List String :=
  ["?\n- a\n: v", "- ? - a\n  : b", "k:\n- ? a\n  : &p b\n- c", "- k: &p\n- v", "? - a\n  - b\n: &p x\n",
   "- - k: &p v", "- a\n- k: &p\n    v\n- b", "- - a\n  - k: !t v\n- c", "k:\n- j: &p x\n- y", "- ?\n  - a\n  : &p b\n- c",
   "- : &p x\n- y", "k:\n- : !t\n- y"]

def rows220 : List String := (P217.rows ++ own).eraseDups
namespace P224
/-! **Priority 224 (item 624): what a `:` / `?` step writes, by the scanner's own branch.**  The
dispatch state `s` (after the preprocess) of every block `:` / `?` step, classed by the branch
`scanValue` / `scanKey` takes: `Q` a `?`; `K` a `:` whose key is saved at the cursor; `I` a `:`
with a key behind it; `P` an `I` with a property behind the key's slot; `E` a `:` with no key
under a pending `?`; `Qc` / `Kc` behind an indicator on the line; `N` no key and no `?`.
A tally, not a proof.  Predictions X1–X8: item 624. -/
open L4YAML L4YAML.Scanner

def own : List String :=
  [": a", ": a\n: b", "k:\n  : v", "- : a", "- : a\n  : b", "- - : v", "? : x", "? a\n  : x",
   "? earth: blue\n  : x", "- ? a\n    : b", "- ? a\n  : b", "? - a\n  : b", "- &p k: v", "!t k: v",
   "k:\n  - : v", "? a\n: b\n: c", "- ? : x"]

def rows : List String := (rows220 ++ own).eraseDups

def classOf (s : ScannerState) (c : Char) : String := Id.run do
  let prev : Option (Positioned YamlToken) :=
    match (List.range s.tokens.size).reverse.find?
        (fun (i : Nat) => !(s.tokens[i]!.val == YamlToken.placeholder)) with
    | some i => some s.tokens[i]!
    | none => none
  let compact : Bool := match prev with
    | some p => (p.val == .blockEntry || p.val == .key || p.val == .value) && p.pos.line == s.line
    | none => false
  if c == '?' then return (if compact then "Qc" else "Q")
  let kc := scanValueClearKey s
  if kc.simpleKey.possible then
    let nx : Option YamlToken :=
      match (List.range s.tokens.size).find?
          (fun (i : Nat) => decide (kc.simpleKey.tokenIndex + 1 < i) &&
            !(s.tokens[i]!.val == YamlToken.placeholder)) with
      | some i => some s.tokens[i]!.val
      | none => none
    let props : Bool := match nx with
      | some (.anchor _) => true
      | some (.tag _ _) => true
      | _ => false
    if kc.simpleKey.pos.offset == s.offset then return (if compact then "Kc" else "K")
    return (if props then "P" else "I")
  if kc.explicitKeyLine.isSome then return "E"
  return "N"

/-- Per class: steps, pushes one mapping level, keeps the stack, neither, keeps with the entry
off `currentIndent`, top not a mapping after, keeps on `currentIndent` under a non-mapping, stop
is the last token, stop is the `.key` the step writes, another stop, a `-` behind the stop,
`currentIndent` after off the entry, `G` true after, key slot out of bounds, a token behind the
slot off the key's line or left of the key. -/
def tally : List (String × List Nat) := Id.run do
  let mut m : List (String × List Nat) := []
  for r in rows do
    match P107.stepsOf r with
    | some sts =>
      for (pre, post) in sts do
        match scanNextToken_preprocess pre with
        | .ok (some (sp, c)) =>
          let s := if sp.allowDirectives then
            { sp with allowDirectives := false, documentEverStarted := true } else sp
          if (c == ':' || c == '?') && !s.inFlow &&
              (post.tokens.back?.map (·.val) == some .value ||
               post.tokens.back?.map (·.val) == some .key) then
            let kc := scanValueClearKey s
            let hasKey := c == ':' && kc.simpleKey.possible
            let ecol : Int := if hasKey then (kc.simpleKey.pos.col : Int) else (s.col : Int)
            let push := post.indents.size == s.indents.size + 1 &&
              post.indents.pop == s.indents && post.indents.back?.map (·.isSequence) == some false
            let keep := post.indents == s.indents
            let on := ecol == s.currentIndent
            let b := fun (x : Bool) => if x then 1 else 0
            let n := post.tokens.size
            let stop := stopAt post.tokens post.currentIndent
            let stopNew := stop == some (n - 1)
            let stopKey := hasKey && stop == some (kc.simpleKey.tokenIndex + 1) &&
              post.tokens[kc.simpleKey.tokenIndex + 1]!.val == .key
            let behind : Bool := match stop with
              | some j => (List.range n).any fun i => decide (j < i) && post.tokens[i]!.val == .blockEntry
              | none => true
            let row := [1, b push, b keep, b (!push && !keep), b (keep && !on),
              b (post.indents.back?.map (·.isSequence) != some false),
              b (keep && on && s.indents.back?.map (·.isSequence) != some false),
              b stopNew, b (!stopNew && stopKey), b (!stopNew && !stopKey), b behind,
              b (post.currentIndent != ecol), b (P217.G post post.currentIndent),
              b (hasKey && !(kc.simpleKey.tokenIndex + 1 < s.tokens.size)),
              b (hasKey && (List.range s.tokens.size).any fun (i : Nat) =>
                decide (kc.simpleKey.tokenIndex + 1 < i) && !(s.tokens[i]!.val == YamlToken.placeholder) &&
                !(s.tokens[i]!.pos.line == kc.simpleKey.pos.line && kc.simpleKey.pos.col ≤ s.tokens[i]!.pos.col))]
            let k := classOf s c
            m := match m.find? (·.1 == k) with
              | some _ => m.map fun (k', r') =>
                  if k' == k then (k', List.zipWith (· + ·) r' row) else (k', r')
              | none => m ++ [(k, row)]
        | _ => pure ()
    | none => pure ()
  return m
#guard tally ==
  [("I", [162, 145, 17, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0]),
   ("K", [34, 24, 10, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0]),
   ("Q", [36, 36, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0]),
   ("E", [29, 0, 29, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0]),
   ("Qc", [8, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]),
   ("Kc", [10, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]),
   ("P", [6, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0])]
/-- The three rows the scanner refuses: a `:` deeper than its `?`. -/
def g2 : Bool :=
  (own.filter fun r => (scanFiltered r).toOption.isNone) ==
    ["? a\n  : x", "- ? a\n    : b", "? - a\n  : b"]
#guard g2
def g1 : Bool :=
  tally.all fun (_, r) => r[1]! + r[2]! == r[0]! && r[7]! + r[8]! == r[0]! &&
    (List.range 15).all fun i => i ≤ 2 || i == 7 || i == 8 || r[i]! == 0
end P224
def replay : List (String × Nat) := Id.run do
  let mut counts := []
  for r in P224.rows do
    let some steps := P107.stepsOf r | continue
    for (pre, post) in steps do
      let .ok (some (s, ':')) := scanNextToken_preprocess pre | continue
      if s.inFlow || post.tokens.back?.map (·.val) != some .value then continue
      let k := s.simpleKey
      let cls := P224.classOf s ':'
      if cls != "I" && cls != "P" then continue
      let j := k.tokenIndex + 1
      let clear := fun (ts : Array (Positioned YamlToken)) =>
        j < ts.size && !((ts.extract (j+1) ts.size).any fun a => a.val == .blockEntry)
      let ok := k.possible && k.pos.line == s.line && k.pos.offset != s.offset &&
        clear s.tokens && clear post.tokens && post.tokens[j]!.val == .key &&
        post.tokens[j]!.pos.col == k.pos.col && !sameIndentSequenceOpen post.tokens k.pos.col
      counts := P111.bumpS counts (if ok then cls else "failed")
  return counts
#eval replay
#guard replay == [("I",162), ("P",6)]
end Check624
