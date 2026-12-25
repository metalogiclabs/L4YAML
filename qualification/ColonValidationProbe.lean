import L4YAML.Scanner.Scanner
open L4YAML L4YAML.Scanner

namespace ColonProbe
structure Tally where
  liveRight : Nat := 0
  rightFailed : Nat := 0
  rightCrossed : Nat := 0
  rightNested : Nat := 0
  leftCleared : Nat := 0
  other : Nat := 0
  deriving Repr

def stepTally (sc : ScannerState) (t : Tally) : Tally :=
  match scanNextToken_preprocess sc with
  | .ok (some (p, ':')) =>
    let a := if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true } else p
    match scanNextToken_dispatchBlockIndicators a ':' with
    | .ok (some _) =>
      let same := (scanValueClearKey a).simpleKey == a.simpleKey
      let cross := match a.explicitKeyLine with | some l => l != a.line | none => false
      if !a.inFlow && decide (a.currentIndent < (a.col : Int)) then
        { t with
          liveRight := t.liveRight + 1
          rightFailed := t.rightFailed + (if same then 0 else 1)
          rightCrossed := t.rightCrossed + (if cross then 1 else 0)
          rightNested := t.rightNested + (if cross && emptyKeyNested a then 1 else 0) }
      else { t with leftCleared := t.leftCleared + (if same then 0 else 1), other := t.other + 1 }
    | _ => t
  | _ => t

def tally (rows : List String) : Tally := Id.run do
  let mut t : Tally := {}
  for r in rows do
    let mut s := (ScannerState.mk' r).emit .streamStart
    for _ in [:((r.utf8ByteSize + 1) * 4)] do
      t := stepTally s t
      match scanNextToken s with
      | .ok (some s') => s := s'
      | _ => break
  return t

def spaced (n : Nat) : String := String.ofList (List.replicate n ' ')
def nested (n : Nat) : String := String.intercalate "\n" ((List.range n).map (fun i => spaced i ++ "?"))
def rows : List String := ["", "a", ":", "a: b", "? a\n: b", "?\n :", "? :", "?\n- :", "?\n: :", "? a\n :", "? a\n: - c", "{a: b}", "? [a: b]\n: v"] ++
  ((List.range 5).flatMap fun n => (List.range 5).flatMap fun m => ["", " a", " - b", "\n", " 'v'"].map (fun suf => nested (n+1) ++ "\n" ++ spaced m ++ ":" ++ suf))
#eval tally ["?\n :"]
#eval tally rows
#guard (tally rows).rightFailed == 0
#guard (tally rows).rightCrossed > 0
#guard (tally rows).leftCleared > 0
end ColonProbe
