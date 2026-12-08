import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

open L4YAML L4YAML.Scanner

/- Native scanner/parser control.  A runtime explicit-colon observation does
not identify which proof producer was selected by StreamAccum. -/
def widths (s : ScannerState) : List (Int × Bool) :=
  s.indents.toList.map fun e => (e.column, e.isSequence)

def mapWidths (s : ScannerState) : List Int :=
  s.indents.toList.filterMap fun e =>
    if !e.isSequence && decide (0 ≤ e.column) then some e.column else none

def indent (n : Nat) : String := String.ofList (List.replicate n ' ')

def mapPrefix (d : Nat) : String :=
  String.join ((List.range d).map fun i =>
    indent (2*i) ++ "outer" ++ toString i ++ ":\n")

def questionPrefix (d : Nat) : String :=
  String.join ((List.range d).map fun i => indent (2*i) ++ "?\n")

def valueBody (n : Nat) (kind : Nat) : String :=
  match kind with
  | 0 => ": - a\n"
  | 1 => ":\n" ++ indent (n+2) ++ "- a\n"
  | 2 => ": -\n"
  | 3 => ":\n" ++ indent (n+2) ++ "-\n"
  | _ => ": a\n"

def controls : List (String × String) := Id.run do
  let mut out := []
  for d in List.range 5 do
    for k in List.range (d+1) do
      for kind in List.range 5 do
        let n := 2*d
        let p := mapPrefix d ++ indent n ++ "? key\n" ++ indent n ++ valueBody n kind
        out := (s!"map-question-d{d}-k{k}-style{kind}",
          p ++ indent (2*k) ++ "? sibling\n" ++ indent (2*k) ++ ": w\n") :: out
        if k < d then
          let q := questionPrefix d ++ indent n ++ "? key\n" ++ indent n ++ valueBody n kind
          let outerValues := String.join ((List.range (k+1)).reverse.map fun i =>
            indent (2*i) ++ ": w\n")
          out := (s!"open-key-colon-d{d}-k{k}-style{kind}", q ++ outerValues) :: out
          out := (s!"open-key-question-d{d}-k{k}-style{kind}",
            q ++ indent (2*k) ++ "? sibling\n" ++ outerValues) :: out
  out := ("negative-mismatched", "root:\n  ? key\n  : - a\n ? sibling\n: w\n") :: out
  return out.reverse

def traceCase (name input : String) : IO (Nat × Nat × Nat × Nat) := do
  let ok := (scan input).isOk && (L4YAML.TokenParser.parseYaml input).isOk
  let mut origin : Option (Nat × List Int) := none
  let mut sawSequence := false
  let mut origins : Nat := 0
  let mut poppedQuestions : Nat := 0
  let mut poppedColons : Nat := 0
  let mut state := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input
  IO.println s!"case={name};accepted={ok};input={repr input}"
  if !ok then
    return (0, 0, 0, 0)
  for _ in List.range ((input.utf8ByteSize+1)*4) do
    match scanNextToken state with
    | .error _ => throw (IO.userError s!"accepted input had step error: {name}")
    | .ok none => break
    | .ok (some after) =>
      match scanNextToken_preprocess state with
      | .ok (some (prep,ch)) =>
        let active := if prep.allowDirectives then
          {prep with allowDirectives:=false, documentEverStarted:=true} else prep
        let explicit := ch == ':' && !active.inFlow &&
          !(scanValueClearKey active).simpleKey.possible && active.explicitKeyLine.isSome
        if let some (n, lower) := origin then
          -- Require the same lower mapped width to be present immediately
          -- before the pop, and the preprocessed top to be that mapping.
          let col : Int := prep.col
          let isLower := decide (col < (n : Int)) && lower.contains col &&
            (mapWidths state).contains col
          let isMapTop := match prep.indents.back? with
            | some e => !e.isSequence && e.column == col
            | none => false
          let liveSeq := (widths state).any fun e => e.2 && decide (col < e.1)
          if sawSequence && liveSeq && isLower && isMapTop &&
              widths state != widths prep && !prep.inFlow &&
              (ch == '?' || ch == ':') then
            IO.println s!"demand={name};birth={n};landing={prep.col};indicator={ch};lower={repr lower};before={repr (widths state)};landed={repr (widths prep)};offset={prep.offset}"
            if ch == '?' then poppedQuestions := poppedQuestions + 1
            else poppedColons := poppedColons + 1
            origin := none
          else if !(lower.all fun w => (mapWidths after).contains w) then
            origin := none
        if explicit && widths active == widths after then
          let lower := (mapWidths after).filter fun w => decide (w < (prep.col : Int))
          if !lower.isEmpty then
            origins := origins + 1
            IO.println s!"birth={name};column={prep.col};lower={repr lower};stack={repr (widths after)};offset={prep.offset}"
            origin := some (prep.col, lower)
            sawSequence := false
          else
            origin := none
        if ch == '-' && !prep.inFlow then
          sawSequence := true
      | _ => pure ()
      state := after
  return (1, origins, poppedQuestions, poppedColons)

def main : IO Unit := do
  let mut accepted := 0
  let mut origins := 0
  let mut qs := 0
  let mut cs := 0
  for (name, input) in controls do
    let (a,b,q,c) ← traceCase name input
    accepted := accepted + a
    origins := origins + b
    qs := qs + q
    cs := cs + c
  IO.println s!"summary;cases={controls.length};accepted={accepted};explicitBirthsWithLowerMaps={origins};poppedQuestionDemands={qs};poppedColonDemands={cs}"
  -- Deliberately do not assert a positive result: absence is informative.
  unless accepted > 0 do throw (IO.userError "no accepted positive controls")
