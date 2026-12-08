import L4YAML.Parser.Composition
import L4YAML.Scanner.IndexedDispatch
import L4YAML.Output.Events
import L4YAML.Output.EventsIx

open L4YAML L4YAML.Scanner

def indentWidths (s : ScannerState) : List (Int × Bool) :=
  s.indents.toList.map fun e => (e.column, e.isSequence)

def pad (n : Nat) : String := String.ofList (List.replicate n ' ')

-- Freeze malformed sequence-top colon landings, valid explicit returns,
-- valid mapping siblings and ordinary sequence controls at arbitrary sampled depth.
def controls : List (String × Bool × String) := Id.run do
  let mut out := []
  for d in List.range 5 do
    let p := String.join ((List.range d).map fun i =>
      pad (2*i) ++ "outer" ++ toString i ++ ":\n")
    let n := 2*d
    for kind in List.range 4 do
      let seq := match kind with
        | 0 => pad (n+2) ++ "- a\n"
        | 1 => pad (n+2) ++ "-\n"
        | 2 => pad (n+2) ++ "-\n" ++ pad (n+4) ++ "- a\n"
        | _ => pad (n+2) ++ "-\n" ++ pad (n+4) ++ "-\n"
      let q := p ++ pad n ++ "?\n" ++ seq
      out := (s!"bad-seq-colon-d{d}-s{kind}", false,
        q ++ pad (n+2) ++ ": b\n" ++ pad n ++ ": w\n") :: out
      out := (s!"good-value-d{d}-s{kind}", true,
        q ++ pad n ++ ": w\n") :: out
      out := (s!"bad-seq-question-d{d}-s{kind}", false,
        q ++ pad (n+2) ++ "? b\n" ++ pad n ++ ": w\n") :: out
    out := (s!"good-map-sibling-d{d}", true,
      p ++ pad n ++ "key:\n" ++ pad (n+2) ++ "- a\n" ++ pad n ++ "? sibling\n" ++ pad n ++ ": w\n") :: out
    out := (s!"good-compact-return-d{d}", true,
      p ++ pad n ++ "? - a\n" ++ pad n ++ ": w\n") :: out
  return out.reverse

def moreControls : List (String × Bool × String) :=
  [("boundary-compact-seq-key", true, "? - a\n: b\n"),
   ("boundary-indentless-seq-key", true, "?\n- a\n: b\n"),
   ("boundary-key-in-sequence", true, "- ? a\n  : b\n"),
   ("boundary-mapping-sibling", true, "a:\n- x\n? c\n: 2\n"),
   ("boundary-mapping-sibling-implicit", true, "a:\n- x\nc: 2\n"),
   ("boundary-inner-map", true, "? earth: blue\n  : x\n: w\n"),
   ("boundary-explicit-flow-key", true, "? [1,\n 2]\n: v\n"),
   ("boundary-explicit-flow-value", true, "? a\n: [b, c]\n"),
   ("boundary-empty-key", true, ": b\n"),
   ("boundary-seq-implicit-map", true, "- a: b\n"),
   ("boundary-ordinary-seq-colon", false, "- a\n: b\n"),
   ("boundary-seq-implicit-refusal", false, "a:\n  - x\n  c: 2\n")]

def isTrailing {α : Type} (r : Except ScanError α) : Bool :=
  match r with | .error (.trailingContent _ _) => true | _ => false

def main : IO Unit := do
  for (name, expected, input) in controls ++ moreControls do
    let l := Scanner.scan input
    let ix := Indexed.ScannerStateIx.scanIx input
    let e := Events.streamToEvents input
    let ei := Events.streamToEventsIx input
    IO.println s!"case={name};expected={expected};legacy={l.isOk};indexed={ix.isOk};legacyTrailing={isTrailing l};indexedTrailing={isTrailing ix};events={repr e.toOption};eventsIx={repr ei.toOption}"
  IO.println s!"summary;cases={(controls ++ moreControls).length}"
