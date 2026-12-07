import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TokenEvents
 def main : IO Unit := do
  let inputs : List (String × Nat) := [("",0),("# comment\n",0),("\uFEFF# comment\n",0),("---\n",1),
    ("---\n---\n",2),("---\n---\n---\n",3),("a\n--- b\n",1),
    ("--- a\n--- b\n",2),("--- a\n...\n--- b\n",2),("--- a\n--- b\n# tail\n",2),
    ("--- a\r\n--- b\r\n",2)]
  let mut count := 0
  for (input,wanted) in inputs do
    match scan input with
    | .error _ => throw (IO.userError s!"valid continuation refused: {repr input}")
    | .ok tokens =>
      let docs := ((tokenEvents tokens).filter fun e => match e with | .beginDocument => true | _ => false).length
      unless docs == wanted && (parseYaml input).isOk do
        throw (IO.userError s!"continuation events/parse mismatch: {repr input}")
      count := count+1
  for input in ["[] []","[1] [2]"] do
    unless !(scan input).isOk do throw (IO.userError "bare adjacent flow nodes unexpectedly accepted")
  IO.println s!"Typed continuation control: valid_inputs={count}; scanner/parser/event_count_matches={count}; invalid_bare_adjacencies_refused=2; runtime_only=1"
