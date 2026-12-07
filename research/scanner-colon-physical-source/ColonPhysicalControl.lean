import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
private def leaves := ["a","'a'","[a,b]","{a: b}","&k a","!!str a"]
private def values := ["b","'b'","[b,c]","{b: c}","&v b","!!str b"]
def main : IO Unit := do
  let mut inputs := 0
  let mut accepted := 0
  let mut selected := 0
  let mut withAncestor := 0
  let mut refutations := 0
  for key in leaves do
    for value in values do
      for text in [s!"? {key}\n: {value}\n",s!"? ? {key}\n  : {value}\n: c\n",s!"?\n  ? {key}\n  : {value}\n: c\n"] do
        for eol in ["\n","\r\n"] do
          inputs := inputs+1
          let input := text.replace "\n" eol
          if (scan input).isOk then accepted := accepted+1
          let mut state := scanSeed input
          for _ in List.range 60 do
            match scanNextToken_preprocess state,scanNextToken state with
            | .ok (some (prep,':')),.ok (some after) =>
              if !prep.inFlow && (markedCols prep).contains prep.col then
                selected := selected+1
                unless (markedCols after).isEmpty do withAncestor := withAncestor+1
                unless after.currentIndent == (prep.col : Int) && after.col == prep.col+1 &&
                    !(markedCols after).contains prep.col && (markedCols after).all (fun c => c < prep.col) do
                  refutations := refutations+1
                  IO.println s!"REFUTATION:{repr input}; col={prep.col}; afterTop={after.currentIndent}; afterCol={after.col}; afterMarks={markedCols after}"
              state := after
            | _,.ok (some next) => state := next
            | _,_ => break
  IO.println s!"Colon physical control: inputs={inputs}; accepts={accepted}; selected_colons={selected}; nonempty_ancestor_outputs={withAncestor}; metadata_refutations={refutations}"
  unless inputs == accepted && selected > 0 && withAncestor > 0 && refutations == 0 do
    throw (IO.userError "actual colon metadata control failed")
