import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
private def values := ["b","'b'","\"b\"","b c"]
private def shapes (value : String) :=
  [s!"? - a\n: {value}\n",s!"?\n- a\n: {value}\n",
   s!"? ? - a\n  : {value}\n: c\n",s!"?\n  ?\n  - a\n  : {value}\n: c\n",
   s!"? ? ? - a\n    : {value}\n  : c\n: d\n"]
def main : IO Unit := do
  let mut inputs := 0
  let mut accepted := 0
  let mut leaves := 0
  let mut nonempty := 0
  let mut outerReturns := 0
  let mut refutations := 0
  for value in values do
    for shape in shapes value do
      for crlf in [false,true] do
        for comment in [false,true] do
          let text := if comment then shape.replace "\n:" " # retained ancestor\n:" else shape
          let text := if crlf then text.replace "\n" "\r\n" else text
          inputs := inputs+1
          if (scan text).isOk then accepted := accepted+1
          let mut state := scanSeed text
          let mut afterColon := false
          let mut sawValue := false
          for _ in List.range 48 do
            match scanNextToken_preprocess state,scanNextToken state with
            | .ok (some (prep,ch)),.ok (some after) =>
              if afterColon && ch != ':' then
                leaves := leaves+1
                unless (markedCols state).isEmpty do nonempty := nonempty+1
                unless after.indents == prep.indents do refutations := refutations+1
                unless (markedCols after).all (fun c => (markedCols state).contains c) do
                  refutations := refutations+1
                sawValue := true
              if sawValue && ch == ':' && !(markedCols prep).isEmpty then
                outerReturns := outerReturns+1
              afterColon := ch == ':'
              state := after
            | _,_ => break
  for text in ["", "?", "? -", "? - a\n:", "? ? - a\n  :\n:"] do
    let mut state := scanSeed text
    for _ in List.range 3 do
      match scanNextToken state with
      | .ok (some next) => state := next
      | _ => break
  IO.println s!"Value-after-colon control: inputs={inputs}; accepts={accepted}; actual_value_reads={leaves}; nonempty_ancestor_reads={nonempty}; subsequent_marked_colons={outerReturns}; ownership_or_row_refutations={refutations}"
  unless inputs == accepted && nonempty > 0 && outerReturns > 0 && refutations == 0 do
    throw (IO.userError "actual value/ancestor control failed")
