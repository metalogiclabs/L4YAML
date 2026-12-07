import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
private def leaves := ["a","'a'","\"a\""]
private def shapes (leaf : String) : List String :=
  [s!"? - {leaf}\n: b\n",s!"?\n- {leaf}\n: b\n",
   s!"? ? - {leaf}\n  : b\n: c\n",s!"?\n  ? - {leaf}\n  : b\n: c\n",
   s!"?\n  ?\n  - {leaf}\n  : b\n: c\n",
   s!"?\n  ? - {leaf}\n  ? - d\n  : b\n: c\n"]
def main : IO Unit := do
  let mut inputs := 0
  let mut accepts := 0
  let mut returns := 0
  let mut nested := 0
  let mut refutations := 0
  for leaf in leaves do
    for text in shapes leaf do
      for eol in ["\n","\r\n"] do
        for comment in [false,true] do
          let input := (if comment then text.replace "\n:" " # owner comment\n:" else text).replace "\n" eol
          inputs := inputs+1
          if (scan input).isOk then accepts := accepts+1
          let mut state := scanSeed input
          for _ in List.range 40 do
            match scanNextToken_preprocess state with
            | .ok (some (prep,':')) =>
              if !(markedCols prep).isEmpty then
                match scanNextToken state with
                | .ok (some after) =>
                  returns := returns+1
                  if (markedCols prep).length > 1 then nested := nested+1
                  unless (markedCols after).all (fun n => (markedCols state).contains n) do
                    refutations := refutations+1
                  IO.println s!"original-colon return: landing={prep.col}; before={markedCols state}; prep={markedCols prep}; after={markedCols after}; accepted={(scan input).isOk}"
                | _ => pure ()
            | _ => pure ()
            match scanNextToken state with
            | .ok (some next) => state := next
            | _ => break
  IO.println s!"Original-return control: inputs={inputs}; full_accepts={accepts}; marked_colon_returns={returns}; multiple_marks={nested}; new-mark refutations={refutations}"
  unless refutations == 0 do throw (IO.userError "colon added an unowned mark")
