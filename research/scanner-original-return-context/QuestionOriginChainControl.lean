import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
def main : IO Unit := do
  let mut count := 0
  let mut observations := 0
  for depth in [1,2,3,4,5] do
    for landed in [false,true] do
      for eol in ["\n","\r\n"] do
        let initial := if landed then String.intercalate "\n" ((List.range depth).map fun i => String.ofList (List.replicate (2*i) ' ') ++ "?") ++ "\n" ++ String.ofList (List.replicate (2*(depth-1)) ' ') ++ "- a\n"
          else String.intercalate " " (List.replicate depth "?") ++ " - a\n"
        let suffix := String.join ((List.range depth).reverse.map fun i => String.ofList (List.replicate (2*i) ' ') ++ ": b\n")
        let input := (initial ++ suffix).replace "\n" eol
        unless (scan input).isOk do throw (IO.userError s!"question origin chain refused: depth={depth}; landed={landed}")
        count := count+1
        let mut sc := scanSeed input
        for _ in List.range (depth+1) do
          match scanNextToken_preprocess sc,scanNextToken sc with
          | .ok (some (prep,'?')),.ok (some after) =>
            let expected := (List.range (markedCols sc).length).map (fun i => 2*i)
            unless (markedCols sc)==expected && (markedCols after)==expected++[prep.col] do
              throw (IO.userError "question origin chain mark projection changed")
            observations := observations+1
            sc := after
          | _,.ok (some after) => sc := after
          | _,_ => break
  IO.println s!"Original-question chain control: inputs={count}; actual_question_pushes={observations}; depth1..5; compact/landed; LF/CRLF; full accepts={count}; mark refutations=0"
