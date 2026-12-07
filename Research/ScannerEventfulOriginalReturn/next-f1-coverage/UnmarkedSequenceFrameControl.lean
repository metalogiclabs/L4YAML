import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed

def main : IO Unit := do
  let mut accepts:=0
  let mut noMarks:=0
  let mut siblings:=0
  for prior in [false,true] do
    for indentless in [false,true] do
      for aliasValue in [false,true] do
        let leading:=if prior then "p: q\n" else ""
        let spaces:=if indentless then "" else "  "
        let value:=if aliasValue then "[*a]" else "[&v b]"
        let input:=s!"{leading}k:\n{spaces}- [&a a]: {value}\n{spaces}- c\nz: w\n"
        let accepted:=(scan input).isOk && (TokenParser.parseYaml input).isOk
        let mut state:=scanSeed input
        let mut marksEmpty:=true
        let mut sawSequence:=false
        let mut sawSibling:=false
        for _ in List.range ((input.utf8ByteSize+1)*4) do
          marksEmpty:=marksEmpty && (L4YAML.Proofs.RegisterWitness.markedCols state).isEmpty
          match scanNextToken state with
          | .error _ => break
          | .ok none => break
          | .ok (some after) =>
            match scanNextToken_preprocess state with
            | .ok (some (prep,ch)) =>
              if !prep.inFlow && ch=='-' then sawSequence:=true
              if sawSequence && !prep.inFlow && prep.col==0 && ch=='z' then sawSibling:=true
            | _ => pure ()
            state:=after
        if accepted then accepts:=accepts+1
        if marksEmpty then noMarks:=noMarks+1
        if sawSibling then siblings:=siblings+1
        let events:=(scan input).toOption.map fun tokens => (goOut tokens.toList []).1
        IO.println s!"F1 birth control:prior={prior};indentless={indentless};aliasValue={aliasValue};accepted={accepted};noExplicitMarksThroughout={marksEmpty};actualOuterMappingSibling={sawSibling};events={repr events}"
  unless accepts==8 && noMarks==8 && siblings==8 do
    throw (IO.userError s!"F1 prediction refuted:accepted={accepts};emptyMarks={noMarks};siblings={siblings}")
  IO.println "F1 boundary PASS:8 accepted original outer mappings,8 empty explicit-mark histories,8 actual mapping siblings after sequence return. Mark-indexed R2 owners alone do not measure this enclosing-map continuation. No universal invariant refutation or closure claimed."
