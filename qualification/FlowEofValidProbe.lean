import Tests.TraceEnum
import Lean.Data.Json
open L4YAML L4YAML.Scanner Tests.TraceEnum Lean

def main : IO Unit := do
  let file ← IO.FS.Handle.mk "qualification/flow-eof-valid-candidates.jsonl" .read
  let mut checked := 0; let mut flowEof := 0; let mut member := 0; let mut decodeErrors := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    match Json.parse line with
    | .ok (.str input) =>
      checked := checked+1
      if let .error er := scan input then
        if er.ctorIdx == 33 then
          flowEof := flowEof+1
          let tr := traces input
          if !tr.isEmpty && tr.all wf then
            member := member+1
            if member ≤ 100 then IO.println s!"POSSIBLE_33 {repr input} traces={tr.length}"
          else if flowEof ≤ 40 then IO.println s!"EXTERNAL_ONLY_33 {repr input} traces={tr.length}"
    | _ => decodeErrors := decodeErrors+1
  IO.println s!"cases={checked} native_eof_refusals={flowEof} mirror_candidates={member} decode_errors={decodeErrors}"
