import L4YAML.Proofs.Production.ScannerPlainScalarValid
import L4YAML.Parser.TokenParser
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid

def delimiter : YamlToken → Bool
  | .flowEntry | .value | .key | .flowSequenceEnd | .flowMappingEnd => true
  | _ => false

def parts : List String :=
  ["x","a: x","? x",": x","&a","!t","*a","&a x","!t [x]","[x]","{a: x}","[","{","]","}",",","?","a:","---","...","# c","\n","", "a\n  b", "'x'", "\"a\""]

def inputs : List String :=
  parts.flatMap fun a => parts.flatMap fun b => parts.flatMap fun c =>
  ["["++a++", "++b++", "++c++"]", "{"++a++", "++b++", "++c++"}",
   a++"\n"++b++"\n"++c, "[{"++a++": ["++b++", "++c++"]}]",
   "a: ["++a++", {"++b++": "++c++"}]"]

def scanProbe : IO Unit := do
  let mut scanned := 0
  let mut sites := 0
  let mut bad := 0
  let mut qBreaks := 0
  let mut seqStarts := 0
  let mut docStarts := 0
  for input in inputs do
    match scanFiltered input with
    | .error _ => pure ()
    | .ok ts =>
      scanned := scanned+1
      for i in List.range ts.size do
        let t := ts[i]!.val
        if flowNesting ts i > 0 then
          if t == .blockSequenceStart || t == .blockMappingStart then
            seqStarts := seqStarts+1
          if t == .documentStart || t == .documentEnd || t == .streamEnd then
            docStarts := docStarts+1
          if i > 0 && ts[i-1]!.val.completesFlowValue then
            sites := sites+1
            if !delimiter t then
              bad := bad+1
              if bad ≤ 10 then IO.println s!"REFUTER {repr input} at {i} {repr (ts.map (·.val))}"
            if t == .key then qBreaks := qBreaks+1
  IO.println s!"inputs={inputs.length} successful={scanned} completedFlowSites={sites} nonDelimiter={bad} retroKey={qBreaks} blockStartsInFlow={seqStarts} docMarksInFlow={docStarts}"
  if bad+seqStarts+docStarts > 0 then throw (IO.userError "refuted")
