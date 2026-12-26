import Tests.TraceEnum
open L4YAML L4YAML.Scanner
open Tests.TraceEnum

def atoms : List String :=
  ["a","b","'a'","\"a\"","!t","&x","&x a","!t a","!t &x","&x !t","&x !t a","!t |\n b",
    "[]","{}","[a # c\n]","{a: b # c\n}","|\n a",">\n a","|2\n  a","|+\n a","*x","?","-","",":"]

def blocks : List String :=
  ["","- ","a: ","? ","? a\n: ","a:\n ","a:\n  ","-\n ","--- ","---\n",
   "a\n...\n","a\n...\n--- ","a\n...\n---\n","&x\n","!t\n","a: !t\n ","a: &x\n "]

def tails : List String :=
  ["","\n"," #c\n","\n...\n","\n---","\n- b","\n: b","\n  b","\n &x","\n !t",
   ": b"," : b","\t: b","\n#c\na: b"]

def flowProbes : List String :=
  (["[", "{", "[? ", "{? ", "[a, ", "{a: ", "[a: ", "[&x a, "].flatMap fun h =>
    atoms.flatMap fun a => ["", " ", "\t", " #c\n", "\n", "\n ", ", ", ": ", " : ", ":b"].flatMap fun sep =>
      ["", "b", "[]", "{}", "!t", "&x","*x"].flatMap fun b =>
        [h ++ a ++ sep ++ b ++ (if h.startsWith "[" then "]" else "}")])

def blockProbes : List String :=
  blocks.flatMap fun h => atoms.flatMap fun a => tails.map fun t => h ++ a ++ t

def main : IO Unit := do
  let inputs := flowProbes ++ blockProbes
  let mut num := 0
  let mut refs := 0
  let mut members := 0
  for input in inputs do
    num := num+1
    if let .error e := scan input then
      refs := refs+1
      let tr := traces input
      if !tr.isEmpty && tr.all wf then
        members := members+1
        if members ≤ 80 then IO.println s!"MEMBER_CANDIDATE {repr input} error={e.ctorIdx} traces={tr.length}"
  IO.println s!"inputs={num} refusals={refs} candidate_members={members}"
