import Tests.Guards.Proofs.OwedStatement
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)
open L4YAML.Tests.Guards.OwedStatement
def rootCheck (i : String) : Bool × Bool := Id.run do
  let s := scanSeed i
  let .ok (some q) := scanNextToken s | return (false,true)
  if !(decide (Pending q)) then return (false,true)
  match rewind i q with
  | some r => return (true,r.offset == 0 && r.line == 0 && r.col == 0 &&
      r.tokens.size == 1 && r.tokens[0]!.val == .streamStart &&
      r.indents.size == 1 && r.flowLevel == 0 && r.flowStack.isEmpty)
  | none => return (true,false)
def roots : List String :=
  ["","\uFEFF","\n","\r\n","  ","# comment\n","\uFEFF# comment\n","\uFEFF\r\n  "].flatMap fun p =>
  ["a","α","🚀","'x'","\"x\"","&a","!tag","&a x","!foo x","|\n  x",">\n  x","", "# c", "---","[x]","{x: y}", "*unknown","a: b","- a"].map fun v => p++v
def main : IO Unit := do
  let mut tested := 0
  for i in roots do
    let (pending,ok) := rootCheck i
    if pending then tested := tested+1
    if !ok then throw (IO.userError s!"ROOT REFUTED {repr i}")
  IO.println s!"inputs={roots.length} pending={tested} refuted=0"
