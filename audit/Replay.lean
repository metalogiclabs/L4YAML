import Tests.TraceEnum
import L4YAML.Parser.Composition
import L4YAML.Output.Events
open Tests.TraceEnum L4YAML L4YAML.Scanner
def casesToRead : List String := ["- |\n\t"," -\n---","[a\n:]",">\n #\n-","|\n \nx","?\n :","k: &a\n&b :\n c\n","k: &a\n!t :\n c\n","k: !t\n&b :\n c\n","k: &a\n &b :\n  c\n","k: &a # c\n&b :\n c\n","? &a\n&b :\n c\n","  &a\n &b :\n  c\n","k: &a\n&b !t :\n c\n","k: &a\n!t &b :\n c\n","- &a\n!t :\n c\n","?- *x","a\n--- &x\n- *x","*x","!h!x","%TAG !\n---","%TAG !!\n---","%TAG !e!\n---","%TAG !e! tag:example.com,2026:\n--- !e!ok v","[a\n#x\n]","[a\n]","[a\n,b]","[a\n:b]","[a\n b]","[a #x\n]","&a x\n--- *a","[&a x, *a]"]
def main : IO Unit := do
  for (i,n) in casesToRead.zipIdx do
    let ts := traces i
    let ok := (TokenParser.parseYaml i).isOk
    let good := !ts.isEmpty && ts.all wf
    let scanResult := match scanFiltered i with
      | .error e => s!"refused-{e.ctorIdx}"
      | .ok _ => "ok"
    let mut s := (ScannerState.mk' i).emit .streamStart
    for _ in [:4*(i.utf8ByteSize+1)] do
      if let .ok (some (p, ':')) := scanNextToken_preprocess s then
        IO.println s!"KEY {n} colon={p.col} saved={p.simpleKey.pos.col} possible={p.simpleKey.possible}"
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => break
    IO.println s!"CASE {n} {repr i} {scanResult} parse={ok} traces={ts.length} wfMember={good} events={repr (Events.streamToEvents i).toOption}"
    if ok != good then IO.println s!"MIRROR-GAP {n}"
