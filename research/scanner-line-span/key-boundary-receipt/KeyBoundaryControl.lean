import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
def keyInputs : List String := ["", "[]", "{}", "[[a],{b: [c,d]}]: v", "k:\n[a]: b\n",
 "[a]\n: b", "a: [b]\n: c", "a: {b: c}\n: d", "? [a,\n b]\n: c", "k:\r\n[é,{x: λ}]: b\r\n", "[\"a\\nb\"]: c",
 "[\"a\nb\"]: c", "[&x a,*x]: c", "[!t a]: c", "{a: {b: [c]}}: d"]
def keyRows : Nat → ScannerState → List (Bool × Bool)
 | 0, _ => []
 | n+1, s => match scanNextToken s with
   | .ok (some t) =>
     let path := if s.flowLevel > 0 then
       if t.flowLevel > 0 then s.simpleKeyStack[0]? == t.simpleKeyStack[0]?
       else s.simpleKeyStack[0]? == some t.simpleKey
       else true
     let post := if s.flowLevel > 0 && t.flowLevel == 0 then
       match scanNextToken_preprocess t with
       | .ok (some (p, ':')) => !(scanValueClearKey p).simpleKey.possible ||
           (scanValueClearKey p).simpleKey == t.simpleKey
       | _ => true
       else true
     (path,post) :: keyRows n t
   | _ => []
def inspectPost : Nat → ScannerState → IO Unit
 | 0, _ => pure ()
 | n+1, s => do
   match scanNextToken s with
   | .ok (some t) =>
     if s.flowLevel > 0 && t.flowLevel == 0 then
       match scanNextToken_preprocess t with
       | .ok (some (p, ':')) =>
         if (scanValueClearKey p).simpleKey.possible &&
             (scanValueClearKey p).simpleKey != t.simpleKey then
           IO.println s!"replacement: original offset={t.simpleKey.pos.offset}; new offset={p.simpleKey.pos.offset}; colon offset={p.offset}"
           match scanValue p with
           | .ok _ => IO.println "scanValue=success"
           | .error e => IO.println s!"scanValue=error {repr e}"
           match scanNextToken t with
           | .ok _ => IO.println "full next-token=success"
           | .error e => IO.println s!"full next-token=error {repr e}"
       | _ => pure ()
     inspectPost n t
   | _ => pure ()
def main : IO Unit := do
 for input in keyInputs do
   let rows := keyRows ((input.utf8ByteSize+1)*4)
     (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input)
   IO.println s!"{repr input}: steps={rows.length}, path={rows.all Prod.fst}, post={rows.all Prod.snd}"
   let accepted := match scan input with | .ok _ => true | .error _ => false
   IO.println s!"whole scanner accepted={accepted}"
   if input == "a: [b]\n: c" || input == "a: {b: c}\n: d" then
     unless accepted && !rows.all Prod.snd do
       throw (IO.userError "accepted fresh-empty-key counterexample disappeared")
   if !rows.all Prod.fst then throw (IO.userError "saved frame refuted")
   if !rows.all Prod.snd then IO.println "POST IDENTITY REFUTED: must restrict the actual implicit-key role."
   inspectPost ((input.utf8ByteSize+1)*4)
     (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input)
