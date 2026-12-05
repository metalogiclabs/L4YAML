import Lean

/-- Only substitute the single expected literal quoted by the named guard's own diagnostic. -/
def copyMeasuredLiteral (log moduleName title fieldPrefix : String) : IO Nat := do
  let path := "Tests/Guards/Proofs/" ++ moduleName ++ ".lean"
  let lines := (log.splitOn "\n").toArray
  let mut count := 0
  for i in [:lines.size] do
    let line := lines[i]!
    if line.startsWith ("error: " ++ path ++ ":") && line.endsWith title then
      let got := (lines[i+1]?.getD "").trimAscii.toString
      let was := (lines[i+2]?.getD "").trimAscii.toString
      let some g := got.dropPrefix? "got " | throw (IO.userError line)
      let some w := was.dropPrefix? "expected " | throw (IO.userError line)
      let actual := g.trimAscii.toString
      let old := w.trimAscii.toString
      let fields := fun (s : String) => (s.splitOn " ").map (fun f => (f.splitOn "=").head!)
      unless actual.startsWith fieldPrefix && actual != old && fields actual == fields old &&
          (actual.splitOn " ").all (fun f => (f.splitOn "=").length == 2 &&
            ((f.splitOn "=")[1]!).toNat?.isSome) do
        throw (IO.userError s!"unexpected census shape: {actual}")
      let src ← IO.FS.readFile path
      let [before, after] := src.splitOn ("\"" ++ old ++ "\"")
        | throw (IO.userError s!"expected one old literal in {path}")
      IO.FS.writeFile path (before ++ "\"" ++ actual ++ "\"" ++ after)
      IO.println s!"{path}: {old} -> {actual}"
      count := count + 1
  return count


/-- Population-only module closure pins; no proof-budget or goal pin is accepted. -/
def copyMeasuredClosure (log moduleName : String) : IO Nat := do
  let path := "Tests/Guards/Proofs/" ++ moduleName ++ ".lean"
  let lines := (log.splitOn "\n").toArray
  let mut count := 0
  for i in [:lines.size] do
    if lines[i]!.startsWith ("error: " ++ path ++ ":") && lines[i]!.endsWith "closure moved:" then
      let got := (lines[i+1]?.getD "").trimAscii.toString
      let was := (lines[i+2]?.getD "").trimAscii.toString
      let some g := got.dropPrefix? "got " | throw (IO.userError "missing got")
      let some w := was.dropPrefix? "expected " | throw (IO.userError "missing expected")
      let some ga := g.trimAscii.toString.dropPrefix? "closure=" | throw (IO.userError "not a closure")
      let some wa := w.trimAscii.toString.dropPrefix? "closure=" | throw (IO.userError "not a closure")
      let some actual := ga.toString.toNat? | throw (IO.userError "invalid observed closure")
      let some old := wa.toString.toNat? | throw (IO.userError "invalid old closure")
      unless actual != old do throw (IO.userError "unchanged closure")
      let pinHead := "def expectedClosure : Nat := "
      let src ← IO.FS.readFile path
      let [before, after] := src.splitOn (pinHead ++ toString old)
        | throw (IO.userError s!"expected one old Nat pin in {path}")
      unless (before.isEmpty || before.endsWith "\n") &&
          (after.isEmpty || after.startsWith " " || after.startsWith "\n" || after.startsWith "\t") do
        throw (IO.userError "closure declaration boundary mismatch")
      IO.FS.writeFile path (before ++ pinHead ++ toString actual ++ after)
      IO.println s!"{path}: module closure {old} -> {actual}"
      count := count + 1
  return count

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let log ← IO.FS.readFile path
  let dispatch ← copyMeasuredLiteral log "DispatchPrice" "the step population moved:" "stepHolders="
  let producer ← copyMeasuredLiteral log "ProducerDerivation" "the census moved:" "corrHyp="
  let producerThread ← copyMeasuredLiteral log "ProducerDerivation" "the producer's thread moved:" "prodThread="
  let producerAgainstT ← copyMeasuredLiteral log "ProducerDerivation" "the producer's thread moved against T:" "prodInT="
  let bill ← copyMeasuredLiteral log "ParkBill" "bill moved:" "Dp="
  let repair ← copyMeasuredLiteral log "RepairChoice" "the thread moved:" "thread="
  let dropClosure ← copyMeasuredClosure log "DropDependents"
  let parkClosure ← copyMeasuredClosure log "ParkBill"
  return if dispatch + producer + producerThread + producerAgainstT + bill + repair + dropClosure + parkClosure > 0 then 0 else 1

