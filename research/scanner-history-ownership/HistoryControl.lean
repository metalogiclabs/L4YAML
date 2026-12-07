/- Before-proof controls for the next original-source/history experiment.
   Qualified base4032a7a4 over owner9a179760/item570. Universal under-run
   exclusion is false: five actual accepted implicit-key opens land under
   their parked value floors. Full scans without the required following
   colon are refused. No new history/opening ownership proof is claimed.
   Next: derive the first implicit key from dispatchContent_plainScalar_key_prod,
   derive its colon from scanValue_block_prod, close its empty value using
   actual preprocessing, and advance matching S/T original map sources
   through that completed entry. FlowAt's lower opening constructor can
   consume a produced route while accum_step_flow_pairK supplies actual
   after syntax/coupling; it must not assume after FlowInv or exclude all
   under-runs. Check the existing implicitContinue bare-document over-
   approximation explicitly if that constructor is used. IffGap stays open.
-/
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.PreprocessIndentStable
namespace HistoryControl
def accepted : List String := ["k:\n[a]: b", "- k:\n  [a]: b", "? \n[a]: b", "k: &x\n[a]: b", "k: !t\n[a]: b"]
def refused : List String := ["k:\n[a]", "-\n[a]"]
example : accepted.all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : refused.all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
def underRuns (input : String) : List (Nat × Nat) := Id.run do
  let mut state := scanSeed input
  let mut rows := []
  for _ in [0:(input.utf8ByteSize+1)*4] do
    match scanNextToken state,scanNextToken_preprocess state with
    | .ok (some after),.ok (some (prep,_)) =>
      if state.flowLevel == 0 && 1 ≤ after.flowLevel && state.line < prep.line &&
          prep.col < minContentIndentOf state && !state.needIndentCheck then
        rows := (prep.col,minContentIndentOf state)::rows
      state := after
    | _,_ => break
  return rows.reverse
example : underRuns "k:\n[a]: b" = [(0,1)] := by native_decide
end HistoryControl
def main : IO Unit := do
  IO.println "History/opening controls: 5 accepted; 2 parser-refused; native semantic witnesses absent"
  for s in HistoryControl.accepted ++ HistoryControl.refused do
    IO.println s!"{repr s}: underRuns={repr (HistoryControl.underRuns s)}; scanner={(scan s).isOk}; parser={(TokenParser.parseYaml s).isOk}"
