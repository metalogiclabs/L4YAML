module
public import QuestionDispatchRoute
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum

private lemma peel_unit {α : Type} {check : Except ScanError Unit}
    {rest : Except ScanError α} {result : α}
    (ok : (check >>= fun _ => rest) = .ok result) : rest = .ok result := by
  cases check with
  | error e => simp [bind,Except.bind] at ok
  | ok value => cases value; exact ok

/-- At a real block colon indicator, a successful full scanner step
    supplies the raw dispatcher premise. The actual isValueCandidate projection selects its value arm. -/
lemma colon_dispatch_of_next {before prep after : ScannerState}
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (candidate : isValueCandidate (if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep) = true)
    (step : scanNextToken before = .ok (some after)) :
    scanNextToken_dispatchBlockIndicators (if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after) := by
  have peek := preprocess_some_peek walk
  have peek0 : prep.peekAt? 0 = some ':' := by
    simpa [ScannerState.peekAt?,ScannerState.peekAt?Loop,ScannerState.peek?] using peek
  have structural : scanNextToken_dispatchStructural prep ':' = .ok none := by
    simp [scanNextToken_dispatchStructural,block,atDocumentStart,atDocumentEnd,peek0,pure,Except.pure]
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have flow : scanNextToken_dispatchFlowIndicators active ':' = .ok none := by
    simp [scanNextToken_dispatchFlowIndicators,scanNextToken_checkFlowAdjacency,activeBlock,bind,Except.bind,pure,Except.pure]
  unfold scanNextToken at step
  rw [walk] at step
  simp only [bind,Except.bind] at step
  replace step := peel_unit step
  replace step := peel_unit step
  rw [structural] at step
  replace step := peel_unit step
  replace step := peel_unit step
  change (do
    match ← scanNextToken_dispatchFlowIndicators active ':' with
    | some result => pure (some result)
    | none =>
      match ← scanNextToken_dispatchBlockIndicators active ':' with
      | some result => pure (some result)
      | none => do
        scanNextToken_checkAdjacentValue active ':'
        pure (some (← scanNextToken_dispatchContent active ':'))) = .ok (some after) at step
  rw [flow] at step
  simp only [bind,Except.bind] at step
  have valueCandidate : isValueCandidate active = true := candidate
  cases key : scanValue active with
  | error e =>
    simp [scanNextToken_dispatchBlockIndicators,valueCandidate,key,bind,Except.bind] at step
  | ok result =>
    have same : result = after := by
      simpa [scanNextToken_dispatchBlockIndicators,valueCandidate,key,bind,Except.bind,pure,Except.pure] using step
    subst result
    simp [active,scanNextToken_dispatchBlockIndicators,valueCandidate,key,bind,Except.bind,pure,Except.pure]

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
