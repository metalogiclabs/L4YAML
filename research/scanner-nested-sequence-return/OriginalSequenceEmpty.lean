import OriginalSequenceAdvance
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The existing original pending route PRODUCES its empty-completed face.
No new field,premise,owner,reader,source or copied state is required.
This grammar view alone does not authorize a physical scanner branch. -/
lemma OriginalSequencePending.empty_completed {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) :
    OriginalSequenceCompleted start prior events sc root rootSlot := by
  obtain ⟨slot,level,block,closed,opened,_,_,corr,state,pending,coupled,surface,trace⟩ := current.route
  refine ⟨current.original,current.retained,current.marks,current.higher,current.sources,
    slot,slot,block,closed,opened,corr,.nil _,state,pending,coupled,?_,?_⟩
  · intro ending comments
    exact surface ending (.empty _ _ _ _ comments)
  · intro ending comments
    simpa only [List.append_nil] using trace ending [] (.empty _ _ _ _ comments)

lemma OriginalSequencePending.empty_owner_family {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) :
    CompletedOwnerFamily start (prior++events) sc := current.empty_completed.owner_family

/-- Matching-row branch guards,not a presumed empty grammar or after owner,
authorize actual empty-entry following dashes and arbitrary enclosing returns. -/
lemma OriginalSequencePending.actual_empty_dash {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root landing : Fin before.indents.size}
    (current : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
    (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (aboveRoot : root.val ≤ landing.val) (column : before.indents[landing].column = (prep.col:Int)) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequencePending start prior events after returned rootSlot :=
  current.empty_completed.actual_dash bundle walk block dispatch next nic real later nonzero aboveRoot column

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
