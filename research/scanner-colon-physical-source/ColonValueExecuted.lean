import ActualColonValue
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
namespace ColonValueExecuted
open TraceOriginsExecuted (start seed)
open RebuiltNestedFixture (result_default_eq)
lemma readerFlags (n b : Bool) : (ActualValueExecuted.prep n b).inFlow = false ∧
    ((if (ActualValueExecuted.prep n b).allowDirectives then {ActualValueExecuted.prep n b with allowDirectives := false,documentEverStarted := true} else ActualValueExecuted.prep n b).col = 0 →
      atDocumentBoundary (if (ActualValueExecuted.prep n b).allowDirectives then {ActualValueExecuted.prep n b with allowDirectives := false,documentEverStarted := true} else ActualValueExecuted.prep n b) = false) ∧
    (ActualColonExecuted.afterColon n b).col ≤ (ActualValueExecuted.prep n b).col := by cases n <;> cases b <;> native_decide
lemma produced (n b : Bool) : CompletedValueTraceOrigins (start n b) [] (ActualValueExecuted.afterValue n b) := by
  apply (TraceOriginsExecuted.completed n b).actual_colon_value
    (((TraceOriginsExecuted.activeBundle n b).step (TraceOriginsExecuted.dashStep n b)).step (TraceOriginsExecuted.contentStep n b))
    (ActualColonExecuted.walk n b) (ActualColonExecuted.physical n b).1 (ActualColonExecuted.raw n b) (ActualColonExecuted.step n b)
    (ActualColonExecuted.physical n b).2.1 (ActualColonExecuted.physical n b).2.2.1
    (ActualColonExecuted.physical n b).2.2.2.1 (ActualColonExecuted.physical n b).2.2.2.2.1
    (ActualColonExecuted.physical n b).2.2.2.2.2.1 (ActualColonExecuted.physical n b).2.2.2.2.2.2
    (ActualValueExecuted.walk n b) (readerFlags n b).1 (readerFlags n b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ActualValueExecuted.raw n b
  · exact (readerFlags n b).2.2
lemma connected (n b : Bool) :
    scanNextToken (TraceOriginsExecuted.content n b) = .ok (some (ActualColonExecuted.afterColon n b)) ∧
    scanNextToken (ActualColonExecuted.afterColon n b) = .ok (some (ActualValueExecuted.afterValue n b)) ∧
    CompletedValueTraceOrigins (start n b) [] (ActualValueExecuted.afterValue n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (ActualValueExecuted.afterValue n b) = (if n then [0] else []) ∧
    ∃ gram scan, ScannerSurfCorr (ActualValueExecuted.afterValue n b) scan ∧ GStar SSWhite gram scan ∧
      ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols (ActualValueExecuted.afterValue n b),
        Owner (start n b) gram (ActualValueExecuted.afterValue n b) c ∧
        TraceOwner (start n b) gram [] (ActualValueExecuted.afterValue n b) c :=
  ⟨ActualColonExecuted.step n b,ActualValueExecuted.step n b,produced n b,ActualValueExecuted.marked n b,(produced n b).original_owners⟩
lemma finalPrepFound (b : Bool) : (scanNextToken_preprocess (ActualValueExecuted.afterOuterColon b)).toOption.join.isSome := by cases b <;> native_decide
 def finalPrepPair (b : Bool) := (scanNextToken_preprocess (ActualValueExecuted.afterOuterColon b)).toOption.join.getD (seed true b,'c')
abbrev finalPrep (b : Bool) := (finalPrepPair b).1
lemma finalChar (b : Bool) : (finalPrepPair b).2 = 'c' := by cases b <;> native_decide
lemma finalWalk (b : Bool) : scanNextToken_preprocess (ActualValueExecuted.afterOuterColon b) = .ok (some (finalPrep b,'c')) := by
  have h := result_default_eq (scanNextToken_preprocess (ActualValueExecuted.afterOuterColon b)) (finalPrepFound b) (seed true b,'c')
  change scanNextToken_preprocess (ActualValueExecuted.afterOuterColon b) = .ok (some (finalPrep b,(finalPrepPair b).2)) at h
  rwa [finalChar] at h
lemma finalFound (b : Bool) : (scanNextToken (ActualValueExecuted.afterOuterColon b)).toOption.join.isSome := by cases b <;> native_decide
 def afterFinalValue (b : Bool) := (scanNextToken (ActualValueExecuted.afterOuterColon b)).toOption.join.getD (seed true b)
lemma finalStep (b : Bool) : scanNextToken (ActualValueExecuted.afterOuterColon b) = .ok (some (afterFinalValue b)) := result_default_eq _ (finalFound b) (seed true b)
lemma finalRaw (b : Bool) : scanNextToken_dispatchContent
    (if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b)
    'c' = .ok (afterFinalValue b) := by apply RebuiltNestedFixture.ok_of_toOption; cases b <;> native_decide
lemma finalFlags (b : Bool) : (finalPrep b).inFlow = false ∧
    ((if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b).col = 0 →
      atDocumentBoundary (if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b) = false) ∧
    (ActualValueExecuted.afterOuterColon b).col ≤ (finalPrep b).col := by cases b <;> native_decide
lemma repeated (b : Bool) : CompletedValueTraceOrigins (start true b) [] (afterFinalValue b) := by
  apply (produced true b).actual_colon_value ((ActualValueExecuted.beforeBundle true b).step (ActualValueExecuted.step true b))
    (ActualValueExecuted.outerWalk b) (ActualValueExecuted.outerPhysical b).1 (ActualValueExecuted.outerRaw b) (ActualValueExecuted.outerStep b)
    (ActualValueExecuted.outerPhysical b).2.1 (ActualValueExecuted.outerPhysical b).2.2.1
    (ActualValueExecuted.outerPhysical b).2.2.2.1 (ActualValueExecuted.outerPhysical b).2.2.2.2.1
    (ActualValueExecuted.outerPhysical b).2.2.2.2.2.1 (ActualValueExecuted.outerPhysical b).2.2.2.2.2.2
    (finalWalk b) (finalFlags b).1 (finalFlags b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact finalRaw b
  · exact (finalFlags b).2.2
lemma finalMarked (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterFinalValue b) = [] := by cases b <;> native_decide
lemma repeatedConnected (b : Bool) :
    scanNextToken (ActualColonExecuted.afterColon true b) = .ok (some (ActualValueExecuted.afterValue true b)) ∧
    scanNextToken (ActualValueExecuted.afterValue true b) = .ok (some (ActualValueExecuted.afterOuterColon b)) ∧
    scanNextToken (ActualValueExecuted.afterOuterColon b) = .ok (some (afterFinalValue b)) ∧
    CompletedValueTraceOrigins (start true b) [] (afterFinalValue b) ∧ TDepth0 (start true b) (afterFinalValue b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (ActualValueExecuted.afterValue true b) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterFinalValue b) = [] :=
  ⟨ActualValueExecuted.step true b,ActualValueExecuted.outerStep b,finalStep b,repeated b,(repeated b).depth0,ActualValueExecuted.marked true b,finalMarked b⟩
end ColonValueExecuted
