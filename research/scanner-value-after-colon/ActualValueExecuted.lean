import ActualAncestorColon
import ActualColonExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
namespace ActualValueExecuted
open TraceOriginsExecuted (start seed)
open RebuiltNestedFixture (result_default_eq)
lemma prepFound (n b : Bool) : (scanNextToken_preprocess (ActualColonExecuted.afterColon n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def prepPair (n b : Bool) := (scanNextToken_preprocess (ActualColonExecuted.afterColon n b)).toOption.join.getD (seed n b,'b')
abbrev prep (n b : Bool) := (prepPair n b).1
lemma prepChar (n b : Bool) : (prepPair n b).2 = 'b' := by cases n <;> cases b <;> native_decide
lemma walk (n b : Bool) : scanNextToken_preprocess (ActualColonExecuted.afterColon n b) = .ok (some (prep n b,'b')) := by
  have h := result_default_eq (scanNextToken_preprocess (ActualColonExecuted.afterColon n b)) (prepFound n b) (seed n b,'b')
  change scanNextToken_preprocess (ActualColonExecuted.afterColon n b) = .ok (some (prep n b,(prepPair n b).2)) at h
  rwa [prepChar] at h
lemma found (n b : Bool) : (scanNextToken (ActualColonExecuted.afterColon n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterValue (n b : Bool) := (scanNextToken (ActualColonExecuted.afterColon n b)).toOption.join.getD (seed n b)
lemma step (n b : Bool) : scanNextToken (ActualColonExecuted.afterColon n b) = .ok (some (afterValue n b)) := result_default_eq _ (found n b) (seed n b)
lemma raw (n b : Bool) : scanNextToken_dispatchContent
    (if (prep n b).allowDirectives then {prep n b with allowDirectives := false,documentEverStarted := true} else prep n b)
    'b' = .ok (afterValue n b) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma physical (n b : Bool) : (prep n b).inFlow = false ∧
    ((if (prep n b).allowDirectives then {prep n b with allowDirectives := false,documentEverStarted := true} else prep n b).col = 0 →
      atDocumentBoundary (if (prep n b).allowDirectives then {prep n b with allowDirectives := false,documentEverStarted := true} else prep n b) = false) ∧
    (ActualColonExecuted.afterColon n b).col ≤ (prep n b).col ∧
    (ActualColonExecuted.afterColon n b).currentIndent+1 = ((ActualColonExecuted.afterColon n b).col : Int) ∧
    (ActualColonExecuted.afterColon n b).col-1 ∉ L4YAML.Proofs.RegisterWitness.markedCols (ActualColonExecuted.afterColon n b) := by
  cases n <;> cases b <;> native_decide
lemma beforeBundle (n b : Bool) : ScanBundle (ActualColonExecuted.afterColon n b) :=
  ((((TraceOriginsExecuted.activeBundle n b).step (TraceOriginsExecuted.dashStep n b)).step
    (TraceOriginsExecuted.contentStep n b)).step (ActualColonExecuted.step n b))
lemma produced (n b : Bool) : CompletedValueTraceOrigins (start n b) [] (afterValue n b) := by
  apply (ActualColonExecuted.produced n b).actual_leaf (beforeBundle n b) (walk n b) (physical n b).1 (physical n b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact raw n b
  · exact (physical n b).2.2.1
  · exact (physical n b).2.2.2.1
  · exact (physical n b).2.2.2.2
lemma marked (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b) = if n then [0] else [] := by cases n <;> cases b <;> native_decide
lemma connected (n b : Bool) :
    scanNextToken (ActualColonExecuted.afterColon n b) = .ok (some (afterValue n b)) ∧
    CompletedValueTraceOrigins (start n b) [] (afterValue n b) ∧ TDepth0 (start n b) (afterValue n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b) = (if n then [0] else []) ∧
    ∃ gram scan column, ScannerSurfCorr (afterValue n b) scan ∧ GStar SSWhite gram scan ∧
      (∀ ending, SSLComments gram ending → TResumeFrames (TLYamlStream (start n b))
        [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending []) ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b), TraceOwner (start n b) gram [] (afterValue n b) c) ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b),
        ∀ ending, SSLComments gram ending → ExplValueLine (start n b) c ending) :=
  ⟨step n b,produced n b,(produced n b).depth0,marked n b,(produced n b).active⟩

lemma outerPrepFound (b : Bool) : (scanNextToken_preprocess (afterValue true b)).toOption.join.isSome := by cases b <;> native_decide
def outerPrepPair (b : Bool) := (scanNextToken_preprocess (afterValue true b)).toOption.join.getD (seed true b,':')
abbrev outerPrep (b : Bool) := (outerPrepPair b).1
lemma outerChar (b : Bool) : (outerPrepPair b).2 = ':' := by cases b <;> native_decide
lemma outerWalk (b : Bool) : scanNextToken_preprocess (afterValue true b) = .ok (some (outerPrep b,':')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterValue true b)) (outerPrepFound b) (seed true b,':')
  change scanNextToken_preprocess (afterValue true b) = .ok (some (outerPrep b,(outerPrepPair b).2)) at h
  rwa [outerChar] at h
lemma outerFound (b : Bool) : (scanNextToken (afterValue true b)).toOption.join.isSome := by cases b <;> native_decide
def afterOuterColon (b : Bool) := (scanNextToken (afterValue true b)).toOption.join.getD (seed true b)
lemma outerStep (b : Bool) : scanNextToken (afterValue true b) = .ok (some (afterOuterColon b)) := result_default_eq _ (outerFound b) (seed true b)
lemma outerRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (outerPrep b).allowDirectives then {outerPrep b with allowDirectives := false,documentEverStarted := true} else outerPrep b)
    ':' = .ok (some (afterOuterColon b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases b <;> native_decide
local instance (t : YamlToken) : Decidable (t = .placeholder) := by
  cases t <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
lemma outerPeek (b : Bool) : (afterValue true b).peek? = some '\n' := by cases b <;> native_decide
lemma outerPhysical (b : Bool) :
    (outerPrep b).inFlow = false ∧ NextIsSep (afterValue true b) ∧ (afterValue true b).needIndentCheck = false ∧
    LastTokenReal (afterValue true b).tokens ∧ (afterValue true b).line < (outerPrep b).line ∧ (afterValue true b).col ≠ 0 ∧
    (outerPrep b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (outerPrep b) := by
  have next : NextIsSep (afterValue true b) := by unfold NextIsSep; rw [outerPeek]; decide
  refine ⟨?_,next,?_,?_,?_,?_,?_⟩
  all_goals try unfold LastTokenReal
  all_goals cases b <;> native_decide
lemma returned (b : Bool) : ValueTraceOrigins (start true b) [] (afterOuterColon b) :=
  (produced true b).actual_landed_colon ((beforeBundle true b).step (step true b))
    (outerWalk b) (outerPhysical b).1 (outerRaw b) (outerPhysical b).2.1 (outerPhysical b).2.2.1
    (outerPhysical b).2.2.2.1 (outerPhysical b).2.2.2.2.1 (outerPhysical b).2.2.2.2.2.1 (outerPhysical b).2.2.2.2.2.2
lemma outerMarked (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterOuterColon b) = [] := by cases b <;> native_decide
lemma nestedConnected (b : Bool) :
    scanNextToken (ActualColonExecuted.afterColon true b) = .ok (some (afterValue true b)) ∧
    scanNextToken (afterValue true b) = .ok (some (afterOuterColon b)) ∧
    CompletedValueTraceOrigins (start true b) [] (afterValue true b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterValue true b) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterOuterColon b) = [] ∧ TDepth0 (start true b) (afterOuterColon b) := by
  exact ⟨step true b,outerStep b,produced true b,marked true b,outerMarked b,(returned b).depth0⟩
lemma pairedOwners (b : Bool) : ∃ gram scan, ScannerSurfCorr (afterValue true b) scan ∧ GStar SSWhite gram scan ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterValue true b) = [0] ∧
    (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols (afterValue true b),
      Owner (start true b) gram (afterValue true b) c ∧ TraceOwner (start true b) gram [] (afterValue true b) c) ∧
    ValueTraceOrigins (start true b) [] (afterOuterColon b) := by
  obtain ⟨gram,scan,corr,white,owners⟩ := (produced true b).original_owners
  exact ⟨gram,scan,corr,white,marked true b,owners,returned b⟩
end ActualValueExecuted
