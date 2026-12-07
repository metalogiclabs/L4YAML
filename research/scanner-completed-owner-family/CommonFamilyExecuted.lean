import CommonActualColon
import OriginalFlowExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace CommonFamilyExecuted
open OriginalFlowExecuted (start seed opened)
open RebuiltNestedFixture (result_default_eq)
def flowState (n b : Bool) : Nat → ScannerState
  | 0 => opened n b
  | k+1 => (scanNextToken (flowState n b k)).toOption.join.getD (flowState n b k)
abbrev closed (n b : Bool) := flowState n b 5
lemma flowSteps (n b : Bool) : ∀ i : Fin 5,
    scanNextToken (flowState n b i.val) = .ok (some (flowState n b (i.val+1))) := by
  have data : ∀ i : Fin 5, (scanNextToken (flowState n b i.val)).toOption = some (some (flowState n b (i.val+1))) := by
    cases n <;> cases b <;> native_decide
  exact fun i => RebuiltNestedFixture.ok_of_toOption (data i)
lemma flowPositive (n b : Bool) : ∀ i : Fin 4, 1 ≤ (flowState n b (i.val+1)).flowLevel := by
  cases n <;> cases b <;> native_decide
lemma flowZero (n b : Bool) : (closed n b).flowLevel = 0 := by cases n <;> cases b <;> native_decide
lemma actualPath (n b : Bool) : FlowClosePath (opened n b) (closed n b) :=
  .step (flowSteps n b ⟨0,by decide⟩) (flowPositive n b ⟨0,by decide⟩)
    (.step (flowSteps n b ⟨1,by decide⟩) (flowPositive n b ⟨1,by decide⟩)
    (.step (flowSteps n b ⟨2,by decide⟩) (flowPositive n b ⟨2,by decide⟩)
    (.step (flowSteps n b ⟨3,by decide⟩) (flowPositive n b ⟨3,by decide⟩)
      (.close (flowSteps n b ⟨4,by decide⟩) (flowZero n b)))))
def assurance : List Event := [.defineAnchor "x",.useAlias "x"]
lemma closedEvents (n b : Bool) : goOut (closed n b).tokens.toList [] = (assurance,[]) := by
  cases n <;> cases b <;> native_decide
lemma closedFamily (n b : Bool) : CompletedOwnerFamily (start n b) assurance (closed n b) := by
  obtain ⟨events,family⟩ := (OriginalFlowExecuted.produced n b).owner_family (actualPath n b)
  obtain ⟨_,_,_,state,coupled⟩ := family.state
  have actual := (Prod.mk.inj (state.events.symm.trans (closedEvents n b))).1
  have same : events = assurance := by simpa only [List.nil_append] using coupled.symm.trans actual
  simpa only [same,List.nil_append] using family
lemma closedDepth (n b : Bool) : Depth0 (start n b) (closed n b) :=
  ((OriginalFlowExecuted.produced n b).close_path (actualPath n b)).1
lemma colonPrepFound (n b : Bool) : (scanNextToken_preprocess (closed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def colonPair (n b : Bool) := (scanNextToken_preprocess (closed n b)).toOption.join.getD (seed n b,':')
abbrev colonPrep (n b : Bool) := (colonPair n b).1
lemma colonChar (n b : Bool) : (colonPair n b).2 = ':' := by cases n <;> cases b <;> native_decide
lemma colonWalk (n b : Bool) : scanNextToken_preprocess (closed n b) = .ok (some (colonPrep n b,':')) := by
  have h := result_default_eq (scanNextToken_preprocess (closed n b)) (colonPrepFound n b) (seed n b,':')
  change scanNextToken_preprocess (closed n b) = .ok (some (colonPrep n b,(colonPair n b).2)) at h
  rwa [colonChar] at h
lemma colonFound (n b : Bool) : (scanNextToken (closed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterColon (n b : Bool) := (scanNextToken (closed n b)).toOption.join.getD (seed n b)
lemma colonStep (n b : Bool) : scanNextToken (closed n b) = .ok (some (afterColon n b)) :=
  result_default_eq _ (colonFound n b) (seed n b)
lemma colonRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (colonPrep n b).allowDirectives then {colonPrep n b with allowDirectives := false,documentEverStarted := true} else colonPrep n b)
    ':' = .ok (some (afterColon n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
local instance (t : YamlToken) : Decidable (t = .placeholder) := by
  cases t <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
lemma beforePeek (n b : Bool) : (closed n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma colonPhysical (n b : Bool) : (colonPrep n b).inFlow = false ∧ NextIsSep (closed n b) ∧
    (closed n b).needIndentCheck = false ∧ LastTokenReal (closed n b).tokens ∧
    (closed n b).line < (colonPrep n b).line ∧ (closed n b).col ≠ 0 ∧
    (colonPrep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (colonPrep n b) := by
  have next : NextIsSep (closed n b) := by unfold NextIsSep; rw [beforePeek]; decide
  refine ⟨?_,next,?_,?_,?_,?_,?_⟩
  all_goals try unfold LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma leafPrepFound (n b : Bool) : (scanNextToken_preprocess (afterColon n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def leafPair (n b : Bool) := (scanNextToken_preprocess (afterColon n b)).toOption.join.getD (seed n b,'b')
abbrev leafPrep (n b : Bool) := (leafPair n b).1
lemma leafChar (n b : Bool) : (leafPair n b).2 = 'b' := by cases n <;> cases b <;> native_decide
lemma leafWalk (n b : Bool) : scanNextToken_preprocess (afterColon n b) = .ok (some (leafPrep n b,'b')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterColon n b)) (leafPrepFound n b) (seed n b,'b')
  change scanNextToken_preprocess (afterColon n b) = .ok (some (leafPrep n b,(leafPair n b).2)) at h
  rwa [leafChar] at h
lemma leafFound (n b : Bool) : (scanNextToken (afterColon n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterValue (n b : Bool) := (scanNextToken (afterColon n b)).toOption.join.getD (seed n b)
lemma leafStep (n b : Bool) : scanNextToken (afterColon n b) = .ok (some (afterValue n b)) := result_default_eq _ (leafFound n b) (seed n b)
lemma leafRaw (n b : Bool) : scanNextToken_dispatchContent
    (if (leafPrep n b).allowDirectives then {leafPrep n b with allowDirectives := false,documentEverStarted := true} else leafPrep n b)
    'b' = .ok (afterValue n b) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma leafPhysical (n b : Bool) : (leafPrep n b).inFlow = false ∧
    ((if (leafPrep n b).allowDirectives then {leafPrep n b with allowDirectives := false,documentEverStarted := true} else leafPrep n b).col = 0 →
      atDocumentBoundary (if (leafPrep n b).allowDirectives then {leafPrep n b with allowDirectives := false,documentEverStarted := true} else leafPrep n b) = false) ∧
    (afterColon n b).col ≤ (leafPrep n b).col := by cases n <;> cases b <;> native_decide
lemma produced (n b : Bool) : CompletedValueTraceOrigins (start n b) assurance (afterValue n b) := by
  apply (closedFamily n b).actual_colon_value (closedDepth n b).2.2 (colonWalk n b) (colonPhysical n b).1
    (colonRaw n b) (colonStep n b) (colonPhysical n b).2.1 (colonPhysical n b).2.2.1
    (colonPhysical n b).2.2.2.1 (colonPhysical n b).2.2.2.2.1 (colonPhysical n b).2.2.2.2.2.1 (colonPhysical n b).2.2.2.2.2.2
    (leafWalk n b) (leafPhysical n b).1 (leafPhysical n b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact leafRaw n b
  · exact (leafPhysical n b).2.2
lemma marked (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b) = if n then [0] else [] := by
  cases n <;> cases b <;> native_decide
lemma returnedFamily (n b : Bool) : CompletedOwnerFamily (start n b) assurance (afterValue n b) :=
  (produced n b).owner_family
lemma connected (n b : Bool) :
    CompletedOwnerFamily (start n b) assurance (closed n b) ∧
    CompletedValueTraceOrigins (start n b) assurance (afterValue n b) ∧
    CompletedOwnerFamily (start n b) assurance (afterValue n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterValue n b) = (if n then [0] else []) ∧ assurance ≠ [] :=
  ⟨closedFamily n b,produced n b,returnedFamily n b,marked n b,by decide⟩
lemma outerPrepFound (b : Bool) : (scanNextToken_preprocess (afterValue true b)).toOption.join.isSome := by cases b <;> native_decide
def outerPair (b : Bool) := (scanNextToken_preprocess (afterValue true b)).toOption.join.getD (seed true b,':')
abbrev outerPrep (b : Bool) := (outerPair b).1
lemma outerChar (b : Bool) : (outerPair b).2 = ':' := by cases b <;> native_decide
lemma outerWalk (b : Bool) : scanNextToken_preprocess (afterValue true b) = .ok (some (outerPrep b,':')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterValue true b)) (outerPrepFound b) (seed true b,':')
  change scanNextToken_preprocess (afterValue true b) = .ok (some (outerPrep b,(outerPair b).2)) at h
  rwa [outerChar] at h
lemma outerFound (b : Bool) : (scanNextToken (afterValue true b)).toOption.join.isSome := by cases b <;> native_decide
def afterOuterColon (b : Bool) := (scanNextToken (afterValue true b)).toOption.join.getD (seed true b)
lemma outerStep (b : Bool) : scanNextToken (afterValue true b) = .ok (some (afterOuterColon b)) := result_default_eq _ (outerFound b) (seed true b)
lemma outerRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (outerPrep b).allowDirectives then {outerPrep b with allowDirectives := false,documentEverStarted := true} else outerPrep b)
    ':' = .ok (some (afterOuterColon b)) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases b <;> native_decide
lemma outerPeek (b : Bool) : (afterValue true b).peek? = some '\n' := by cases b <;> native_decide
lemma outerPhysical (b : Bool) : (outerPrep b).inFlow = false ∧ NextIsSep (afterValue true b) ∧
    (afterValue true b).needIndentCheck = false ∧ LastTokenReal (afterValue true b).tokens ∧
    (afterValue true b).line < (outerPrep b).line ∧ (afterValue true b).col ≠ 0 ∧
    (outerPrep b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (outerPrep b) := by
  have next : NextIsSep (afterValue true b) := by unfold NextIsSep; rw [outerPeek]; decide
  refine ⟨?_,next,?_,?_,?_,?_,?_⟩
  all_goals try unfold LastTokenReal
  all_goals cases b <;> native_decide

lemma finalPrepFound (b : Bool) : (scanNextToken_preprocess (afterOuterColon b)).toOption.join.isSome := by cases b <;> native_decide
def finalPair (b : Bool) := (scanNextToken_preprocess (afterOuterColon b)).toOption.join.getD (seed true b,'c')
abbrev finalPrep (b : Bool) := (finalPair b).1
lemma finalChar (b : Bool) : (finalPair b).2 = 'c' := by cases b <;> native_decide
lemma finalWalk (b : Bool) : scanNextToken_preprocess (afterOuterColon b) = .ok (some (finalPrep b,'c')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterOuterColon b)) (finalPrepFound b) (seed true b,'c')
  change scanNextToken_preprocess (afterOuterColon b) = .ok (some (finalPrep b,(finalPair b).2)) at h
  rwa [finalChar] at h
lemma finalFound (b : Bool) : (scanNextToken (afterOuterColon b)).toOption.join.isSome := by cases b <;> native_decide
def afterFinalValue (b : Bool) := (scanNextToken (afterOuterColon b)).toOption.join.getD (seed true b)
lemma finalStep (b : Bool) : scanNextToken (afterOuterColon b) = .ok (some (afterFinalValue b)) := result_default_eq _ (finalFound b) (seed true b)
lemma finalRaw (b : Bool) : scanNextToken_dispatchContent
    (if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b)
    'c' = .ok (afterFinalValue b) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases b <;> native_decide
lemma finalPhysical (b : Bool) : (finalPrep b).inFlow = false ∧
    ((if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b).col = 0 →
      atDocumentBoundary (if (finalPrep b).allowDirectives then {finalPrep b with allowDirectives := false,documentEverStarted := true} else finalPrep b) = false) ∧
    (afterOuterColon b).col ≤ (finalPrep b).col := by cases b <;> native_decide

lemma repeated (b : Bool) : CompletedValueTraceOrigins (start true b) assurance (afterFinalValue b) := by
  apply (returnedFamily true b).actual_colon_value
    (((closedDepth true b).2.2.step (colonStep true b)).step (leafStep true b))
    (outerWalk b) (outerPhysical b).1 (outerRaw b) (outerStep b)
    (outerPhysical b).2.1 (outerPhysical b).2.2.1 (outerPhysical b).2.2.2.1
    (outerPhysical b).2.2.2.2.1 (outerPhysical b).2.2.2.2.2.1 (outerPhysical b).2.2.2.2.2.2
    (finalWalk b) (finalPhysical b).1 (finalPhysical b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact finalRaw b
  · exact (finalPhysical b).2.2
lemma finalMarked (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterFinalValue b) = [] := by cases b <;> native_decide
lemma repeatedConnected (b : Bool) :
    CompletedOwnerFamily (start true b) assurance (closed true b) ∧
    CompletedOwnerFamily (start true b) assurance (afterValue true b) ∧
    CompletedValueTraceOrigins (start true b) assurance (afterFinalValue b) ∧
    CompletedOwnerFamily (start true b) assurance (afterFinalValue b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterValue true b) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterFinalValue b) = [] ∧ assurance ≠ [] :=
  ⟨closedFamily true b,returnedFamily true b,repeated b,(repeated b).owner_family,marked true b,finalMarked b,by decide⟩

/-- The concrete actual event prefix cannot be replaced by the old empty
prefix. The common interface's current-state coupling rejects the loss. -/
lemma erasedPrefixRefuted (n b : Bool) : ¬ CompletedOwnerFamily (start n b) [] (closed n b) := by
  intro family
  obtain ⟨_,_,_,state,coupled⟩ := family.state
  have actual := (Prod.mk.inj (state.events.symm.trans (closedEvents n b))).1
  have erased : assurance = [] := actual.symm.trans coupled
  simp [assurance] at erased

end CommonFamilyExecuted
