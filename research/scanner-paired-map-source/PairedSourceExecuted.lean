import PairedQuestionSources
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PairedSourceExecuted
open RebuiltNestedFixture

lemma firstRaw : scanNextToken_dispatchBlockIndicators
    (if firstPrep.1.allowDirectives then
      {firstPrep.1 with allowDirectives := false,documentEverStarted := true} else firstPrep.1)
    '?' = .ok (some root) := by
  have block : firstPrep.1.inFlow = false := by
    have flow := preprocess_preserves_flowLevel seed firstPrep.1 '?' prepEq
    have zero := (scanSeed_depth0 input).1
    unfold ScannerState.inFlow; rw [flow,zero]; rfl
  exact question_dispatch_of_next prepEq block candidate rootStep

lemma rootPhase : QuestionSourcePairs start [] root := seed_question_phase input prepEq firstRaw

/-- Every source/context/parent premise comes from the actual root
    producer and the same paired invariant. Only runtime observations and
    one real whitespace opening are reused from the old fixture. -/
lemma nestedPhase : QuestionSourcePairs start [] nested := by
  obtain ⟨q,oldSlot,level,top,column,token,corr,_,original⟩ := rootPhase.parent
  have slotEq : oldSlot = rootSlot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans rootCursor
  subst oldSlot
  have qEq : q = start := left_unique token (.mk _ _)
  subst q
  have levelEq : level = rootRow := Fin.ext (by change level.val = 1; have := sizes.1; omega)
  subst level
  have keyTop : root.explicitKeyCol ≤ root.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := rootPhase.produced.1
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop rightLanding
  have row : prep.indents[oldParent] = root.indents[rootRow] := by simp only [arrays.1]; rfl
  have parentSource := original.preprocess walk row
  obtain ⟨actual,atActual⟩ := scanNextToken_preprocess_corr root rootSlot corr prep '?' walk
  have atQ : ScannerSurfCorr prep nestedQ :=
    ((TracePrefixRuntimeFixture.cursor_eq atActual).symm.trans prepCursor) ▸ atActual
  obtain ⟨frame,family,question,slot,child,top,col,token,atSlot,surface,parent,trace,history,blockPos,closedEvents,openEvents,state,pending,coupled⟩ := rootPhase.produced
  have stateAtPrep : DocBridge.TSLYamlStream start prep blockPos closedEvents openEvents [] :=
    ⟨state.stream,(preprocess_goOut walk).trans state.events⟩
  have rootBundle := (scanSeed_depth0 input).2.2.2.step rootStep
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk rootBundle.sound rootBundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk rootBundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk rootBundle.mono
  exact paired_question_push (rootPhase.sources.preprocess walk) parentSource stateAtPrep coupled
    atQ (preprocess_some_peek walk) flags.2.1 dispatch sound.slots base mono flags.2.2.1
    (by native_decide) rfl (by change 2 = prep.indents.size; exact sizes.2.1.symm) rfl typedOpening

/-- The paired family is preserved through the ACTUAL nested collection
    and first outer close, retaining both original maps and both marks. -/
lemma pairsAtClose : MappingSourcePairs start closed ∧
    L4YAML.Proofs.RegisterWitness.markedCols closed = [0,2] := by
  have family := nestedPhase.sources.preprocess openWalk
  have raw := flow_open_dispatch_of_next openedStep zeroDepths.2.2 openPositive openWalk
  have clear : openPrep.allowDirectives = false := by native_decide
  simp only [clear,Bool.false_eq_true,↓reduceIte] at raw
  have openedFamily := family.flow_dispatch raw
  have closedZero : closed.flowLevel = 0 := by native_decide
  have path : FlowClosePath opened closed := .step middleStep middlePositive (.close closedStep closedZero)
  exact ⟨openedFamily.flow_path openPositive path,by native_decide⟩

end PairedSourceExecuted
