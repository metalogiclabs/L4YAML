import ActualOriginalFlowValuePark
import OriginalImplicitEventReturn
import EventfulFlowExecuted
import OriginalSequencePush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace EventfulOriginalExecuted
open EventfulFlowExecuted
open RebuiltNestedFixture (ok_of_toOption)
def activeIndex (n : Bool) : Nat := if n then 2 else 1
def rootIndex (n b : Bool) := (stage n b (firstIndex n)).indents.size-1
lemma seedFlags (n b : Bool) : (pair n b 0).2='?' ∧ (prep n b 0).inFlow=false ∧
    isKeyCandidate (FlowKeyActive (prep n b 0))=true := by
  cases n <;> cases b <;> native_decide
lemma rootOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (stage n b 1) := by
  obtain ⟨character,block,key⟩ := seedFlags n b
  have walking:=walk n b 0 (by decide)
  rw [character] at walking
  exact seed_question_trace_origins (input n b) walking
    (question_dispatch_of_next walking block key (step n b 0 (by decide))) (step n b 0 (by decide))
lemma nestedFlags (b : Bool) : (pair true b 1).2='?' ∧ (prep true b 1).inFlow=false ∧
    (stage true b 1).currentIndent<((prep true b 1).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators (FlowKeyActive (prep true b 1)) '?').toOption=some (some (stage true b 2)) := by
  cases b <;> native_decide
lemma activeOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (stage n b (activeIndex n)) := by
  cases n with
  | false => exact rootOrigins false b
  | true =>
    obtain ⟨character,block,proper,raw⟩ := nestedFlags b
    have walking:=walk true b 1 (by decide)
    rw [character] at walking
    exact (rootOrigins true b).actual_question_push (bundleAt true b 1 (by decide)) walking block (ok_of_toOption raw) proper
lemma dashFlags (n b : Bool) : let k:=activeIndex n
    (pair n b k).2='-' ∧ (prep n b k).inFlow=false ∧ (stage n b k).currentIndent≤((prep n b k).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators (FlowKeyActive (prep n b k)) '-').toOption=some (some (stage n b (firstIndex n))) := by
  cases n <;> cases b <;> native_decide
lemma initial (n b : Bool) : ∃ (root : Fin (stage n b (firstIndex n)).indents.size) (slot : SurfPos),
    root.val=rootIndex n b ∧ OriginalSequencePending (start n b) [] [] (stage n b (firstIndex n)) root slot := by
  obtain ⟨character,block,proper,raw⟩ := dashFlags n b
  have walking:=walk n b (activeIndex n) (by cases n <;> decide)
  rw [character] at walking
  exact ((activeOrigins n b).actual_dash (bundleAt n b (activeIndex n) (by cases n <;> decide))
    walking block (ok_of_toOption raw) proper).original_frames_at (bundleAt n b (firstIndex n) (by cases n <;> decide))
lemma parkFlags (n b : Bool) (j : Fin 2) : let k:=keyIndex n j
    (prep n b k).allowDirectives=false ∧ (stage n b k).currentIndent<((prep n b k).col:Int) := by
  revert j
  cases n <;> cases b <;> native_decide
lemma park (n b : Bool) (j : Fin 2) {root : Fin (stage n b (keyIndex n j)).indents.size} {slot : SurfPos}
    (current : OriginalSequencePending (start n b) [] (beforeEvents j) (stage n b (keyIndex n j)) root slot)
    (surface : SDepth0 (start n b) (stage n b (keyIndex n j))) :
    ∃ returned : Fin (stage n b (keyIndex n j+5)).indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitValue (start n b) [] (beforeEvents j) (stage n b (keyIndex n j+5)) returned slot [.defineAnchor "a"] := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨character,zero,_,_,raw,_,sync,openedSync,positive,fresh,_,_,_,back,colonChar,colonRaw,block,live,nonempty,observed⟩ := flags n b j
  obtain ⟨noDirectives,proper⟩ := parkFlags n b j
  have openingWalk:=walk n b (keyIndex n j) (by unfold keyIndex; omega)
  rw [character] at openingWalk
  have colonWalk:=walk n b (keyIndex n j+4) (by unfold keyIndex; omega)
  rw [colonChar] at colonWalk
  have active : FlowKeyActive (prep n b (keyIndex n j))=prep n b (keyIndex n j) := by
    unfold FlowKeyActive
    rw [noDirectives]
    rfl
  have openingRaw : scanNextToken_dispatchFlowIndicators (FlowKeyActive (prep n b (keyIndex n j))) '['=.ok (some (stage n b (keyIndex n j+1))) := by
    rw [active]
    exact ok_of_toOption raw
  obtain ⟨keyEvents,returned,same,coupled,produced⟩ := current.actual_flow_value_park surface
    (bundleAt n b _ (by unfold keyIndex; omega)) zero openingWalk openingRaw
    (step n b _ (by unfold keyIndex; omega)) positive proper fresh (by rw [active]; exact sync) openedSync
    (path n b j) (Or.inl back) colonWalk block (ok_of_toOption colonRaw)
    (step n b _ (by unfold keyIndex; omega)) live nonempty
  have eventEq : beforeEvents j++keyEvents=beforeEvents j++[.defineAnchor "a"] := by
    simpa only [List.nil_append] using congrArg Prod.fst (coupled.symm.trans observed)
  have delta : keyEvents=[.defineAnchor "a"] := List.append_cancel_left eventEq
  subst keyEvents
  exact ⟨returned,same,produced⟩
end EventfulOriginalExecuted
