import ActualOriginalFlowValuePark
import OriginalImplicitEventReturn
import FlowValueKeyExecuted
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
namespace FlowValueOriginalExecuted
open FlowValueKeyExecuted
open RebuiltNestedFixture (ok_of_toOption)
def activeIndex (n : Bool) : Nat := if n then 2 else 1
def rootIndex (n b v : Bool) := (stage n b v (firstIndex n)).indents.size-1
lemma seedFlags (n b v : Bool) : (pair n b v 0).2='?' ∧ (prep n b v 0).inFlow=false ∧
    isKeyCandidate (FlowKeyActive (prep n b v 0))=true := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma rootOrigins (n b v : Bool) : QuestionTraceOrigins (start n b v) [] (stage n b v 1) := by
  obtain ⟨character,block,key⟩ := seedFlags n b v
  have walking:=walk n b v 0 (by omega)
  rw [character] at walking
  exact seed_question_trace_origins (input n b v) walking
    (question_dispatch_of_next walking block key (step n b v 0 (by omega))) (step n b v 0 (by omega))
lemma nestedFlags (b v : Bool) : (pair true b v 1).2='?' ∧ (prep true b v 1).inFlow=false ∧
    (stage true b v 1).currentIndent<((prep true b v 1).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators (FlowKeyActive (prep true b v 1)) '?').toOption=some (some (stage true b v 2)) := by
  cases b <;> cases v <;> native_decide
lemma activeOrigins (n b v : Bool) : QuestionTraceOrigins (start n b v) [] (stage n b v (activeIndex n)) := by
  cases n with
  | false => exact rootOrigins false b v
  | true =>
    obtain ⟨character,block,proper,raw⟩ := nestedFlags b v
    have walking:=walk true b v 1 (by omega)
    rw [character] at walking
    exact (rootOrigins true b v).actual_question_push (bundleAt true b v 1 (by omega)) walking block (ok_of_toOption raw) proper
lemma dashFlags (n b v : Bool) : let k:=activeIndex n
    (pair n b v k).2='-' ∧ (prep n b v k).inFlow=false ∧ (stage n b v k).currentIndent≤((prep n b v k).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators (FlowKeyActive (prep n b v k)) '-').toOption=some (some (stage n b v (firstIndex n))) := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma initial (n b v : Bool) : ∃ (root : Fin (stage n b v (firstIndex n)).indents.size) (slot : SurfPos),
    root.val=rootIndex n b v ∧ OriginalSequencePending (start n b v) [] [] (stage n b v (firstIndex n)) root slot := by
  obtain ⟨character,block,proper,raw⟩ := dashFlags n b v
  have walking:=walk n b v (activeIndex n) (by cases n <;> simp [activeIndex,firstIndex] <;> omega)
  rw [character] at walking
  exact ((activeOrigins n b v).actual_dash (bundleAt n b v (activeIndex n) (by cases n <;> simp [activeIndex,firstIndex] <;> omega))
    walking block (ok_of_toOption raw) proper).original_frames_at (bundleAt n b v (firstIndex n) (by cases n <;> simp [firstIndex] <;> omega))
lemma parkFlags (n b v : Bool) (j : Fin 2) : let k:=keyIndex n v j
    (prep n b v k).allowDirectives=false ∧ (stage n b v k).currentIndent<((prep n b v k).col:Int) := by
  revert j
  cases n <;> cases b <;> cases v <;> native_decide
lemma park (n b v : Bool) (j : Fin 2) {root : Fin (stage n b v (keyIndex n v j)).indents.size} {slot : SurfPos}
    (current : OriginalSequencePending (start n b v) [] (beforeEvents v j) (stage n b v (keyIndex n v j)) root slot)
    (surface : SDepth0 (start n b v) (stage n b v (keyIndex n v j))) :
    ∃ returned : Fin (stage n b v (keyIndex n v j+5)).indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitValue (start n b v) [] (beforeEvents v j) (stage n b v (keyIndex n v j+5)) returned slot [.defineAnchor "a"] := by
  have upper:=bounds n
  have vb:=valueBounds v
  have jBound:=j.isLt
  obtain ⟨character,zero,_,_,raw,_,sync,openedSync,positive,fresh,_,_,_,back,colonChar,colonRaw,block,live,nonempty,observed⟩ := flags n b v j
  obtain ⟨noDirectives,proper⟩ := parkFlags n b v j
  have openingWalk:=walk n b v (keyIndex n v j) (by cases v <;> simp [keyIndex,valueLength] <;> omega)
  rw [character] at openingWalk
  have colonWalk:=walk n b v (keyIndex n v j+4) (by cases v <;> simp [keyIndex,valueLength] <;> omega)
  rw [colonChar] at colonWalk
  have active : FlowKeyActive (prep n b v (keyIndex n v j))=prep n b v (keyIndex n v j) := by
    unfold FlowKeyActive
    rw [noDirectives]
    rfl
  have openingRaw : scanNextToken_dispatchFlowIndicators (FlowKeyActive (prep n b v (keyIndex n v j))) '['=.ok (some (stage n b v (keyIndex n v j+1))) := by
    rw [active]
    exact ok_of_toOption raw
  obtain ⟨keyEvents,returned,same,coupled,produced⟩ := current.actual_flow_value_park surface
    (bundleAt n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) zero openingWalk openingRaw
    (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) positive proper fresh (by rw [active]; exact sync) openedSync
    (path n b v j) colonWalk block (ok_of_toOption colonRaw)
    (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) live nonempty
  have eventEq : beforeEvents v j++keyEvents=beforeEvents v j++[.defineAnchor "a"] := by
    simpa only [List.nil_append] using congrArg Prod.fst (coupled.symm.trans observed)
  have delta : keyEvents=[.defineAnchor "a"] := List.append_cancel_left eventEq
  subst keyEvents
  exact ⟨returned,same,produced⟩
end FlowValueOriginalExecuted
