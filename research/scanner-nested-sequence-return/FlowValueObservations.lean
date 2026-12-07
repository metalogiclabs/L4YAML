import FlowValueOriginalSeed
import OriginalImplicitFlowValue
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
lemma zeros (n b v : Bool) : (stage n b v (firstIndex n+4)).flowLevel=0 ∧ (stage n b v (firstIndex n+5)).flowLevel=0 ∧
    (stage n b v (firstIndex n+5+valueLength v)).flowLevel=0 ∧ (stage n b v (firstIndex n+6+valueLength v)).flowLevel=0 := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma valueFlags (n b v : Bool) : let k:=firstIndex n+5
    (pair n b v k).2='[' ∧ (prep n b v k).allowDirectives=false ∧
    (scanNextToken_dispatchFlowIndicators (FlowKeyActive (prep n b v k)) '[').toOption=some (some (stage n b v (k+1))) ∧
    1≤(stage n b v (k+1)).flowLevel ∧ (stage n b v k).currentIndent<((prep n b v k).col:Int) ∧
    (∀ j : Fin 4,0<j.val → j.val<valueLength v → 1≤(stage n b v (k+j.val)).flowLevel) ∧
    goOut (stage n b v (k+valueLength v)).tokens.toList []=([.defineAnchor "a"]++valueEvents v,[]) := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma valuePath (n b v : Bool) : FlowClosePath (stage n b v (firstIndex n+6)) (stage n b v (firstIndex n+5+valueLength v)) := by
  have positive:=(valueFlags n b v).2.2.2.2.2.1
  have zero:=(zeros n b v).2.2.1
  cases v with
  | false =>
    exact .step (step n b false _ (by simp [valueLength] <;> omega)) (positive ⟨2,by decide⟩ (by decide) (by decide))
      (.close (step n b false _ (by simp [valueLength] <;> omega)) zero)
  | true =>
    exact .step (step n b true _ (by simp [valueLength] <;> omega)) (positive ⟨2,by decide⟩ (by decide) (by decide))
      (.step (step n b true _ (by simp [valueLength] <;> omega)) (positive ⟨3,by decide⟩ (by decide) (by decide))
        (.close (step n b true _ (by simp [valueLength] <;> omega)) zero))
lemma returnFlags (n b v : Bool) : let k:=firstIndex n+5+valueLength v
    (pair n b v k).2='-' ∧ (prep n b v k).inFlow=false ∧
    (scanNextToken_dispatchBlockIndicators (FlowKeyActive (prep n b v k)) '-').toOption=some (some (stage n b v (k+1))) ∧
    (stage n b v k).peek?=some '\n' ∧ (stage n b v k).needIndentCheck=false ∧ LastTokenReal (stage n b v k).tokens ∧
    (stage n b v k).line<(prep n b v k).line ∧ (stage n b v k).col≠0 ∧
    rootIndex n b v<(stage n b v k).indents.size-1 ∧
    ((stage n b v k).indents[rootIndex n b v]?).map IndentEntry.column=some ((prep n b v k).col:Int) := by
  unfold LastTokenReal
  cases n <;> cases b <;> cases v <;> native_decide
end FlowValueOriginalExecuted
