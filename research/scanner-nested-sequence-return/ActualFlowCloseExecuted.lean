import ActualFlowCloseBack
import EventfulFlowExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.ScanStrictCoupling L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace EventfulFlowExecuted
open RebuiltNestedFixture (ok_of_toOption)
lemma actualKeyFromPath (n b : Bool) (j : Fin 2) : ∃ first colon value,
    TImplicitKey first colon [.defineAnchor "a"] ∧
    ScannerSurfCorr (prep n b (keyIndex n j+4)) colon ∧ GLit ':' colon value ∧
    ScannerSurfCorr (stage n b (keyIndex n j+5)) value ∧
    goOut (stage n b (keyIndex n j+4)).tokens.toList []=(beforeEvents j++[.defineAnchor "a"],[]) := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨first,atFirst,motion⟩ := source n b j
  obtain ⟨_,_,_,_,raw,zero,sync,openedSync,positive,fresh,_,_,_,_,character,colonRaw,block,live,nonempty,observed⟩ := flags n b j
  have walking:=walk n b (keyIndex n j+4) (by unfold keyIndex; omega)
  rw [character] at walking
  obtain ⟨colon,value,keyEvents,prepared,token,corr,key,coupled⟩ := motion.actual_implicit_key_from_path
    (ok_of_toOption raw) atFirst zero sync openedSync positive fresh (path n b j)
    walking (ok_of_toOption colonRaw) block live nonempty
  have same : keyEvents=[.defineAnchor "a"] :=
    List.append_cancel_left (congrArg Prod.fst (coupled.symm.trans observed))
  subst keyEvents
  exact ⟨first,colon,value,key,prepared,token,corr,observed⟩
end EventfulFlowExecuted
