import GrammarOwnedColonCut
import GrammarDualCut
import GrammarTrackedCut
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOriginAlignment
namespace L4YAML.Tests.Guards.GrammarOwnedCut

lemma chain_spans {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced false .quiet .any .any s m := by
  induction h with
  | nil => exact empty
  | skip _ _ _ _ _ hc _ ih => exact seq (oneSep (P:=.any) (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact seq (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact seq (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact seq (anyDoc hd) ih

/-- Exact source literal and the physical endpoint of a native indicator.
The scanner's indentation stack is retained, even across a nested flow
open or close. This is consumed by the continuing source layout scope. -/
def NativeLiteralReceipt (p t : ScannerState) (c : Char) : Prop :=
  ∃ q r, ScannerSurfCorr p q ∧ GLit c q r ∧ ScannerSurfCorr t r ∧ t.indents=p.indents

/-- The source grammar and actual native origin ledger form one cut. -/
def OwnedCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col before after ps live ex ks o,
    skipSep q = skipSep (surf i s) ∧
    RoleRel s.flowStack.toList.reverse (nativeRole s) before ∧
    Tape q ⟨[],col⟩ s.flowStack.toList.reverse [] before after ps [false] live ex 0 true ∧
    Sync s ps (activeMark s) ∧ Aligned s ks o live ∧ ExplicitAligned s ex ∧
    (s.flowStack.toList.reverse ≠ [] → LastTokenReal s.tokens) ∧
    (s.inFlow = true → nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)

theorem cut_seed {i : String} (h : Member i) : OwnedCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h.1
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := seq (gstar (fun h => oneSep (P:=.any) (.lineComment h)) hmark) (chain_spans hch)
  obtain ⟨after,q,hta,_,he⟩ := hbal [] rfl (by simp) .mid trivial false [] trivial
  have he' : q = false := he
  subst q
  refine ⟨behindMark i.toList,col,.mid,after,[false],[],[],#[],none,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · exact Or.inl (L4YAML.Tests.Guards.GrammarTapeNext.seed_stack i)
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; exact hta
  · exact Sync.zero (scanSeed_depth0 i).1
  · exact Aligned.seed (scanSeed_depth0 i).1
  · apply ExplicitAligned.seed
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; simp
  · intro hflow; simp [ScannerState.inFlow,(scanSeed_depth0 i).1] at hflow

/-- The dual source cut is strictly stronger than the already checked cut:
forgetting only explicit notes recovers the exact existing source invariant. -/
theorem erase {i : String} {s : ScannerState} (h : OwnedCut i s) :
    L4YAML.Tests.Guards.GrammarTrackedCut.TrackedCut i s := by
  obtain ⟨q,col,u,v,ps,live,ex,ks,o,hq,hrole,ht,hphase,hAlign,_,hreal,hfresh⟩ := h
  exact ⟨q,col,u,v,ps,live,ks,o,hq,hrole,ht.erase.erase,hphase,hAlign,hreal,hfresh⟩

theorem eraseDual {i : String} {s : ScannerState} (h : OwnedCut i s) :
    L4YAML.Tests.Guards.GrammarDualCut.DualCut i s := by
  obtain ⟨q,col,u,v,ps,live,ex,ks,o,hq,hrole,ht,hphase,hAlign,hExplicit,hreal,hfresh⟩ := h
  exact ⟨q,col,u,v,ps,live,ex,ks,o,hq,hrole,ht.erase,hphase,hAlign,hExplicit,hreal,hfresh⟩

#print axioms eraseDual
#print axioms erase
#print axioms cut_seed
end L4YAML.Tests.Guards.GrammarOwnedCut
