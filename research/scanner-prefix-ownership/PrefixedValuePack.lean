module
public import PrefixedQuestionFlow
public import RebuiltValuePack
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.CouplingBridge StreamBridge
open L4YAML.Proofs.NodeProduction L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.Serialization.SerializationWellFormed

lemma PrefixedQuestion.marked_le {start question slot : SurfPos} {prior : List Event} {sc : ScannerState}
    (frozen : PrefixedQuestion start question slot prior sc)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) :
    ∀ nv ∈ markedCols sc, nv ≤ question.col := by
  obtain ⟨_,level,top,column,_⟩ := frozen
  intro nv marked
  obtain ⟨old,atColumn⟩ := marked_row marked
  have ordered := mono.le_last level.val level.isLt old.val old.isLt
    (by have := old.isLt; omega)
  rw [column,← atColumn]
  exact Int.toNat_le_toNat ordered

lemma PrefixedQuestionFlow.close_valuePack {start question slot opening : SurfPos} {prior : List Event}
    {before after : ScannerState}
    (phase : PrefixedQuestionFlow start question slot opening prior before)
    (step : scanNextToken before = .ok (some after)) (zero : after.flowLevel = 0) :
    Depth0 start after ∧ ∃ gram, ScannerSurfCorr after gram ∧
      ∃ ns : List Nat, MarkedColsIn after ns ∧ ∀ nv ∈ ns,
        ∀ line ind value, SSLComments gram line → SIndent nv line ind → GLit ':' ind value →
        ∀ ending, SBlockIndented nv .blockOut value ending →
          ResumeFrames (SLYamlStream start) [FrameLevel.map nv] ending := by
  have paid := phase.close step zero
  obtain ⟨positive,frozen,_,_⟩ := phase
  have flow : before.inFlow = true :=
    inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
  obtain ⟨depth,gram,_,corr,_,_,owner,_⟩ := paid
  have current := frozen.flow_step flow step
  have lines := owner.valueLines (current.marked_le depth.2.2.mono)
  exact ⟨depth,gram,corr,markedCols after,MarkedColsIn.self after,
    fun nv marked line ind value comments indentation colon ending node =>
      lines nv marked line comments ind value indentation colon ending node⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
