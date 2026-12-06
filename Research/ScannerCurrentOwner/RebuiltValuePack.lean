module
public import RebuiltQuestionFlow
public import OwnerRowGeometry
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.CouplingBridge StreamBridge
open L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.IndentStackCover

/- The exact strict closeThenBlock.h_vpack payload, without PackAlt.
   Original ownership supplies the own column and all proper ancestors;
   this does not assume the desired pack as another semantic premise. -/
lemma Owner.valueLines {start gram : SurfPos} {sc : ScannerState} {column : Nat}
    (owner : Owner start gram sc column)
    (top : ∀ nv ∈ markedCols sc, nv ≤ column) :
    ∀ nv ∈ markedCols sc, ∀ line, SSLComments gram line → ExplValueLine start nv line := by
  obtain ⟨question,slot,token,key,complete,ancestors⟩ := owner
  intro nv marked line comments
  by_cases own : nv = column
  · subst nv
    intro ind value indentation colon ending node
    exact ResumeFrames.one (complete ending
      (.explicit _ _ _ _ _ _ _ token (key line comments) indentation colon node))
  · have below : nv < column := Nat.lt_of_le_of_ne (top nv marked) own
    exact ancestors nv marked below line (.explicitEmpty _ _ _ _ token (key line comments))
      line (.nil _ _)

lemma FrozenRootQuestion.marked_le {start question slot : SurfPos} {sc : ScannerState}
    (frozen : FrozenRootQuestion start question slot sc)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) :
    ∀ nv ∈ markedCols sc, nv ≤ question.col := by
  obtain ⟨_,level,top,column,_⟩ := frozen
  intro nv marked
  obtain ⟨old,atColumn⟩ := marked_row marked
  have ordered := mono.le_last level.val level.isLt old.val old.isLt
    (by have := old.isLt; omega)
  rw [column,← atColumn]
  exact Int.toNat_le_toNat ordered

lemma RebuiltQuestionFlow.close_valuePack {start question slot opening : SurfPos}
    {before after : ScannerState}
    (phase : RebuiltQuestionFlow start question slot opening before)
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
