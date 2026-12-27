import GrammarContextTape
import L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan StreamWidth.Property
open L4YAML.Tests.Guards.GrammarContextTape (inside)

/-- Preserve the grammar's key budget through the source tape. -/
def BoundedKeyLine (a b : SurfPos) : Prop := KeyOneLine a b ∧ b.col ≤ a.col + 1024

lemma boundedNode {n c a b p r} {ev : List Event} (ctx : inside c = true)
    (node : TFlowNode n c a b ev) (sep : GOpt (SSeparate n c) b p)
    (hl : KeyOneLine a p) (hw : ImplicitKeySpan a p) (colon : GLit ':' p r) :
    BoundedKeyLine a p := by
  have path : Path a p := by
    cases c <;> simp [inside] at ctx
    · exact tracePath node sep
    · exact StreamWidth.Property.path ((spanSFlowNode (surfaceTFlowNode node) (.inr rfl)).trans (optsep (.inr rfl) sep))
  refine ⟨hl,?_⟩
  have nb : ¬ BreakBetween a p := by
    rintro ⟨mid, hm, ch, mem, br⟩
    unfold Span at hm
    unfold KeyOneLine at hl
    rw [hm] at hl
    simp only [List.length_append,Nat.add_sub_cancel,List.take_left] at hl
    have := List.all_eq_true.mp hl ch mem
    simp [(isLineBreak_iff ch).mpr br] at this
  obtain ⟨pre,hpre,-,hc⟩ := path.2 nb (by cases colon; simp [atEnd])
  unfold ImplicitKeySpan at hw
  rw [hpre,List.length_append] at hw
  omega

lemma boundedJson {n c a b p r} {ev : List Event} (ctx : inside c = true)
    (node : TCFlowJsonNode n c a b ev) (sep : GOpt (SSeparate n c) b p)
    (hl : KeyOneLine a p) (hw : ImplicitKeySpan a p) (colon : GLit ':' p r) :
    BoundedKeyLine a p := by
  have lift : ∀ {x y e}, TCFlowJsonContent n c x y e → TFlowContent n c x y e := by
    intro x y e h
    cases h with
    | flowSeq _ _ _ _ _ h => exact .flowSeq _ _ _ _ _ h
    | flowMap _ _ _ _ _ h => exact .flowMap _ _ _ _ _ h
    | singleQ _ _ _ _ h => exact .singleQ _ _ _ _ h
    | doubleQ _ _ _ _ h => exact .doubleQ _ _ _ _ h
  apply boundedNode (ev := ev) ctx _ sep hl hw colon
  cases node with
  | content _ _ _ _ _ h => exact .content _ _ _ _ _ (lift h)
  | propsContent _ _ _ _ _ _ _ _ h s t =>
    exact .propsContent _ _ _ _ _ _ _ _ h s (by rintro rfl; cases ctx) (lift t)
