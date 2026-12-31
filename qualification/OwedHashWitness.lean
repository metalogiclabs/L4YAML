import OwedHashBoundary
import OwedSeedClosure
import Tests.Guards.Proofs.OwedStepSplit
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedHashBoundary
namespace L4YAML.Tests.Guards.OwedHashWitness

def input := "[a # c\n]"
def s₀ := scanSeed input
def s₁ := ((scanNextToken s₀).toOption.join).getD s₀
def s₂ := ((scanNextToken s₁).toOption.join).getD s₁

lemma step₁ : scanNextToken s₀ = .ok (some s₁) := by
  have h : ((scanNextToken s₀).toOption.join).isSome = true := by native_decide
  unfold s₁
  cases he : scanNextToken s₀ with
  | error e => rw [he] at h; change false = true at h; contradiction
  | ok opt =>
    cases opt with
    | none => rw [he] at h; change false = true at h; contradiction
    | some st => rfl
lemma step₂ : scanNextToken s₁ = .ok (some s₂) := by
  have h : ((scanNextToken s₁).toOption.join).isSome = true := by native_decide
  unfold s₂
  cases he : scanNextToken s₁ with
  | error e => rw [he] at h; change false = true at h; contradiction
  | ok opt =>
    cases opt with
    | none => rw [he] at h; change false = true at h; contradiction
    | some st => rfl

lemma prefix₂ : ScanPrefix input s₂ :=
  .step (.step .seed step₁) step₂

lemma no_cursor : ¬ Cursor input s₂ := by
  apply finished_hash_no_cursor (k := 3) (r := [' ','c','\n',']']) (v := .scalar "a" .plain)
  · decide
  · have hc : (surf input s₂).chars = ['#',' ','c','\n',']'] := by native_decide
    have hk : (surf input s₂).col = 3 := by native_decide
    cases hs : surf input s₂ with
    | mk chars col => simp [hs] at hc hk; subst chars; subst col; rfl
  · native_decide
  · native_decide
  · rfl

lemma no_owed : ¬ Owed input s₂ := fun h => no_cursor h.here

lemma seed_step_incompatible (member : ∃ ev, TraceOf input ev)
    (seed : OwedSeed) : ¬ OwedStepFree := by
  intro step
  have h₁ := step input s₀ s₁ member .seed (seed input member) step₁
  have h₂ := step input s₁ s₂ member (.step .seed step₁) h₁ step₂
  exact no_owed h₂

lemma span_free {s s' : SurfPos} (h1 : s.chars.count '-' = 0) (h2 : s.chars.count '.' = 0) :
    SForbiddenFree s s' := by
  intro pre post h _ _ hf
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append,List.count_cons] at h1 h2

lemma comment_sep : SSeparate 0 .flowIn ⟨[' ','#',' ','c','\n',']'],2⟩ ⟨[']'],0⟩ := by
  apply SSeparateLines.commented 0 _ ⟨[']'],0⟩ _
  · apply SSLComments.withComment _ ⟨[']'],0⟩ _
    · apply SSBComment.withSep _ ⟨['#',' ','c','\n',']'],3⟩ ⟨['\n',']'],6⟩ _
      · exact .whites _ _ (.mk _ _ _ (.space _ _) (.nil _))
      · exact .some _ _ (.mk _ _ _ (.cons _ _ _ (.mk _ _ _ (by unfold isCommentTextChar L4YAML.CharPredicates.isLineBreakProp L4YAML.CharPredicates.isLineFeedProp L4YAML.CharPredicates.isCarriageReturnProp; decide)) (.cons _ _ _ (.mk _ _ _ (by unfold isCommentTextChar L4YAML.CharPredicates.isLineBreakProp L4YAML.CharPredicates.isLineFeedProp L4YAML.CharPredicates.isCarriageReturnProp; decide)) (.nil _))))
      · exact .break _ _ (.lf _ _)
    · exact .nil _
  · exact .mk _ _ _ _ (.zero _) (.none _)

lemma flow_a (rest : List Char) (col : Nat) :
    SNsPlain 0 .flowIn ⟨'a' :: rest,col⟩ ⟨rest,col + 1⟩ :=
  .mk 0 .flowIn _ _ _ (.mk .flowIn _ _ _
    (.nonIndicator .flowIn 'a' rest col (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)

lemma exact_flow : TFlowNode 0 .flowOut ⟨input.toList,0⟩ ⟨[],1⟩ [] := by
  exact .content _ _ _ _ _ (.flowSeq _ _ _ _ _
    (.nonempty 0 .flowOut ⟨['[','a',' ','#',' ','c','\n',']'],0⟩
      ⟨['a',' ','#',' ','c','\n',']'],1⟩ ⟨['a',' ','#',' ','c','\n',']'],1⟩ ⟨[']'],0⟩ ⟨[],1⟩ []
      (.mk _ _) (.none _)
      (.single 0 .flowIn _ _ _ [] (.node _ _ _ _ _ (.content _ _ _ _ _ (.plain _ _ _ _ (flow_a _ _))))
        (.some _ _ comment_sep)) (.mk _ _)))

lemma actual_member : TraceOf input [] := by
  refine ⟨1,?_⟩
  let cs := input.toList
  have heof : SSLComments ⟨[],1⟩ ⟨[],1⟩ :=
    .withComment _ _ _ (.noSep _ _ (.eof 1)) (.nil _)
  simpa using TLYamlStream.single ⟨cs,0⟩ ⟨cs,0⟩ ⟨[],1⟩ ⟨[],1⟩ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.flowInBlock 0 .blockIn _ ⟨cs,0⟩ _ _ [] (.inline _ _ _ (.startOfLine cs))
        (by first | exact .of_same | exact .of_succ | decide) exact_flow heof)
      (span_free (by decide) (by decide))))) (.nil _)

lemma seed_refutes_step (seed : OwedSeed) : ¬ OwedStepFree :=
  seed_step_incompatible ⟨[],actual_member⟩ seed

lemma owedStepFree_false : ¬ OwedStepFree :=
  seed_refutes_step L4YAML.Tests.Guards.OwedSeedClosure.owedSeed_universal

#print axioms owedStepFree_false
#print axioms actual_member
#print axioms seed_refutes_step
#print axioms no_cursor
#print axioms seed_step_incompatible
end L4YAML.Tests.Guards.OwedHashWitness
