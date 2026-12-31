import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace L4YAML.Tests.Guards.FlowCommentRepairWitness

def input := ": [a\n\t#\n ]"

lemma span_free {s s' : SurfPos} (h1 : s.chars.count '-' = 0) (h2 : s.chars.count '.' = 0) :
    SForbiddenFree s s' := by
  intro pre post h _ _ hf
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append] at h1 h2

lemma comment_sep : SSeparate 1 .flowIn ⟨['\n','\t','#','\n',' ',']'],4⟩ ⟨[']'],1⟩ := by
  apply SSeparateLines.commented 1 _ ⟨[' ',']'],0⟩ _
  · apply SSLComments.withComment _ ⟨['\t','#','\n',' ',']'],0⟩ _
    · exact .noSep _ _ (.break _ _ (.lf _ _))
    · refine .cons _ _ _ ?_ (.nil _)
      apply SLComment.mk _ ⟨['#','\n',' ',']'],1⟩ ⟨['\n',' ',']'],2⟩ _
      · exact .whites _ _ (.mk _ _ _ (.tab _ _) (.nil _))
      · exact .some _ _ (.mk _ _ _ (.nil _))
      · exact .break _ _ (.lf _ _)
  · exact .mk _ _ _ _ (.succ 0 _ _ _ (.zero _)) (.none _)

lemma flow_a (rest : List Char) (col : Nat) :
    SNsPlain 1 .flowIn ⟨'a' :: rest,col⟩ ⟨rest,col + 1⟩ :=
  .mk 1 .flowIn _ _ _ (.mk .flowIn _ _ _
    (.nonIndicator .flowIn 'a' rest col (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)

lemma exact_flow : TFlowNode 1 .flowOut ⟨['[','a','\n','\t','#','\n',' ',']'],2⟩ ⟨[],2⟩ [] := by
  exact .content _ _ _ _ _ (.flowSeq _ _ _ _ _
    (.nonempty 1 .flowOut ⟨['[','a','\n','\t','#','\n',' ',']'],2⟩
      ⟨['a','\n','\t','#','\n',' ',']'],3⟩ ⟨['a','\n','\t','#','\n',' ',']'],3⟩ ⟨[']'],1⟩ ⟨[],2⟩ []
      (.mk _ _) (.none _)
      (.single 1 .flowIn _ _ _ [] (.node _ _ _ _ _ (.content _ _ _ _ _ (.plain _ _ _ _ (flow_a _ _))))
        (.some _ _ comment_sep)) (.mk _ _)))

lemma block_value : TBlockNode 1 .blockOut ⟨[' ','[','a','\n','\t','#','\n',' ',']'],1⟩ ⟨[],2⟩ [] := by
  apply TBlockNode.flowInBlock 1 .blockOut _ ⟨['[','a','\n','\t','#','\n',' ',']'],2⟩ ⟨[],2⟩ _ []
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · unfold TopTabOk
    simp
  · exact exact_flow
  · exact .withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _)

lemma block_root : TBlockNode 0 .blockIn ⟨input.toList,0⟩ ⟨[],2⟩ [] := by
  let q : SurfPos := ⟨input.toList,0⟩
  refine .blockMap 0 .blockIn 0 q q q ⟨[],2⟩ [] [] (.none _) (.startOfLine _ _ (.nil _)) ?_
  refine .single 0 q q ⟨[],2⟩ [] (.zero _) ?_
  exact .emptyKeyNode 0 q _ ⟨[],2⟩ [] (.mk _ _) block_value

lemma exact_trace : TraceOf input [] := by
  refine ⟨2,?_⟩
  let cs := input.toList
  simpa using TLYamlStream.single ⟨cs,0⟩ ⟨cs,0⟩ ⟨[],2⟩ ⟨[],2⟩ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ block_root (span_free (by decide) (by decide))))) (.nil _)

lemma exact_member : (∃ ev, TraceOf input ev) ∧ TraceWellFormed input := by
  refine ⟨⟨[],exact_trace⟩,?_⟩
  intro ev h
  have he := traceOf_det h exact_trace
  subst ev
  trivial

lemma repaired_accepts : ∃ docs, parseYaml input = .ok docs := by
  have h : (match parseYaml input with | .ok _ => true | .error _ => false) = true := by native_decide
  cases he : parseYaml input with
  | error e => rw [he] at h; cases h
  | ok docs => exact ⟨docs,rfl⟩

lemma repaired_case : (∃ docs, parseYaml input = .ok docs) ↔ (∃ ev, TraceOf input ev) ∧ TraceWellFormed input :=
  ⟨fun _ => exact_member,fun _ => repaired_accepts⟩
#print axioms exact_member
#print axioms repaired_case
end L4YAML.Tests.Guards.FlowCommentRepairWitness
