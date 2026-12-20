import L4YAML.Proofs.Serialization.TraceOf.Converse
namespace L4YAML.Tests.ColonAudit
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
abbrev p0 : SurfPos := ⟨['?', '\n', ':', '*', 'x', ' ', ':'], 0⟩
abbrev p1 : SurfPos := ⟨['\n', ':', '*', 'x', ' ', ':'], 1⟩
abbrev p2 : SurfPos := ⟨[':', '*', 'x', ' ', ':'], 0⟩
abbrev p3 : SurfPos := ⟨['*', 'x', ' ', ':'], 1⟩
abbrev p4 : SurfPos := ⟨[' ', ':'], 3⟩
abbrev p5 : SurfPos := ⟨[':'], 4⟩
abbrev p6 : SurfPos := ⟨[], 5⟩
abbrev ev : List Event := [Event.useAlias "x"]

lemma free : SForbiddenFree p0 p6 := by
  intro pre post hs _ _ hf
  have hc : post.count '-' ≤ 1 ∧ post.count '.' = 0 := by
    have h1 := congrArg (List.count '-') hs
    have h2 := congrArg (List.count '.') hs
    simp [List.count_append] at h1 h2
    omega
  cases hf <;> simp at hc


lemma alias : TFlowNode 0 .blockKey p3 p4 ev :=
  .alias 0 .blockKey p3 p4 _ ⟨SCNsAliasNode.mk _ 1 p4
    (GPlus.mk _ _ _ (GChar.mk 'x' _ 2 (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
    (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsAnchorChar isNsChar; decide)), by decide⟩
lemma key : TImplicitKey p3 p5 ev :=
  .jsonKey _ p4 _ ev alias (.some _ _ (.whites _ _ (GPlus.mk _ _ _ (SSWhite.space _ 3) (.nil _))))
lemma value : TBlockIndented 0 .blockOut p3 p6 ev :=
  .compactMap 0 .blockOut 0 p3 p3 p6 ev (.zero _)
    (.mk 1 p3 p6 p6 ev [] (.implicitKeyEmpty 1 p3 p5 p6 p6 ev key (GLit.mk _ 4)
      (.withComment _ _ _ (.noSep _ _ (.eof 5)) (.nil _))) (.nil _ _))
lemma entry : TBlockMapEntry 0 p0 p6 ev :=
  .explicit 0 p0 p1 p2 p2 p3 p6 [] ev (GLit.mk _ 0) (by decide)
    (.empty _ _ _ _ (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)))
    (.zero _) (GLit.mk _ 0) (by decide) value
lemma trace : TraceOf "?\n:*x :" ev :=
  ⟨5, .single p0 p0 p6 p6 ev [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.blockMap 0 .blockIn 0 p0 p0 p0 p6 [] ev (.none _) (.startOfLine _ _ (.nil _))
        (.single 0 p0 p0 p6 ev (.zero _) entry)) free))) (.nil _)⟩
lemma illFormed : ¬ SerializationWellFormed ev := fun h => by
  have := (checkFrom_correct _ _).2 h
  revert this; decide

/-- The scanner and the parser accept `?\n:*x :`, and the scanner's events pass the state check. -/
def accepted : Bool :=
  match scan "?\n:*x :", parseYaml "?\n:*x :" with
  | .ok ts, .ok _ => checkFrom {} (tokenEvents ts)
  | _, _ => false

/-- The biconditional of 7.7 is false at `?\n:*x :`: accepted, with an ill-formed trace. -/
lemma not_iff_of_accepted (ha : accepted = true) : ¬ ((∃ docs, parseYaml "?\n:*x :" = .ok docs) ↔
    ExactSurfaceLanguage "?\n:*x :" ∧ TraceWellFormed "?\n:*x :") := fun hi => by
  have h := ha
  unfold accepted at h
  split at h
  · rename_i ts docs hs hp
    exact illFormed ((hi.1 ⟨_, hp⟩).2 ev trace)
  · cases h


lemma not_iff : ¬ ((∃ docs, parseYaml "?\n:*x :" = .ok docs) ↔
    ExactSurfaceLanguage "?\n:*x :" ∧ TraceWellFormed "?\n:*x :") :=
  not_iff_of_accepted (by native_decide)
#eval accepted
#print axioms trace
#print axioms illFormed
#print axioms not_iff_of_accepted
#print axioms not_iff
end L4YAML.Tests.ColonAudit
