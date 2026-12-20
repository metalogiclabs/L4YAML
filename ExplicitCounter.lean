import L4YAML.Proofs.Serialization.TraceOf.Document
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
namespace ExplicitCounter
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
abbrev p0 : SurfPos := ⟨['?', '\n', ':', '-', ' ', '*', ':'], 0⟩
abbrev k : SurfPos := ⟨['\n', ':', '-', ' ', '*', ':'], 1⟩
abbrev v : SurfPos := ⟨[':', '-', ' ', '*', ':'], 0⟩
abbrev p1 : SurfPos := ⟨['-', ' ', '*', ':'], 1⟩
abbrev p2 : SurfPos := ⟨[' ', '*', ':'], 2⟩
abbrev p3 : SurfPos := ⟨['*', ':'], 3⟩
abbrev p5 : SurfPos := ⟨[], 5⟩
abbrev ev : List Event := [Event.useAlias ":"]

lemma free : SForbiddenFree p0 p5 := by
  intro pre post hs _ _ hf
  have hc : post.count '-' ≤ 1 ∧ post.count '.' = 0 := by
    have h1 := congrArg (List.count '-') hs
    have h2 := congrArg (List.count '.') hs
    simp [List.count_append] at h1 h2
    omega
  cases hf <;> simp at hc

lemma alias : TFlowNode 2 .flowOut p3 p5 ev :=
  .alias 2 .flowOut p3 p5 _ ⟨SCNsAliasNode.mk _ 3 p5
    (GPlus.mk _ _ _ (GChar.mk ':' _ 4 (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
    (fun _ hg => by cases hg), by decide⟩

lemma trace : TraceOf "?\n:- *:" ev :=
  ⟨5, .single p0 p0 p5 p5 ev [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.blockMap 0 .blockIn 0 p0 p0 p0 p5 [] ev (.none _) (.startOfLine _ _ (.nil _))
        (.single 0 p0 p0 p5 ev (.zero _)
          (.explicit 0 p0 k v v p1 p5 [] ev (GLit.mk _ 0) (by decide)
            (.node _ _ _ _ _ (.emptyNode _ _ _ _ (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 1))) (.nil _))))
            (.zero _) (GLit.mk _ 0) (by decide)
            (.compactSeq 0 .blockOut 0 p1 p1 p5 ev (.zero _)
              (.mk 1 p1 p2 p5 p5 ev [] (GLit.mk _ 1)
                (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsChar; decide))
                (.node 1 .blockIn p2 p5 ev
                  (.flowInBlock 2 .blockIn p2 p3 p5 p5 ev
                    (.inline 2 _ _ (.whites _ _ (GPlus.mk _ _ _ (SSWhite.space _ 2) (.nil _))))
                    (by decide) alias
                    (.withComment _ _ _ (.noSep _ _ (.eof 5)) (.nil _))))
                (.nil _ _))))))
      free)))
    (.nil _)⟩

lemma illFormed : ¬ SerializationWellFormed ev := fun h => by
  have := (checkFrom_correct _ _).2 h
  revert this; decide

def accepted : Bool :=
  match scan "?\n:- *:", parseYaml "?\n:- *:" with
  | .ok ts, .ok _ => checkFrom {} (tokenEvents ts)
  | _, _ => false

lemma bad : ¬
    TraceWellFormed "?\n:- *:" := fun hi => illFormed (hi ev trace)

lemma accepts : accepted = true := by native_decide
lemma refutes (hv : ∀ input tokens ev, scan input = .ok tokens → (∃ docs, parseYaml input = .ok docs) → SerializationWellFormed (tokenEvents tokens) → TraceOf input ev → SerializationWellFormed ev) : False := by
  have h := accepts
  unfold accepted at h
  split at h
  · rename_i ts docs hs hp
    exact illFormed (hv _ ts _ hs ⟨_, hp⟩ ((checkFrom_correct _ _).1 h) trace)
  · cases h

#print axioms bad
#print axioms refutes
end ExplicitCounter
