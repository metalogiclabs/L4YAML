import Accept
import L4YAML.Proofs.Serialization.TraceOf.Document
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
namespace L4YAML.FlowValueReplay
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
abbrev p0 : SurfPos := ⟨"?\n:[*x]:".toList, 0⟩
abbrev p1 : SurfPos := ⟨"\n:[*x]:".toList, 1⟩
abbrev p2 : SurfPos := ⟨":[*x]:".toList, 0⟩
abbrev p3 : SurfPos := ⟨"[*x]:".toList, 1⟩
abbrev p4 : SurfPos := ⟨['*','x',']',':'], 2⟩
abbrev p5 : SurfPos := ⟨[']',':'], 4⟩
abbrev p6 : SurfPos := ⟨[':'], 5⟩
abbrev p7 : SurfPos := ⟨[], 6⟩
abbrev ev : List Event := [Event.useAlias "x"]
lemma free : SForbiddenFree p0 p7 := by
  intro pre post h _ _ hf
  have h1 : p0.chars.count '-' = 0 := by decide
  have h2 : p0.chars.count '.' = 0 := by decide
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append] at h1 h2
lemma aliasKey : TFlowNode 0 .blockKey p3 p6 ev :=
  .content 0 .blockKey p3 p6 ev (.flowSeq _ _ _ _ _
    (.nonempty 0 .blockKey p3 p4 p4 p5 p6 ev (.mk _ 1) (.none _)
      (.single 0 .flowKey p4 p5 p5 ev (.node _ _ _ _ _
        (.alias 0 .flowKey p4 p5 _ ⟨SCNsAliasNode.mk _ 2 p5
    (GPlus.mk _ _ _ (GChar.mk 'x' _ 3 (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
    (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsAnchorChar isNsChar; decide)), by decide⟩)) (.none _)) (.mk _ 4)))
lemma compact : TBlockIndented 0 .blockOut p3 p7 ev :=
  .compactMap 0 .blockOut 0 p3 p3 p7 ev (.zero _)
    (.mk 1 p3 p7 p7 ev []
      (.implicitKeyEmpty 1 p3 p6 p7 p7 ev
        (.jsonKey p3 p6 p6 ev aliasKey (.none _))
        (.mk _ 5) (.withComment _ _ _ (.noSep _ _ (.eof 6)) (.nil _)))
      (.nil _ _))
lemma trace : TraceOf "?\n:[*x]:" ev :=
  ⟨6, .single p0 p0 p7 p7 ev [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.blockMap 0 .blockIn 0 p0 p0 p0 p7 [] ev (.none _) (.startOfLine _ _ (.nil _))
        (.single 0 p0 p0 p7 ev (.zero _)
          (.explicit 0 p0 p1 p2 p2 p3 p7 [] ev (.mk _ 0) (by decide)
            (.empty _ _ _ _ (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 1))) (.nil _)))
            (.zero _) (.mk _ 0) (by decide) compact)))
      free))) (.nil _)⟩
lemma illFormed : ¬ SerializationWellFormed ev := fun h => by
  have := (checkFrom_correct _ _).2 h
  revert this; decide
#print axioms trace
#print axioms illFormed
def accepted : Bool :=
  match scan "?\n:[*x]:", parseYaml "?\n:[*x]:" with
  | .ok ts, .ok _ => checkFrom {} (tokenEvents ts)
  | _, _ => false
set_option maxHeartbeats 4000000 in
lemma accepts : accepted = true := by
  have events : (match scan streamInput with
    | .ok ts => checkFrom {} (tokenEvents ts)
    | _ => false) = true := by decide +kernel
  obtain ⟨docs, hd⟩ := parser_accepts
  unfold streamInput at hd events
  unfold accepted
  rw [hd]
  cases hs : scan "?\n:[*x]:" <;> rw [hs] at events <;> exact events
lemma not_iff : ¬ ((∃ docs, parseYaml "?\n:[*x]:" = .ok docs) ↔
    (∃ e, TraceOf "?\n:[*x]:" e) ∧ TraceWellFormed "?\n:[*x]:") := fun hi => by
  have h := accepts
  unfold accepted at h
  split at h
  · rename_i ts docs hs hp
    exact illFormed ((hi.1 ⟨_, hp⟩).2 ev trace)
  · cases h
#print axioms not_iff
end L4YAML.FlowValueReplay
