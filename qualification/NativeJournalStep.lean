import L4YAML.Proofs.Serialization.SerializationWellFormed
import GrammarTapeAnchor

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace L4YAML.Tests.Guards.NativeJournalStep

/-- The anchor set is unaffected by cursor motion and lexical name collection. -/
lemma advance_anchors (s : ScannerState) : s.advance.definedAnchors=s.definedAnchors := by
  unfold ScannerState.advance
  repeat' split
  all_goals rfl

lemma collect_anchors (s : ScannerState) (name : String) (fuel : Nat) :
    (collectAnchorNameLoop s name fuel).snd.definedAnchors=s.definedAnchors := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectAnchorNameLoop
    split
    · split
      · rw [ih,advance_anchors]
      · rfl
    · rfl

lemma lex_anchors {s t : ScannerState} {b : Bool}
    (h : scanAnchorOrAlias s b=.ok t) : t.definedAnchors=s.definedAnchors := by
  unfold scanAnchorOrAlias at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact (collect_anchors s.advance "" (s.inputEnd-s.advance.offset)).trans (advance_anchors s)

/-- The only additional state written by successful anchor dispatch is the
exact collected name in the native anchor journal (as a membership set
this does not depend on its list order or multiplicity). -/
def collectedName (s : ScannerState) : String :=
  (collectAnchorNameLoop s.advance "" (s.inputEnd-s.advance.offset)).fst

theorem anchor_journal {s t : ScannerState}
    (h : scanNextToken_dispatchContent s '&'=.ok t) :
    t.definedAnchors=s.definedAnchors.push (collectedName s) := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  simp at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i u hu
      simp at h
      subst t
      change u.definedAnchors.push (collectedName s)=s.definedAnchors.push (collectedName s)
      rw [lex_anchors hu]

/-- The trace environment and the runtime journal need agree extensionally,
not by order or by multiplicity. This is a local bridge, not a claim of a
global grammar/scanner alignment. -/
def Agrees (env : Env) (s : ScannerState) : Prop :=
  ∀ name : String, name ∈ env.anchors ↔ name ∈ s.definedAnchors.toList

theorem anchor_extends {env : Env} {s t : ScannerState}
    (ha : Agrees env s) (hd : scanNextToken_dispatchContent s '&'=.ok t) :
    Agrees {env with anchors := collectedName s :: env.anchors} t := by
  intro name
  rw [anchor_journal hd]
  simp only [List.mem_cons,Array.toList_push,List.mem_append,List.mem_singleton]
  rw [ha name]
  exact or_comm

theorem alias_read {env : Env} {s : ScannerState} {name : String} {tail : List Event}
    (ha : Agrees env s) (hw : WellFormedFrom env (.useAlias name :: tail)) :
    s.definedAnchors.any (fun x => x == name)=true := by
  apply (scanner_alias_guard_exact s name).mpr
  exact (ha name).mp hw.1

#print axioms anchor_journal
#print axioms anchor_extends
#print axioms alias_read
end L4YAML.Tests.Guards.NativeJournalStep
