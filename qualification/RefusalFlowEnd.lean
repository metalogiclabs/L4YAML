import OwedSeedClosure
import Tests.Guards.Proofs.OwedStepSplit
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.RefusalFlowEnd

def Exhausted (q : SurfPos) : Prop := (skipSep q).chars = []
def Idle (P : TRel) : Prop := ∀ a b ev, Exhausted a → P a b ev → Exhausted b
def NeedsByte (P : TRel) : Prop := ∀ a b ev, Exhausted a → ¬ P a b ev

lemma needs_idle {P : TRel} (h : NeedsByte P) : Idle P :=
  fun a b ev ha hp => (h a b ev ha hp).elim
lemma seq_idle {P Q : TRel} (hp : Idle P) (hq : Idle Q) : Idle (TSeq P Q) := by
  intro a b ev ha h
  cases h with
  | mk _ m _ _ _ h1 h2 => exact hq m b _ (hp a m _ ha h1) h2
lemma alt_idle {P Q : TRel} (hp : Idle P) (hq : Idle Q) : Idle (TAlt P Q) := by
  intro a b ev ha h
  cases h with
  | left _ _ _ h => exact hp a b _ ha h
  | right _ _ _ h => exact hq a b _ ha h
lemma seq_needs {P Q : TRel} (hp : Idle P) (hq : NeedsByte Q) : NeedsByte (TSeq P Q) := by
  intro a b ev ha h
  cases h with
  | mk _ m _ _ _ h1 h2 => exact hq m b _ (hp a m _ ha h1) h2
lemma needs_first {P Q : TRel} (hp : NeedsByte P) : NeedsByte (TSeq P Q) := by
  intro a b ev ha h
  cases h with
  | mk _ m _ _ _ h1 _ => exact hp a m _ ha h1
lemma alt_needs {P Q : TRel} (hp : NeedsByte P) (hq : NeedsByte Q) : NeedsByte (TAlt P Q) := by
  intro a b ev ha h
  cases h with
  | left _ _ _ h => exact hp a b _ ha h
  | right _ _ _ h => exact hq a b _ ha h
lemma here_idle : Idle Here := fun _ _ _ ha h => h.1.symm ▸ ha
lemma nope_needs : NeedsByte Nope := fun _ _ _ _ h => h
lemma opt_idle {P : TRel} (h : Idle P) : Idle (OptT P) := alt_idle here_idle h
lemma guard_idle {p : Prop} {P : TRel} (h : Idle P) : Idle (Guard p P) :=
  fun a b ev ha hp => h a b ev ha hp.2

lemma sep_idle {n : Nat} {c : YamlContext} : Idle (Lift (SSeparate n c)) := by
  intro a b ev ha h
  unfold Exhausted at *
  rw [← sep_skip h.1]
  exact ha
lemma osep_idle {n : Nat} {c : YamlContext} : Idle (OSep n c) := by
  intro a b ev ha h
  obtain ⟨h,rfl⟩ := h
  cases h with
  | none => exact ha
  | some _ h => exact sep_idle _ _ [] ha ⟨h,rfl⟩
lemma literal_need {ch : Char} (hc : ch ∈ [':',',',']','}','?']) : NeedsByte (Lift (GLit ch)) := by
  intro a b ev ha h
  cases h.1 with
  | mk r k =>
    unfold Exhausted at ha
    simp [skipSep,skip] at ha
    simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [skipSep,skip] at ha
lemma node_need {n : Nat} {c : YamlContext} : NeedsByte (TFlowNode n c) := by
  intro a b ev ha h
  rcases node_head h with ⟨r,k,rfl⟩ | ⟨r,k,rfl⟩ | ⟨r,k,rfl⟩ | hh
  · simp [Exhausted,skipSep,skip] at ha
  · simp [Exhausted,skipSep,skip] at ha
  · simp [Exhausted,skipSep,skip] at ha
  · unfold Exhausted at ha
    rw [skipSep_stop (contentHead_sepStop hh)] at ha
    obtain ⟨ch,r,k,rfl,_⟩ := contentHead_facts hh
    simp at ha
lemma json_need {n : Nat} {c : YamlContext} : NeedsByte (TCFlowJsonNode n c) := by
  intro a b ev ha h
  rcases jsonNode_head h with ⟨r,k,rfl⟩ | ⟨r,k,rfl⟩ | hh
  · simp [Exhausted,skipSep,skip] at ha
  · simp [Exhausted,skipSep,skip] at ha
  · unfold Exhausted at ha
    rw [skipSep_stop (contentHead_sepStop hh)] at ha
    obtain ⟨ch,r,k,rfl,_⟩ := contentHead_facts hh
    simp at ha
lemma seq_entry_need {n : Nat} {c : YamlContext} : NeedsByte (TFlowSeqEntry n c) := by
  intro a b ev ha h
  cases h <;> first
    | exact node_need _ _ _ ha ‹TFlowNode n c a _ _›
    | exact json_need _ _ _ ha ‹TCFlowJsonNode n c a _ _›
    | exact literal_need (ch := '?') (by simp) _ _ [] ha ⟨‹GLit '?' a _›,rfl⟩
    | exact literal_need (ch := ':') (by simp) _ _ [] ha ⟨‹GLit ':' a _›,rfl⟩
lemma map_entry_need {n : Nat} {c : YamlContext} : NeedsByte (TFlowMapEntry n c) := by
  intro a b ev ha h
  cases h <;> first
    | exact node_need _ _ _ ha ‹TFlowNode n c a _ _›
    | exact json_need _ _ _ ha ‹TCFlowJsonNode n c a _ _›
    | exact literal_need (ch := '?') (by simp) _ _ [] ha ⟨‹GLit '?' a _›,rfl⟩
    | exact literal_need (ch := ':') (by simp) _ _ [] ha ⟨‹GLit ':' a _›,rfl⟩
lemma colon_need {n : Nat} {c : YamlContext} : NeedsByte (FlowColonVal n c) :=
  seq_needs osep_idle (needs_first (literal_need (by simp)))
lemma close_need {b : Bool} : NeedsByte (Close b) := by
  cases b <;> exact literal_need (by simp)
lemma tail_need {n : Nat} {c : YamlContext} {b : Bool} : NeedsByte (FlowTail n c b) :=
  seq_needs osep_idle (alt_needs close_need (needs_first (literal_need (by simp))))

lemma inline_colon_need : NeedsByte (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) := by
  intro a b ev ha h
  obtain ⟨m,hs,hc⟩ := h.1
  have hm : Exhausted m := osep_idle (n := 0) (c := .flowKey) a m [] ha ⟨hs,rfl⟩
  exact literal_need (by simp) m b [] hm ⟨hc,rfl⟩

end L4YAML.Tests.Guards.RefusalFlowEnd
