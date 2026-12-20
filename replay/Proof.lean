import Inv
import Positive
import L4YAML.Proofs.Foundation.SurfaceSpan
namespace L4YAML.FlowValueReplay
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
macro "white" : tactic => `(tactic| repeat' first | rfl | invOnly SSWhite GPlus SSeparateInLine SCNbCommentText GOpt SBBreak SBComment SLComment SSBComment SSLComments SIndent SFlowLinePrefix SSeparateLines GStar)
lemma sep0 {s} (h : SSeparateLines 0 p0 s) : s = p0 := by invOnly SSeparateLines <;> white
lemma c0 {s} (h : SSLComments p0 s) : s = p0 := by white
lemma c1 {s} (h : SSLComments p1 s) : s = p2 := by white
lemma sep3 {s} (h : SSeparateLines 1 p3 s) : False := by white
macro "leaf" : tactic => `(tactic| repeat' first
  | rfl
  | invOnly SCNsAliasNode SCNsAnchorProperty SCNsTagProperty SCTagHandle GLit
  | invOnly TCNsAliasNode TCNsTagProperty TCNsAnchorProperty TCNsProperties
  | invOnly TFlowSequence TFlowMapping SCSingleQuoted SCDoubleQuoted TFlowContent TFlowNode)
lemma f0 {s e} (h : TFlowNode 0 .flowOut p0 s e) : False := by
  leaf
  invOnly SNsPlain; invOnly SNsPlainOneLine; invOnly SNsPlainFirst <;> first | exact absurd (‹isNsPlainSafe .flowOut _›) (by unfold isNsPlainSafe isNsChar; decide) | exact (‹¬isIndicatorProp _›) (by unfold isIndicatorProp; decide)
lemma f2 {s e} (h : TFlowNode 0 .blockKey p2 s e) : e = [] ∧ SNsPlainOneLine .blockKey p2 s := by
  leaf
  all_goals exact ⟨rfl, by assumption⟩
lemma sep1 {s} (h : SSeparateLines 1 p1 s) : False := by white
-- After the question mark the only possible key is empty, ending after LF.
lemma map1 {s e} (h : TBlockNode 1 .blockOut p1 s e) : s = p2 ∧ e = [] := by
  cases h <;> first
    | exact (sep1 (by assumption)).elim
    | exact ⟨c1 (by assumption), rfl⟩
    | (invOnly TOpt)
  all_goals try (invOnly TSeq); (invOnly Lift); exact (sep1 (by assumption)).elim
  all_goals
    rename_i hc
    have he := c1 hc
    subst_vars
    try simp only [seqSpaces,Nat.reduceSub,Nat.zero_add,Nat.add_comm 1] at *
    (invOnly TBlockSeqEntries TBlockMapEntries) <;> (invOnly SIndent)
    all_goals (invOnly GLit)
lemma node3 {s e} (h : TBlockNode 1 .blockOut p3 s e) : False := by
  cases h <;> first
    | exact sep3 (by assumption)
    | (invOnly TOpt) <;> first | (invOnly TSeq); (invOnly Lift); exact sep3 (by assumption) | white
    | white
lemma badKey {s e} (h : TImplicitKey p1 s e) : False := by
  (invOnly TImplicitKey) <;> leaf
  all_goals (invOnly SNsPlain); (invOnly SNsPlainFirst)
  all_goals exact absurd (‹isNsPlainSafe .blockKey _›) (by unfold isNsPlainSafe isNsChar; decide)
lemma ind1 {s e} (h : TBlockIndented 0 .blockOut p1 s e) : s = p2 ∧ e = [] := by
  cases h
  · (invOnly SIndent); (invOnly TCompactSeq); (invOnly GLit)
  · (invOnly SIndent); (invOnly TCompactMap); (invOnly TBlockMapEntry) <;> first
      | exact (badKey (by assumption)).elim
      | repeat (invOnly GLit)
  · exact map1 (by assumption)
  · exact ⟨c1 (by assumption), rfl⟩
lemma key0 {s e} (h : TImplicitKey p0 s e) : False := by
  (invOnly TImplicitKey) <;> leaf
  all_goals (invOnly SNsPlain); (invOnly SNsPlainFirst)
  all_goals first
    | exact absurd (‹isNsPlainSafe .blockKey _›) (by unfold isNsPlainSafe isNsChar; decide)
    | exact (‹¬isIndicatorProp _›) (by unfold isIndicatorProp; decide)
lemma ent0 {s e} (h : TBlockMapEntry 0 p0 s e) : s = p2 ∧ e = [] := by
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hq _ hi hn hc hb _ =>
    cases hq
    obtain ⟨rfl,rfl⟩ := ind1 hi
    cases hn; cases hc
    exact absurd hb (by decide)
  | explicitEmpty _ _ _ _ _ hq _ hi => cases hq; exact ind1 hi
  | _ => first | exact (key0 (by assumption)).elim | (invOnly GLit)
