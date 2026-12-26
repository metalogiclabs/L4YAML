import GrammarBorrowedWhite
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarFlowSeparationNative (SourceIndicator)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarScopedPunctuation

/-- Source punctuation that cannot be a plain first character in any
lexical context. Glued JSON colons need the separate role-correlated tape. -/
def PunctuationHead (q : SurfPos) (c : Char) : Prop :=
  FlowChar c ∨ ((c = ':' ∨ c = '?') ∧ q.chars[1]?.all isBlankBool=true)

/-- A complete source scope selects its next punctuation from the original
lexical productions. The separator, literal and remaining source path
are all derived, rather than supplied as independent premises. -/
theorem path_punctuation {n : Nat} {s f : SurfPos} {c : Char}
    (h : Path n s f) (hc : PunctuationHead (skipSep s) c)
    (hhead : (skipSep s).chars.head? = some c) :
    skipSep s=skipSep f ∨
      ∃ r, SepPath n s (skipSep s) ∧ GLit c (skipSep s) r ∧ Path n r f := by
  induction h with
  | nil => exact .inl rfl
  | cons a b z he ht ih =>
    cases he with
    | sep h =>
      have hs := sep_skip h
      rcases ih (hs ▸ hc) (hs ▸ hhead) with he | ⟨r,hsep,hl,hr⟩
      · exact .inl (hs.trans he)
      · right
        rw [hs]
        exact ⟨r,.cons _ _ _ ⟨_,h⟩ hsep,hl,hr⟩
    | @lit d _ _ h hl =>
      have hs : skipSep a=a := by
        cases h
        rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
      rw [hs] at hhead ⊢
      have he : d = c := by cases h; simpa using hhead
      subst c
      exact .inr ⟨_,.nil _,h,ht⟩
    | plain h =>
      have hstop := skipSep_stop (contentHead_sepStop (plain_contentHead h))
      rw [hstop] at hhead hc
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hhead
        subst ch
        rcases hc with hc | ⟨hc,_⟩
        · rcases hc with rfl|rfl|rfl|rfl|rfl <;> exact (hi (by decide)).elim
        · rcases hc with rfl|rfl <;> exact (hi (by decide)).elim
      | dashSafe _ _ _ _ => simp at hhead; subst c; simp [PunctuationHead,FlowChar] at hc
      | colonSafe next rest col hs =>
        simp at hhead
        subst c
        simp [PunctuationHead,FlowChar] at hc
        exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hc (plainSafe_nsChar hs)).elim
      | questionSafe next rest col hs =>
        simp at hhead
        subst c
        simp [PunctuationHead,FlowChar] at hc
        exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hc (plainSafe_nsChar hs)).elim
    | dq h =>
      rw [skipSep_stop (contentHead_sepStop (dq_contentHead h))] at hhead hc
      cases h with
      | mk _ _ _ hl _ _ => cases hl; simp at hhead; subst c; simp [PunctuationHead,FlowChar] at hc
    | sq h =>
      rw [skipSep_stop (contentHead_sepStop (sq_contentHead h))] at hhead hc
      cases h with
      | mk _ _ _ hl _ _ => cases hl; simp at hhead; subst c; simp [PunctuationHead,FlowChar] at hc
    | tag h =>
      obtain ⟨_,_,rfl⟩ := tag_head h
      simp [skipSep,skip] at hhead; subst c; simp [PunctuationHead,FlowChar] at hc
    | anchor h =>
      obtain ⟨_,_,rfl⟩ := anchor_head h
      simp [skipSep,skip] at hhead; subst c; simp [PunctuationHead,FlowChar] at hc
    | alias h =>
      obtain ⟨_,_,rfl⟩ := alias_head h
      simp [skipSep,skip] at hhead; subst c; simp [PunctuationHead,FlowChar] at hc

/-- At any reached source-owned flow punctuation, the repaired native scanner
takes a successful step, carries both receipts, and either leaves the scope
or keeps its remaining layout. No preprocessor outcome is assumed. -/
theorem scoped_punctuation {i : String} {s : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hOwn : OwnedCut i s) (hLayout : BorrowedLayoutCut i s)
    (hf : s.inFlow=true) (hc : PunctuationHead (skipSep (surf i s)) c)
    (hhead : (skipSep (surf i s)).chars.head? = some c) :
    ∃ t r f, Recipe s (some t) ∧ OwnedCut i t ∧ ScannerSurfCorr t r ∧
      (skipSep r = skipSep f ∨ BorrowedLayoutCut i t) := by
  obtain ⟨n,q,f,hi,hq,hPath,hsuffix,hborrow,hne⟩ := hLayout
  have hhead' : (skipSep q).chars.head? = some c := by
    rw [gstar_sswhite_skip hborrow]; exact hhead
  have hc' : PunctuationHead (skipSep q) c := gstar_sswhite_skip hborrow ▸ hc
  rcases path_punctuation hPath hc' hhead' with h | ⟨r,hsep,hl,hrest⟩
  · exact (hne h).elim
  · have hclass : SourceIndicator s (skipSep q) c := by
      rcases hc' with hflow | ⟨hchar,hblank⟩
      · exact .inl hflow
      · rcases hchar with rfl | rfl
        · refine .inr (.inl ⟨rfl,.inl ?_⟩)
          unfold L4YAML.Tests.Guards.GrammarAlignedEntryPhase.SourceColonFollower
          cases hh : (skipSep q).chars[1]? <;> simp_all
        · exact .inr (.inr ⟨rfl,hblank⟩)
    obtain ⟨t,hr,ho,hct,hs⟩ := scoped_indicator_step path hOwn hf hi hq hsuffix
      hborrow hsep hl hrest hclass
    exact ⟨t,r,f,hr,ho,hct,hs⟩

#print axioms path_punctuation
#print axioms scoped_punctuation
end L4YAML.Tests.Guards.GrammarScopedPunctuation
