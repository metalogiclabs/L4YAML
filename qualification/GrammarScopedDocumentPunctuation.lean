import GrammarOwnedDispatchUntil
import GrammarBorrowedWhite
import GrammarScopedPunctuation
import GrammarFlowCommentNative
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarFlowCommentNative
open L4YAML.Tests.Guards.GrammarFlowSeparationNative
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarOwnedDispatchUntil
open L4YAML.Tests.Guards.GrammarScopedPunctuation
namespace L4YAML.Tests.Guards.GrammarScopedDocumentPunctuation
private theorem sep_path_ge {n : Nat} {q a : SurfPos} (h : SepPath n q a)
    (hq : n ≤ q.col) : n ≤ a.col := by
  induction h with
  | nil => exact hq
  | cons _ _ _ h _ ih =>
    obtain ⟨_,h⟩ := h
    exact ih (sep_ge h hq)

/-- The source scope yields the next preprocessing and consumes the same
literal as the native ownership receipt. Both proof views advance to the
identical physical cursor; no layout hypothesis is needed at the successor. -/
theorem scoped_indicator_until {i : String} {s : ScannerState} {n : Nat}
    {q a r f e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hOwn : OwnedUntil i s e) (hf : s.inFlow=true)
    (hi : s.currentIndent < (n : Int)) (hq : n≤q.col)
    (hsuffix : q.chars <:+ i.toList) (hborrow : GStar SSWhite q (surf i s))
    (hsep : SepPath n q a) (hl : GLit c a r) (hrest : Path n r f)
    (hclass : SourceIndicator s a c) :
    ∃ t, Recipe s (some t) ∧ OwnedUntil i t e ∧ ScannerSurfCorr t r ∧
      (skipSep r = skipSep f ∨ BorrowedLayoutCut i t) := by
  have hchar : c='[' ∨ c=']' ∨ c='{' ∨ c='}' ∨ c=',' ∨ c='?' ∨ c=':' := by
    rcases hclass with hc | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp
    · simp
    · simp
  have hstop : SepStop a := by
    cases hl
    rcases hchar with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [SepStop]
  have hhead : a.chars.head?=some c := by cases hl; rfl
  have hge := sep_path_ge hsep hq
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hc : ScannerSurfCorr s (surf i s) := by rw [surf_of_corr (prefix_input path) hsp]; exact hsp
  have hs : q.chars <:+ s.input.toList := by rw [prefix_input path]; exact hsuffix
  obtain ⟨p,hp,hcorr⟩ := flow_preprocess_borrowed hc hborrow hs (sep_path_opt hsep) hq hf hi hstop hhead
  have hkind : Indicator s p c := by
    rcases hclass with hc | ⟨rfl,hcol⟩ | ⟨rfl,hquestion⟩
    · exact .inl hc
    · refine .inr (.inl ⟨rfl,?_⟩)
      rcases hcol with h | h
      · exact .inl (by unfold L4YAML.Tests.Guards.GrammarAlignedEntryPhase.SourceColonFollower at h; rwa [peekAt_of_corr hcorr])
      · exact .inr h
    · exact .inr (.inr ⟨rfl,by rwa [peekAt_of_corr hcorr]⟩)
  have hpi := L4YAML.Tests.Guards.GrammarRootFlow.prep_flow_indent hf hp
  have hpc := hcorr.col_eq
  have hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by omega
  obtain ⟨t,hr,hreceipt,ho⟩ := accept_indicator_until path hOwn hf hp hkind hfloor
  obtain ⟨a',r',hca,hl',hct,hit⟩ := hreceipt
  have hea := ScannerSurfCorr_unique hca hcorr
  subst a'
  have her := glit_det hl' hl
  subst r'
  refine ⟨t,hr,ho,hct,?_⟩
  by_cases he : skipSep r = skipSep f
  · exact .inl he
  · apply Or.inr
    have hti : t.currentIndent = s.currentIndent := by
      unfold ScannerState.currentIndent
      rw [hit]
      exact hpi
    have hinput := prefix_input (.step path hr.run)
    have hrs : r.chars <:+ i.toList := by
      obtain ⟨pre,hsplit,_⟩ := hct.input_prefix
      exact ⟨pre,by rw [←hinput,hsplit]⟩
    have htSurf := surf_of_corr hinput hct
    exact ⟨n,r,f,hti ▸ hi,lit_ge hl hge,hrest,hrs,by rw [htSurf]; exact .nil _,he⟩

theorem scoped_punctuation_until {i : String} {s : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hOwn : OwnedUntil i s e) (hLayout : BorrowedLayoutCut i s)
    (hf : s.inFlow=true) (hc : PunctuationHead (skipSep (surf i s)) c)
    (hhead : (skipSep (surf i s)).chars.head? = some c) :
    ∃ t r f, Recipe s (some t) ∧ OwnedUntil i t e ∧ ScannerSurfCorr t r ∧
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
    obtain ⟨t,hr,ho,hct,hs⟩ := scoped_indicator_until path hOwn hf hi hq hsuffix
      hborrow hsep hl hrest hclass
    exact ⟨t,r,f,hr,ho,hct,hs⟩

#print axioms scoped_indicator_until
#print axioms scoped_punctuation_until
end L4YAML.Tests.Guards.GrammarScopedDocumentPunctuation
