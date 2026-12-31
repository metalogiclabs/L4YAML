import GrammarZeroBody
import GrammarAtomicBoundary
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarAtomicCut
open L4YAML.Tests.Guards.GrammarZeroBody
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedQuoteUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Need)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarZeroStructural

/-- The source byte is selected at the real native prepared cursor. -/
lemma landing_eq {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (src : UntilSourceStep i s p c e) :
    skipSep (surf i s)=src.landing := by
  have hhash : c≠'#' := by intro h; subst c; exact no_success_hash hp hs
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,hca,hskip⟩ := land_skip hsp hp
  have he := ScannerSurfCorr_unique hca src.corr
  rw [surf_of_corr (prefix_input path) hsp,hskip,he,prep_noncomment_stop hp src.corr hhash]

/-- A marker-like byte sequence in a true document body cannot be a native
document marker. This includes the body's first significant byte, not just
strict interior cursors. -/
lemma selected_marker_free {i : String} {s p t : ScannerState} {c : Char} {b e z : SurfPos}
    (path : ScanPrefix i s) (ha : BodyActive i s b e z)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (src : UntilSourceStep i s p c e)
    (hstrict : SelectedProgress src.landing src.finish) :
    ExactMarkerFree src.landing := by
  have hland := landing_eq path hp hs src
  have hle := (tape_suffix src.rest).length_le
  have hpositive : e.chars.length < src.landing.chars.length := Nat.lt_of_le_of_lt hle hstrict
  rcases ha.first_or_inside with hstart | hinside
  · rw [hland] at hstart
    have hfree : SForbiddenFree b e := by
      obtain ⟨ev,hb⟩ := ha.doc.body
      cases hb
      assumption
    rw [hstart]
    intro hc hmark
    have hlt : ([] : List Char).length < b.chars.length-e.chars.length := by rw [hstart] at hpositive; simp; omega
    have hline : SLineStart b [] := .inl ⟨rfl,hc⟩
    exact hfree [] b.chars (by simp) hlt hline hmark
  · rw [hland] at hinside
    have hin := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    have hfree := native_inside_free ha.doc hin src.corr hinside hstrict hle
    intro hc hmark
    have hlt : ([] : List Char).length < src.landing.chars.length-src.finish.chars.length := by unfold SelectedProgress at hstrict; simp; omega
    exact hfree [] src.landing.chars (by simp) hlt (.inl ⟨rfl,hc⟩) hmark

/-- '%' is a reserved plain-scalar start, and an actual selected source
fragment cannot be a virtual document-prefix comment. The only remaining
source read is its real complete directive. -/
lemma directive_shape {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (hz : a=[])
    (hbyte : q.chars.head?=some '%') (hstrict : SelectedProgress q r) :
    a=b ∧ ps=rs ∧ v=.mid ∧ SLDirective q r := by
  cases h with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp at hbyte
  | neutral h hn hp hsig hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact (hsig rfl).elim
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hq : skipSep q=q := by
          obtain ⟨cs,col⟩ := q
          cases cs with
          | nil => simp at hbyte
          | cons x xs => simp at hbyte; subst x; rfl
        have hs := gstar_slComment_skip hg
        rw [hq] at hs
        have hh := (skip_suffix false r.chars r.col).length_le
        change (skipSep r).chars.length ≤ r.chars.length at hh
        rw [←hs] at hh
        unfold SelectedProgress at hstrict
        omega
      | bom _ _ _ hg => simp at hbyte
    | directive h =>
      cases hp; exact ⟨rfl,rfl,rfl,h⟩
    | docStart h | docEnd h | literal h _ | folded h _ => cases h <;> simp at hbyte
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi => simp at hbyte; subst ch; exact (hi (by decide)).elim
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hbyte
    | quotedSingle h _ _ | quotedDouble h _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h; simp at hbyte

theorem structural_body_preservation : StructuralResidual := by
  intro i s p t c b e z hm path ha hz hp hd hs
  have hhash : c≠'#' := by intro h; subst c; exact no_success_hash hp hs
  obtain ⟨src,hstrict⟩ := owned_source_step_before_end_block path ha.cut ha.before hp hhash
  have hfree := selected_marker_free path ha hp hs src hstrict
  have hboundary := boundary_false src.corr hfree
  have hmarkers : atDocumentStart p=false ∧ atDocumentEnd p=false := by
    simpa [atDocumentBoundary] using hboundary
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hpf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
  have hc : c='%' := by
    by_cases h : c='%'
    · exact h
    · simp [scanNextToken_dispatchStructural,hmarkers.1,hmarkers.2,hpf,h,pure,Except.pure] at hd
  subst c
  have hstack := L4YAML.Tests.Guards.GrammarTapeMarker.zero_stack path hz
  obtain ⟨hstk,hphase,hrole,hsource⟩ := directive_shape src.fragment hstack src.byte hstrict
  have hdir := L4YAML.Tests.Guards.GrammarAtomicBoundary.directive_step hp hs hpz
  obtain ⟨m,hcm,hend⟩ := L4YAML.Tests.Guards.GrammarTapeDirective.directive_receipt hsource src.corr
    (preprocess_peek_eq s p '%' hp) hdir
  have hzt := (scanDirective_preserves_flowLevel _ _ hdir).trans hpz
  have hskip : skipSep src.finish=skipSep (surf i t) := by
    rw [surf_of_corr (prefix_input (.step path hs)) hcm]; exact hend.symm
  exact preserve_block_neutral path hz hp src hs hstk hphase hrole hzt hskip

theorem leaf33_from_block_scalars (Hscalar : ScalarResidual) : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_structural_and_scalar structural_body_preservation Hscalar

#print axioms selected_marker_free
#print axioms structural_body_preservation
#print axioms leaf33_from_block_scalars
end L4YAML.Tests.Guards.GrammarZeroStructural
