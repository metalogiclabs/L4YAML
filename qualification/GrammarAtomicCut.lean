import GrammarAtomicBoundary
import GrammarFlowSuccessfulPart
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarAtomicPlan L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEntry
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarAtomicCut

lemma atom_suffix {q r : SurfPos} (h : Atom q r) : r.chars <:+ q.chars := by
  cases h with
  | trivia h _ => exact h
  | start h _ => exact L4YAML.Proofs.SurfaceSpan.scDirectivesEnd_suffix h
  | finish h _ => exact L4YAML.Proofs.SurfaceSpan.scDocumentEnd_suffix h
  | directive h => exact L4YAML.Proofs.SurfaceSpan.slDirective_suffix h
  | body h => exact part_suffix (.body h)

inductive Boundary : SurfPos → SurfPos → Prop where
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → Boundary q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → Boundary q r
  | directive {q r} : SLDirective q r → Boundary q r

lemma boundary_atom {q r : SurfPos} (h : Boundary q r) : Atom q r := by
  cases h with
  | start h hb => exact .start h hb
  | finish h hb => exact .finish h hb
  | directive h => exact .directive h

/-- A positive flow depth has genuine bare-document provenance by construction;
the disjoint boundary state always sits at a zero-depth atom's exact start. -/
structure BodyActive (i : String) (s : ScannerState) (b e z : SurfPos) : Prop where
  doc : DocumentWindow i b e
  tail : AtomicPlan e z
  final : z.chars=[]
  cut : OwnedUntil i s e
  before : skipSep (surf i s)≠skipSep e
  within : (skipSep (surf i s)).chars <:+ b.chars
  inside : s.inFlow=true → (skipSep (surf i s)).chars.length < b.chars.length
  first_or_inside : skipSep (surf i s)=b ∨ (skipSep (surf i s)).chars.length < b.chars.length

inductive Cut (i : String) (s : ScannerState) : Prop where
  | done : s.flowLevel=0 → (skipSep (surf i s)).chars=[] → Cut i s
  | boundary {q r z : SurfPos} : s.flowLevel=0 → Boundary q r →
      q.chars <:+ (behindMark i.toList).chars → AtomicPlan r z → z.chars=[] →
      skipSep q=skipSep (surf i s) → Cut i s
  | body {b e z : SurfPos} : BodyActive i s b e z → Cut i s

lemma skip_self_or_strict (q : SurfPos) :
    skipSep q=q ∨ (skipSep q).chars.length<q.chars.length := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => exact .inl rfl
  | cons c cs =>
    unfold skipSep
    simp only [skip]
    split
    · right; exact Nat.lt_succ_of_le (skip_suffix false cs (col+1)).length_le
    · split
      · right; exact Nat.lt_succ_of_le (skip_suffix false cs 0).length_le
      · split
        · right; exact Nat.lt_succ_of_le (skip_suffix true cs (col+1)).length_le
        · exact .inl rfl

theorem find_atomic {i : String} {s : ScannerState} {q z : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (ht : AtomicPlan q z)
    (hs : skipSep q=skipSep (surf i s)) (hp : q.chars <:+ (behindMark i.toList).chars)
    (he : z.chars=[]) : Cut i s := by
  induction ht with
  | nil =>
    apply Cut.done hz
    rw [←hs]
    simp [skipSep,skip,he]
  | cons q r z ha ht ih =>
    by_cases hsame : skipSep q=skipSep r
    · exact ih (hsame.symm.trans hs) ((atom_suffix ha).trans hp) he
    · cases ha with
      | trivia _ hh => exact (hsame hh).elim
      | start hm hb => exact .boundary hz (.start hm hb) hp ht he hs
      | finish hm hb => exact .boundary hz (.finish hm hb) hp ht he hs
      | directive hm => exact .boundary hz (.directive hm) hp ht he hs
      | body h =>
        have hd : DocumentWindow i q r := ⟨hp,_,h⟩
        exact .body ⟨hd,ht,he,enter_body path hd hz hs,
          fun hh => hsame (hs.trans hh),by rw [←hs]; exact skip_suffix false q.chars q.col,
          by simp [ScannerState.inFlow,hz],by rw [←hs]; exact skip_self_or_strict q⟩

theorem atomic_seed {i : String} (hm : Member i) : Cut i (scanSeed i) := by
  obtain ⟨ev,h⟩ := hm.1
  obtain ⟨col,hplan⟩ := atomic_source_plan h
  exact find_atomic ScanPrefix.seed (scanSeed_depth0 i).1 hplan
    (by rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]) (List.suffix_refl _) rfl

lemma actual_boundary {i : String} {s t : ScannerState} {q r z : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hz : s.flowLevel=0) (hb : Boundary q r) (hp : q.chars <:+ (behindMark i.toList).chars)
    (ht : AtomicPlan r z) (he : z.chars=[]) (hstart : skipSep q=skipSep (surf i s)) : Cut i t := by
  have hr : t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
    cases hb with
    | start h hblank => exact start_receipt path hz hs hstart h hblank
    | finish h hblank => exact finish_receipt path hz hs hstart h hblank
    | directive h => exact directive_receipt path hz hs hstart h
  exact find_atomic (.step path hs) hr.1 ht hr.2.symm ((atom_suffix (boundary_atom hb)).trans hp) he

theorem recenter_body {i : String} {s t : ScannerState} {b e z : SurfPos}
    (path : ScanPrefix i t) (h : BodyActive i s b e z) (ht : OwnedUntil i t e)
    (hsuf : (skipSep (surf i t)).chars <:+ (skipSep (surf i s)).chars)
    (hlt : (skipSep (surf i t)).chars.length < (skipSep (surf i s)).chars.length) : Cut i t := by
  by_cases he : skipSep (surf i t)=skipSep e
  · have hz : t.flowLevel=0 := by
      by_cases hzero : t.flowLevel=0
      · exact hzero
      · have hf : t.inFlow=true := by simp [ScannerState.inFlow]; omega
        exact (owned_until_not_exhausted path ht hf he).elim
    obtain ⟨ev,hbody⟩ := h.doc.body
    exact find_atomic path hz h.tail he.symm ((part_suffix (.body hbody)).trans h.doc.baseSuffix) h.final
  · exact .body ⟨h.doc,h.tail,h.final,ht,he,hsuf.trans h.within,by intro _; have := h.within.length_le; omega,.inr (Nat.lt_of_lt_of_le hlt h.within.length_le)⟩

theorem flow_has_body {i : String} {s : ScannerState} (h : Cut i s) (hf : s.inFlow=true) :
    ∃ b e z, BodyActive i s b e z := by
  cases h with
  | body h => exact ⟨_,_,_,h⟩
  | done hz _ | boundary hz _ _ _ _ _ => simp [ScannerState.inFlow,hz] at hf

/-- The source plan now needs only the true document-local preservation, not
any further boundary, directive, marker or document provenance hypotheses. -/
def BodyPreservation : Prop := ∀ i s t b e z, Member i → ScanPrefix i s → BodyActive i s b e z →
  scanNextToken s=.ok (some t) → OwnedUntil i t e

theorem atomic_prefix (H : BodyPreservation) {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : Cut i s := by
  induction path with
  | seed => exact atomic_seed hm
  | step path hs ih =>
    cases ih with
    | done _ he => exact (exhausted_no_success path he hs).elim
    | boundary hz hb hp ht he hstart => exact actual_boundary path hs hz hb hp ht he hstart
    | body ha =>
      obtain ⟨hsub,hlt⟩ := native_success_advance path hs
      exact recenter_body (.step path hs) ha (H i _ _ _ _ _ hm path ha hs) hsub hlt

lemma atomic_eof {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : Cut i s) (he : scanNextToken s=.ok none) : s.flowLevel=0 := by
  cases h with
  | done hz _ | boundary hz _ _ _ _ _ => exact hz
  | body ha => exact document_eof_closed path he ha.cut

theorem leaf33_from_body_preservation (H : BodyPreservation) : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h | ⟨h,hend⟩
  · exact L4YAML.Tests.Guards.FlowEofLeaf.step_no_flow_eof path h he
  · exact L4YAML.Tests.Guards.FlowEofLeaf.end_no_flow_eof hend (atomic_eof path (atomic_prefix H hm path) h) he

/-- All positive-depth transitions are now discharged by the original body
witness baked into the cut. Only zero-depth body transitions remain. -/
def ZeroBodyPreservation : Prop := ∀ i s t b e z, Member i → ScanPrefix i s → BodyActive i s b e z →
  s.flowLevel=0 → scanNextToken s=.ok (some t) → OwnedUntil i t e

theorem body_preservation_from_zero (H : ZeroBodyPreservation) : BodyPreservation := by
  intro i s t b e z hm path ha hs
  by_cases hz : s.flowLevel=0
  · exact H i s t b e z hm path ha hz hs
  · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    exact L4YAML.Tests.Guards.GrammarFlowSuccessfulPart.preserve_inside_window
      path hf ha.cut ha.before (ha.inside hf) ha.doc hs

theorem leaf33_from_zero_body (H : ZeroBodyPreservation) : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_body_preservation (body_preservation_from_zero H)

#print axioms leaf33_from_zero_body
#print axioms atomic_seed
#print axioms flow_has_body
#print axioms leaf33_from_body_preservation
end L4YAML.Tests.Guards.GrammarAtomicCut
