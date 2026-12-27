import GrammarDocumentEndCut
import GrammarSuccessfulRecipe
import GrammarNativeLanding
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentPlan L4YAML.Tests.Guards.GrammarDocumentEntry
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarOriginAlignment L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarNativeLanding
namespace L4YAML.Tests.Guards.GrammarPartCut

/-- The actual source plan carries a single current part and its original
remaining plan. The next significant native cursor is within this part.
Only a positive-depth scanner must be strictly inside its part. -/
structure ActivePart (i : String) (s : ScannerState) (b e z : SurfPos) : Prop where
  part : Part b e
  originSuffix : b.chars <:+ (behindMark i.toList).chars
  tail : Plan e z
  final : z.chars=[]
  cut : OwnedUntil i s e
  before : skipSep (surf i s) ≠ skipSep e
  within : (skipSep (surf i s)).chars <:+ b.chars
  inside : s.inFlow=true → (skipSep (surf i s)).chars.length < b.chars.length

def PartCut (i : String) (s : ScannerState) : Prop :=
  (s.flowLevel=0 ∧ (skipSep (surf i s)).chars=[]) ∨ ∃ b e z, ActivePart i s b e z

/-- All original source parts, not only document bodies, have their exact
local tape. At an actual aligned part boundary flow ownership resets. -/
theorem enter_part {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hpart : Part b e) (hzero : s.flowLevel=0)
    (hstart : skipSep b=skipSep (surf i s)) : OwnedUntil i s e := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hzero])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix path).explicitSize
  obtain ⟨u,q,ht,_,he⟩ := part_balanced hpart [] rfl (by simp) .mid trivial false [] trivial
  have hq : q=false := he
  subst q
  refine ⟨b,.mid,u,[false],[],[],#[],none,hstart,Or.inl hstack,?_,Sync.zero hzero,
    Aligned.seed hzero,ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack]
  · simp [hstack]
  · simp [ScannerState.inFlow,hzero]

/-- Skip exhausted source parts at the *actual* native boundary. The first
nonempty part supplies the next cut; the source plan can never create a flow
stack at a separator. -/
theorem find_part {i : String} {s : ScannerState} {q z : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (ht : Plan q z)
    (hs : skipSep q=skipSep (surf i s)) (hp : q.chars <:+ (behindMark i.toList).chars)
    (he : z.chars=[]) : PartCut i s := by
  induction ht with
  | nil =>
    left; refine ⟨hz,?_⟩
    rw [←hs]
    simp [skipSep,skip,he]
  | cons q r z hpart tail ih =>
    by_cases hsame : skipSep q=skipSep r
    · exact ih (hsame.symm.trans hs) ((part_suffix hpart).trans hp) he
    · right; refine ⟨q,r,z,⟨hpart,hp,tail,he,enter_part path hpart hz hs,?_,?_,?_⟩⟩
      · exact fun h => hsame (hs.trans h)
      · rw [←hs]; exact skip_suffix false q.chars q.col
      · simp [ScannerState.inFlow,hz]

/-- Source plan starts from the native seed, including BOM/separator
handling. No unknown document marker scan is used. -/
theorem part_cut_seed {i : String} (hm : Member i) : PartCut i (scanSeed i) := by
  obtain ⟨ev,h⟩ := hm.1
  obtain ⟨col,hplan⟩ := source_plan h
  exact find_part ScanPrefix.seed (scanSeed_depth0 i).1 hplan
    (by rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]) (List.suffix_refl _) rfl

/-- After a successful part-local step, either retain the original source
part or enter the next part at a zero-flow boundary. The strict actual
source advance is the only extra fact needed for the inside-body window. -/
theorem recenter {i : String} {s t : ScannerState} {b e z : SurfPos}
    (path : ScanPrefix i t) (h : ActivePart i s b e z) (ht : OwnedUntil i t e)
    (hsuf : (skipSep (surf i t)).chars <:+ (skipSep (surf i s)).chars)
    (hlt : (skipSep (surf i t)).chars.length < (skipSep (surf i s)).chars.length) : PartCut i t := by
  by_cases he : skipSep (surf i t)=skipSep e
  · have hz : t.flowLevel=0 := by
      by_cases hzero : t.flowLevel=0
      · exact hzero
      · have hf : t.inFlow=true := by simp [ScannerState.inFlow]; omega
        exact (owned_until_not_exhausted path ht hf he).elim
    exact find_part path hz h.tail he.symm ((part_suffix h.part).trans h.originSuffix) h.final
  · right
    refine ⟨b,e,z,⟨h.part,h.originSuffix,h.tail,h.final,ht,he,hsuf.trans h.within,?_⟩⟩
    intro _; have hh := h.within.length_le; omega

/-- This local property is sufficient to close the original leaf 33.
It asks only for actual successful part transports, not successful acceptance
of every grammatical step before proving preservation. -/
def LocalTransport : Prop := ∀ i s t b e z, Member i → ScanPrefix i s → ActivePart i s b e z →
  scanNextToken s=.ok (some t) → OwnedUntil i t e ∧
  (skipSep (surf i t)).chars <:+ (skipSep (surf i s)).chars ∧
  (skipSep (surf i t)).chars.length < (skipSep (surf i s)).chars.length

lemma eof_closed {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : PartCut i s) (he : scanNextToken s=.ok none) : s.flowLevel=0 := by
  rcases h with ⟨hz,_⟩ | ⟨_,_,_,h⟩
  · exact hz
  · exact document_eof_closed path he h.cut

#print axioms part_cut_seed
#print axioms recenter
#print axioms eof_closed
end L4YAML.Tests.Guards.GrammarPartCut
