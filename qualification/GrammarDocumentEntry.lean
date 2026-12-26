import GrammarDocumentPlan
import GrammarOwnedUntil
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarDocumentPlan
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarDocumentEntry

/-- At an actual reached document entry, the body from the original plan
initializes the local ownership tape. No synthetic native state is built. -/
theorem enter_body {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e)
    (hzero : s.flowLevel=0) (hstart : skipSep b=skipSep (surf i s)) :
    OwnedUntil i s e := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length = s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hzero])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix path).explicitSize
  obtain ⟨ev,hbody⟩ := hdoc.body
  obtain ⟨u,ht⟩ := body_tape hbody
  refine ⟨b,.mid,u,[false],[],[],#[],none,hstart,Or.inl hstack,?_,Sync.zero hzero,
    Aligned.seed hzero,ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack]
  · simp [hstack]
  · simp [ScannerState.inFlow,hzero]

/-- A part's source range is exact, including directives and comments. -/
theorem part_suffix {q r : SurfPos} (h : Part q r) : r.chars <:+ q.chars := by
  obtain ⟨u,t,ht,_,_⟩ := part_balanced h [] rfl (by simp) .mid trivial false [] trivial
  exact L4YAML.Tests.Guards.GrammarSourceTapeSpan.tape_suffix ht

/-- Keep the source prefix and the exact window of every body while consuming
the plan. The document evidence does not have to be reconstructed from
scanner guesses. -/
inductive BodyAt (b e : SurfPos) : SurfPos → SurfPos → Prop where
  | here {r : SurfPos} {ev : List Event} : TLBareDocument b e ev → Plan e r → BodyAt b e b r
  | later {q r z : SurfPos} : Part q r → BodyAt b e r z → BodyAt b e q z

theorem body_at_window {i : String} {q r b e : SurfPos} (h : BodyAt b e q r)
    (hs : q.chars <:+ (behindMark i.toList).chars) : DocumentWindow i b e := by
  induction h with
  | here h _ => exact ⟨hs,_,h⟩
  | later hp _ ih => exact ih ((part_suffix hp).trans hs)

#print axioms enter_body
#print axioms body_at_window
end L4YAML.Tests.Guards.GrammarDocumentEntry
