import StreamCensus95
import GrammarMapFrameGuard
import BareDocumentAtStep
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackBase
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarMapFrameGuard L4YAML.Tests.Guards.GrammarUnwindTrailing
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.Section77Residual
namespace L4YAML.Tests.Guards.FinalScannerFrontier

/-- The two original unclosed leaves are reduced to the exact native
landing and termination guards, rather than an assumed well-formed scan. -/
structure Conditions : Prop where
  unwind : ∀ {i s}, Member i → ScanPrefix i s → ∀ t,
    skipToContent s=.ok t → t.hasMore=true →
    t.currentIndent≤(t.col:Int) ∨ (∃ e∈t.indents, e.column=(t.col:Int)) ∨ atDocumentBoundary t=true
  mapLanding : ∀ {i s p c}, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) →
    (c='?' ∨ c=':') → (adOf p).inFlow=false → atSequenceIndent (adOf p)=false
  savedKey : ∀ {i s p c}, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) →
    c=':' → (adOf p).inFlow=false → (adOf p).simpleKey.possible=true →
      ∀ top, (adOf p).indents.back?=some top →
        (top.isSequence && ((adOf p).simpleKey.pos.col : Int)==top.column)=false
  bare : ∀ {i s p c}, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) →
    scanNextToken_dispatchStructural p c=.ok none → BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p)
  dangling : ∀ {i s p c}, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) →
    BareDocumentAtStep.Ok false (scanNextToken_checkDanglingNode s p)
  dash : ∀ {i s p c}, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) →
    scanNextToken_dispatchStructural p c=.ok none → c='-' → BareDocumentAtStep.Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c)
  eof : ∀ {i s}, Member i → ScanPrefix i s → scanNextToken s=.ok none →
    BareDocumentAtStep.Ok false (scanLoop_checkDanglingNode s)

theorem closes (h : Conditions) : Section77 := by
  apply StreamCensus95.section77.mpr
  intro k hk
  have he : k=30 ∨ k=36 := by
    change k∈StreamCensus95.residual at hk
    have hr : StreamCensus95.residual=[30,36] := by decide
    rw [hr] at hk; simpa using hk
  rcases he with rfl|rfl
  · apply TrailingAtStep.leaf30_reduces
    · intro i s hm path
      have hb := bundle_of_prefix path
      exact prep_safe_of_frame hb.mono hb.base (h.unwind hm path)
    · intro i s p c hm path hp _
      exact block_dispatch_safe (h.mapLanding hm path hp) (h.savedKey hm path hp)
  · exact BareDocumentAtStep.leaf36_reduces h.bare h.dangling h.dash h.eof

#print axioms closes
end L4YAML.Tests.Guards.FinalScannerFrontier
