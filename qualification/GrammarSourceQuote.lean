import GrammarNativeLanding
import GrammarQuotedSiteSafety
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Demand Need)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction)
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarSourceStep
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex read_seek)
open L4YAML.Tests.Guards.GrammarTrackedQuoteAccept
open L4YAML.Tests.Guards.GrammarQuotedSiteSafety
open L4YAML.Tests.Guards.GrammarTrackedCut
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSourceQuote

/-- A significant original flow fragment at a quote is exactly the grammar
quote production. This consumes the single common source-step zipper. -/
lemma sig_quote {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hf : a ≠ [])
    (hq : skipSep q=q) (hc : q.chars.head?=some c) (hchar : QuoteChar c) :
    a=b ∧ ps=rs ∧ v=.json ∧ Can true .starter u ∧ QuoteLex c q r := by
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp hne =>
    rw [hflow] at h hn hp
    rcases read_seek h hn hq hc hchar with ⟨_,he⟩ | ⟨rfl,hl⟩
    · exact False.elim (hne he)
    · cases hp; exact ⟨rfl,rfl,rfl,hn,hl⟩
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc

/-- Instead of a hypothetical `QuoteReading` or `Owed` premise, the actual
source cut provides the original quote lexeme and pays its six double-quote
lexical refusal sites, with no line-floor or successful-dispatch premise. -/
theorem tracked_double_sites {i : String} {s p : ScannerState} {e : ScanError}
    (path : ScanPrefix i s) (ht : TrackedCut i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (he : scanNextToken_dispatchContent p '"'=.error e) :
    e.ctorIdx ≠ 2 ∧ e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 ∧ e.ctorIdx ≠ 23 := by
  obtain ⟨step⟩ := noncomment_source_step path ht hp (by decide)
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro h
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [h,hf] at hfa
  obtain ⟨_,_,_,_,hl⟩ := sig_quote step.fragment hn (prep_noncomment_stop hp step.corr (by decide)) step.byte (.inl rfl)
  cases hl with
  | double hq => exact six_sites step.corr (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp) hq he

#print axioms tracked_double_sites
end L4YAML.Tests.Guards.GrammarSourceQuote
