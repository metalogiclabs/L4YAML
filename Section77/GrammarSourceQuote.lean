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
  | neutral h hn hp hne _ =>
    rw [hflow] at h hn hp
    rcases read_seek h hn hq hc hchar with ⟨_,he⟩ | ⟨rfl,hl⟩
    · exact False.elim (hne he)
    · cases hp; exact ⟨rfl,rfl,rfl,hn,hl⟩
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc

/-- All contexts, including block keys and block values: a significant
selected quote byte belongs to an original quote production. Outside
fragments now retain their actual indicator, excluding empty prefixes. -/
lemma sig_quote_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some c) (hchar : QuoteChar c) : QuoteLex c q r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d
      rcases hchar with rfl | rfl <;> simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst c
        rcases hchar with rfl|rfl <;> exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hchar with rfl|rfl <;> simp at hc
    | quotedSingle h hq _ =>
      have hh : q.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; exact .single h hq
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; exact .double h
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hchar with rfl|rfl <;> simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hchar with rfl|rfl <;> simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hchar with rfl|rfl <;> simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> rcases hchar with rfl|rfl <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc

/-- Instead of a hypothetical `QuoteReading` or `Owed` premise, the actual
source cut provides the original quote lexeme and pays its six double-quote
lexical refusal sites, with no line-floor or successful-dispatch premise. -/
theorem tracked_double_sites {i : String} {s p : ScannerState} {e : ScanError}
    (path : ScanPrefix i s) (ht : TrackedCut i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (he : scanNextToken_dispatchContent (adOf p) '"'=.error e) :
    e.ctorIdx ≠ 2 ∧ e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 ∧ e.ctorIdx ≠ 23 := by
  obtain ⟨step⟩ := noncomment_source_step path ht hp (by decide)
  have hl := sig_quote_all step.fragment step.byte (.inl rfl)
  cases hl with
  | double hq => exact six_sites (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update step.corr) (by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp) hq he

#print axioms tracked_double_sites
end L4YAML.Tests.Guards.GrammarSourceQuote
