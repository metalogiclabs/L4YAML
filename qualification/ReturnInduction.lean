import ReturnProperty
import ReturnEntry
import ReturnLaw
import ReturnQuote
import Section77Residual
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedDispatch (Indicator)
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarOwnedSelectedPlain
open L4YAML.Tests.Guards.ReturnLaw
namespace L4YAML.Tests.Guards.ReturnInduction
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarOwnedPlainUntil
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
lemma replay_subwindow {i : String} {s p : ScannerState} {c : Char} {b d e : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c e)
    (hdoc : DocumentWindow i b d) (hbound : d.chars.length ≤ e.chars.length)
    (hinside : src.landing.chars.length < b.chars.length)
    (hq : n≤src.landing.col) (hi : (n : Int)>p.currentIndent)
    (hplain : PlainSelection n src.landing src.finish s.flowStack.toList.reverse src.nextStack
      src.before src.after src.phase src.nextPhase) :
    ∃ t landed, Recipe s (some t) ∧ OwnedUntil i t e ∧
      GStar SSWhite src.finish landed ∧ ScannerSurfCorr t landed := by
  have hip : p.input=i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans
    (L4YAML.Tests.Guards.RefusalLocal.prefix_input path)
  have hr := src.rest
  have delta := src.delta
  have explicitDelta := src.explicitDelta
  obtain ⟨hstk,ha,hph,hg,hstop,hcan⟩ :
      src.nextStack=s.flowStack.toList.reverse ∧ src.after=.yaml ∧ src.nextPhase=src.phase ∧
      SNsPlain n .flowIn src.landing src.finish ∧ FStop n .flowIn src.finish ∧
      Can true .starter src.before := by
    generalize src.landing = q at hplain
    generalize src.finish = r at hplain
    generalize s.flowStack.toList.reverse = a at hplain
    generalize src.nextStack = a' at hplain
    generalize src.before = u at hplain
    generalize src.after = v at hplain
    generalize src.phase = ps at hplain
    generalize src.nextPhase = ps' at hplain
    cases hplain with
    | mk h hstop hcan => exact ⟨rfl,rfl,rfl,h,hstop,hcan⟩
  have hfree := native_inside_free hdoc hip src.corr hinside (plain_strict hg) (Nat.le_trans hbound (selected_within src))
  rw [hstk,ha,hph] at hr
  exact replay_owned_plain_until path hf hp src.corr hq hi hfree src.role src.phaseSync
    src.align src.explicitAlign (src.real hf) (src.fresh hf) hr delta explicitDelta hcan hg hstop


/- The obligation lives only from the most recent outer opener up to
   its matching close. A second document may have a different end. -/
def Active (i : String) (s : ScannerState) : Prop :=
  s.flowLevel = 0 ∨ ∃ e, OwnedUntil i s e

def Selected (i : String) (s p : ScannerState) (c : Char) (e : SurfPos) : Prop :=
  ∃ (b d : SurfPos) (n : Nat) (src : UntilSourceStep i s p c e),
    DocumentWindow i b d ∧ d.chars.length ≤ e.chars.length ∧ src.landing.chars.length < b.chars.length ∧
    n ≤ src.landing.col ∧ (n : Int) > p.currentIndent ∧
    PlainSelection n src.landing src.finish s.flowStack.toList.reverse src.nextStack
      src.before src.after src.phase src.nextPhase

/- A classified transition can be paid with no post-state hypothesis. -/
lemma covered {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (ht : OwnedUntil i s e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t))
    (hc : Indicator s p c ∨ QuoteChar c ∨ ReturnProperty.Head c ∨ Selected i s p c e) : OwnedUntil i t e := by
  rcases hc with hi | hq | hprop | ⟨b,d,n,src,hd,hbound,ha,hb,hi,hplain⟩
  · obtain ⟨u,hr,_,hu⟩ := GrammarOwnedDispatchUntil.accept_indicator_until path ht hf hp hi
      (ReturnQuote.passed_floor hf hp hn)
    rw [hr.run] at hn
    cases hn
    exact hu
  · exact ReturnQuote.quote_step path hf ht hp hq hn
  · exact ReturnProperty.property_step path hf ht hp hprop hn
  · obtain ⟨u,_,hr,hu,_⟩ := replay_subwindow path hf hp src hd hbound ha hb hi hplain
    rw [hr.run] at hn
    cases hn
    exact hu

inductive Loss (i : String) (s p t : ScannerState) (c : Char) : Prop where
  | enter : s.flowLevel=0 → (c='[' ∨ c='{') → ¬ ReturnEntry.Window i s → Loss i s p t c
  | inside (e : SurfPos) : s.inFlow=true → OwnedUntil i s e →
      ¬ Indicator s p c → ¬ QuoteChar c → ¬ ReturnProperty.Head c → ¬ Selected i s p c e → Loss i s p t c

/- The first loss is a constructive localization of the remaining proof
   work. It does not assume that any such loss is a grammar defect. -/
def BreakAt (i : String) (s p t : ScannerState) (c : Char) : Prop :=
  ScanPrefix i s ∧ scanNextToken_preprocess s=.ok (some (p,c)) ∧
  scanNextToken s=.ok (some t) ∧ ¬ Active i t ∧ Loss i s p t c

lemma classify {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hs : Active i s) (ht : ¬ Active i t) :
    BreakAt i s p t c := by
  refine ⟨path,hp,hn,ht,?_⟩
  by_cases hz : s.flowLevel=0
  · have hc : c='[' ∨ c='{' := by
      apply Classical.byContradiction
      intro h
      exact ht (.inl ((return_law hp hn).mpr (.inl ⟨hz,fun a => h (.inl a),fun a => h (.inr a)⟩)))
    exact .enter hz hc (fun hw => ht (.inr (ReturnEntry.enter path hz hp hn hc hw)))
  · obtain ⟨e,he⟩ := hs.resolve_left hz
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hn' : ¬ (Indicator s p c ∨ QuoteChar c ∨ ReturnProperty.Head c ∨ Selected i s p c e) :=
      fun h => ht (.inr ⟨e,covered path hf he hp hn h⟩)
    exact .inside e hf he (fun h => hn' (.inl h)) (fun h => hn' (.inr (.inl h)))
      (fun h => hn' (.inr (.inr (.inl h)))) (fun h => hn' (.inr (.inr (.inr h))))

lemma prefix_or_loss {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    Active i s ∨ ∃ a p t c, BreakAt i a p t c := by
  induction path with
  | seed => exact .inl (.inl (scanSeed_depth0 i).1)
  | @step a t path hn ih =>
    rcases ih with ha | h
    · by_cases ht : Active i t
      · exact .inl ht
      · obtain ⟨p,c,hp,_⟩ := step_kind hn
        exact .inr ⟨a,p,t,c,classify path hp hn ha ht⟩
    · exact .inr h

def Stable : Prop := ∀ i, Member i → ∀ a p t c, ¬ BreakAt i a p t c

lemma stable_iff : Stable ↔ ∀ i, Member i → ∀ s, ScanPrefix i s → Active i s := by
  constructor
  · intro h i hm s path
    rcases prefix_or_loss path with a | ⟨a,p,t,c,hb⟩
    · exact a
    · exact (h i hm a p t c hb).elim
  · intro h i hm a p t c hb
    exact hb.2.2.2.1 (h i hm t (.step hb.1 hb.2.2.1))

lemma leaf33 (h : Stable) : ScansAt 33 := by
  apply GrammarDocumentEndCut.leaf33_from_document_cut
  intro i s hm path _ hpos
  exact (stable_iff.mp h i hm s path).resolve_left hpos

/- Other leaves need separate evidence of step and zero-depth end guards.
   A failure at an unowned prefix has a preceding loss on that input. -/
def Guard (k : Nat) : Prop :=
  ∀ i, Member i → ∀ s (e : ScanError), ScanPrefix i s → Active i s → e.ctorIdx = k →
    scanNextToken s ≠ .error e ∧ (s.flowLevel=0 → scanNextToken s=.ok none → ¬ EndError s e)

lemma guard33 : Guard 33 := by
  intro i _ s e path _ hk
  exact ⟨fun he => FlowEofLeaf.step_no_flow_eof path he hk,
    fun hz _ he => FlowEofLeaf.end_no_flow_eof he hz hk⟩

lemma leaf_of_guard {k : Nat} (h : Stable) (g : Guard k) : ScansAt k := by
  intro i e hs hk hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have ha := stable_iff.mp h i hm s path
  have hg := g i hm s e path ha hk
  rcases hsite with he | ⟨hn,he⟩
  · exact hg.1 he
  · apply hg.2 _ hn he
    rcases ha with hz | ⟨_,ht⟩
    · exact hz
    · exact GrammarDocumentEndCut.document_eof_closed path hn ht

lemma remaining (h : Stable)
    (g : ∀ k, k ∈ Section77Residual.remainingScans → k ≠ 33 → Guard k) :
    Section77Residual.Remaining := by
  intro k hk
  by_cases h33 : k=33
  · subst k; exact leaf33 h
  · exact leaf_of_guard h (g k hk h33)

#print axioms prefix_or_loss
#print axioms stable_iff
#print axioms guard33
#print axioms leaf33
#print axioms remaining
end L4YAML.Tests.Guards.ReturnInduction
