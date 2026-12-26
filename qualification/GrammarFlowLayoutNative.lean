import GrammarFlowLayout
import GrammarOwnedDispatch
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowLayoutNative

/-- The source floor is scoped to one complete outer flow span. A saved
native outer block owner is strictly below the source floor; both stay fixed
while inside the span. The cut tolerates scanner-borrowed separator bytes. -/
def LayoutCut (i : String) (s : ScannerState) : Prop :=
  ∃ (n : Nat) (q f : SurfPos), (s.currentIndent : Int) < (n : Int) ∧ n ≤ q.col ∧
    Path n q f ∧ skipSep q=skipSep (surf i s) ∧ skipSep q ≠ skipSep f

/-- A prepared native noncomment landing inherits the exact source floor,
with no externally provided physical column inequality. -/
theorem prepared_floor {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : LayoutCut i s)
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hhash : c ≠ '#') : (p.currentIndent : Int) < (p.col : Int) := by
  obtain ⟨n,q,f,hi,hq,hPath,hs,hne⟩ := h
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨landing,hc,hskip⟩ := land_skip hsp hp
  have hland : skipSep q=landing := by
    rw [hs,surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hc hhash]
  have hcol := flow_landing_ge hPath hq hne
  rw [hland] at hcol
  have hpc := hc.2
  have hpi := L4YAML.Tests.Guards.GrammarRootFlow.prep_flow_indent hf hp
  rw [hpi]
  omega

/-- Native seven-indicator dispatcher without a supplied line or layout
inequality. The remaining obligation is to maintain both source receipts
along the full prefix, not to prove each of seven dispatch branches again. -/
theorem accept_indicators_from_layout {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hOwn : OwnedCut i s) (hLayout : LayoutCut i s)
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hi : Indicator s p c) : ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ OwnedCut i t := by
  have hh : c ≠ '#' := by
    rcases hi with hc | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
    · decide
    · decide
  have hg := prepared_floor path hLayout hf hp hh
  exact accept_flow_indicator path hOwn hf hp hi (by omega)

/-- The source's final close is retained when the native opener succeeds.
This gives the exact lower bound and source span at the next actual cursor. -/
theorem init_layout_open {i : String} {s p t : ScannerState} {c close : Char}
    {n : Nat} {q r z f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hopen : GLit c q r) (hclose : GLit close z f)
    (hpair : (c='[' ∧ close=']') ∨ (c='{' ∧ close='}'))
    (hr : n≤r.col) (hPath : Path n r z) (hi : p.currentIndent < (n : Int)) :
    LayoutCut i t := by
  have hcorr : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hbracket : c='[' ∨ c=']' ∨ c='{' ∨ c='}' := by rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  have hdispatch := native_bracket_dispatch step hp hbracket
  have had : (adOf p).currentIndent=p.currentIndent := by unfold adOf; split <;> rfl
  have hresult : ScannerSurfCorr t r ∧ t.currentIndent=p.currentIndent := by
    rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
    · have hh := replay_bracket (.openSeq hopen) hcorr (rfl : agrees (adOf p) (adOf p).flowStack.toList.reverse) hdispatch
      have he := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hdispatch
      simp [bind,Except.bind,pure,Except.pure] at he
      subst t
      refine ⟨hh.1,?_⟩
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents]
      exact had
    · have hh := replay_bracket (.openMap hopen) hcorr (rfl : agrees (adOf p) (adOf p).flowStack.toList.reverse) hdispatch
      have he := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hdispatch
      simp [bind,Except.bind,pure,Except.pure] at he
      subst t
      refine ⟨hh.1,?_⟩
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents]
      exact had
  have hc' : close=']' ∨ close='}' := by rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  refine ⟨n,r,f,hresult.2 ▸ hi,hr,append hPath (atom (.lit hclose (by rcases hc' with rfl|rfl <;> decide))),?_,path_before_close hPath hclose hc'⟩
  rw [surf_of_corr (prefix_input (.step path step)) hresult.1]

open L4YAML.Proofs.Serialization.TraceOf (TFlowSequence TFlowMapping)
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)

/-- For a one-line implicit block key, the grammar's zero indent parameter
is a context distinction, not a physical restriction. Lift the entire
original flow key to just above its native enclosing floor. -/
theorem key_sequence_layout {i : String} {s p t : ScannerState} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'[')))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hf : p.inFlow=false) (h : TFlowSequence 0 .blockKey q f ev) : LayoutCut i t := by
  obtain ⟨r,z,ho,hPath,he⟩ := key_sequence_open h
  have hB := bundle_of_prefix path
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hB.cf hB.base p '[' hp hf
  have hcol := hc.2
  have hr : q.col+1≤r.col := by cases ho; simp
  exact init_layout_open path hp step hc ho he (Or.inl ⟨rfl,rfl⟩) hr hPath (by omega)

theorem key_mapping_layout {i : String} {s p t : ScannerState} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'{')))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hf : p.inFlow=false) (h : TFlowMapping 0 .blockKey q f ev) : LayoutCut i t := by
  obtain ⟨r,z,ho,hPath,he⟩ := key_mapping_open h
  have hB := bundle_of_prefix path
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hB.cf hB.base p '{' hp hf
  have hcol := hc.2
  have hr : q.col+1≤r.col := by cases ho; simp
  exact init_layout_open path hp step hc ho he (Or.inr ⟨rfl,rfl⟩) hr hPath (by omega)

#print axioms key_sequence_layout
#print axioms key_mapping_layout
#print axioms init_layout_open
#print axioms prepared_floor
#print axioms accept_indicators_from_layout
end L4YAML.Tests.Guards.GrammarFlowLayoutNative
