import GrammarSuccessContentUntil
import GrammarOwnedSelectedPlain
import GrammarDocumentEndCut
import GrammarGuardedLayout
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarDocumentEndCut (plain_strict_any)
open L4YAML.Tests.Guards.GrammarSuccessContentUntil
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarOwnedSelectedPlain
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarPlainSpan
open L4YAML.Tests.Guards.GrammarGuardedLayout
namespace L4YAML.Tests.Guards.GrammarSuccessPlainUntil

/-- The source plain-key receipt preserves the stack and phase; unlike a
multiline flow-in scalar, the key's actual original span is one line. -/
inductive KeySelection (n : Nat) : SurfPos → SurfPos → List Bool → List Bool →
    Role → Role → List Bool → List Bool → Prop where
  | mk {q r : SurfPos} {a : List Bool} {u : Role} {ps : List Bool} :
      SNsPlain n .flowKey q r → FStop n .flowKey r → Can true .starter u →
      KeySelection n q r a a u .yaml ps ps

/-- The actual source key and its current original document window suffice
for successful content replay. The native whole-step success already settles
its landing/indentation gates. No positive floor or special marker oracle. -/
theorem preserve_selected_key {i : String} {s p t : ScannerState} {c : Char} {b e : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c e) (hdoc : DocumentWindow i b e)
    (hinside : src.landing.chars.length < b.chars.length)
    (hplain : KeySelection n src.landing src.finish s.flowStack.toList.reverse src.nextStack
      src.before src.after src.phase src.nextPhase)
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  have hip : p.input=i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans
    (L4YAML.Tests.Guards.RefusalLocal.prefix_input path)
  obtain ⟨hstk,ha,hph,hg,hstop,hcan⟩ :
      src.nextStack=s.flowStack.toList.reverse ∧ src.after=.yaml ∧ src.nextPhase=src.phase ∧
      SNsPlain n .flowKey src.landing src.finish ∧ FStop n .flowKey src.finish ∧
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
  have hlt := plain_strict_any hg
  have hfree := selected_document_free src hdoc hip hinside hlt
  have hboundary : p.col=0 → atDocumentBoundary p=false := fun _ => boundary_false src.corr (forbidden_head hfree hlt)
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hder := flow_one_line_ok (Or.inr rfl) hg
  have hfirst := by cases hder with | mk _ _ he _ => exact first_dispatch hf' src.corr hpk he
  obtain ⟨hplain,_,_,_,_,_,_,_⟩ := hfirst
  have hQuestion : ¬ QuestionHead src.landing := by
    intro hh
    have he : c='?' := Option.some.inj (src.byte.symm.trans hh.1)
    subst c
    have hblank := hh.2
    rw [←peekAt_of_corr src.corr] at hblank
    cases hnext : p.peekAt? 1 with
    | none => simp [canStartPlainScalarBool,hnext] at hplain
    | some x =>
      simp [canStartPlainScalarBool,hnext,hf'] at hplain
      simp [hnext] at hblank
      have hnot : (isBlankBool x || isFlowIndicatorBool x)=false := by simpa [isBlankBool] using hplain.1.1
      simp [hblank] at hnot
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨u,landed,hw,hd',hcorr,hout,hreal'⟩ := native_flow_key_plain hf' src.corr hpk hg hstop hboundary
  rw [hd] at hd'; cases hd'
  have hrest := src.rest
  rw [hstk,ha,hph] at hrest
  exact preserve_owned_content_until path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hcorr (gstar_sswhite_skip hw) hout hreal' (by decide) hQuestion hs

/-- The guarded source span can agree with an independently selected guarded
plain tape even across grammar contexts/indices. This is a source theorem,
not a claim that arbitrary unguarded layouts choose the same edge. -/
theorem selected_plain_endpoint {n k : Nat} {c d : YamlContext} {q r z : SurfPos}
    (hc : FlowCtx c) (hd : FlowCtx d)
    (h : SNsPlain n c q r) (hs : FStop n c r)
    (h' : SNsPlain k d q z) (hs' : FStop k d z) : r=z :=
  plain_exact_of_cross_stops hc hd h hs h' hs'

/-- Actual successful multiline plain replay consumes the original selected
flow-in span once the same source scope gives its floor. Determinism identifies
the already-reached successor with the source-directed native recipe. -/
theorem preserve_selected_flow_in {i : String} {s p t : ScannerState} {c : Char} {b e : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c e) (hdoc : DocumentWindow i b e)
    (hinside : src.landing.chars.length < b.chars.length)
    (hq : n≤src.landing.col) (hi : (n : Int)>p.currentIndent)
    (hplain : PlainSelection n src.landing src.finish s.flowStack.toList.reverse src.nextStack
      src.before src.after src.phase src.nextPhase)
    (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  obtain ⟨u,_,hr,ho,_,_⟩ := replay_selected path hf hp src hdoc hinside hq hi hplain
  have he := hr.run
  rw [hs] at he; cases he; exact ho

#print axioms preserve_selected_flow_in
#print axioms preserve_selected_key
#print axioms selected_plain_endpoint
end L4YAML.Tests.Guards.GrammarSuccessPlainUntil
