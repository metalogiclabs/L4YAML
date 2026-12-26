import GrammarLicensedExecution
import GrammarNativeSuccessAdvance
import GrammarSuccessPlainNoFloor
import GrammarSuccessPropertyUntil
import GrammarOwnedDispatchUntil
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarPartCut
open L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedDispatchUntil
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarFlowSuccessfulPart
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOriginAlignment L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
namespace L4YAML.Tests.Guards.GrammarLicensedFlow

/-- A local source atom can launch the existing typed flow replay without
manufacturing a document-sized tape or losing the enclosing native licenses. -/
theorem enter_ordinary {i : String} {s : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ho : Ordinary q r) :
    OwnedUntil i s r := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hb.depth])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix path).explicitSize
  obtain ⟨u,p,ht,_,he⟩ := ordinary_balanced ho [] rfl (by simp) .mid trivial false [] trivial
  have hq : p=false := he
  subst p
  refine ⟨q,.mid,u,[false],[],[],#[],none,hb.aligned,Or.inl hstack,?_,Sync.zero hb.depth,
    Aligned.seed hb.depth,ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack]
  · simp [hstack]
  · simp [ScannerState.inFlow,hb.depth]

theorem preserve_local_flow {i : String} {s t : ScannerState} {b e z : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hcut : OwnedUntil i s z)
    (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hinside : (skipSep (surf i s)).chars.length < b.chars.length)
    (hdoc : DocumentWindow i b e) (hend : e.chars.length≤z.chars.length) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  have hhash : c ≠ '#' := by intro he; subst c; exact no_success_hash hp hs
  obtain ⟨src⟩ := owned_source_step_until path hcut hf hp hhash
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse≠[] := by
    intro he
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hh
  cases classify_flow src.fragment hn src.corr src.byte src.role with
  | indicator hi =>
    obtain ⟨u,hr,_,ho⟩ := accept_indicator_until path hcut hf hp hi (actual_floor hf hp hs)
    have he := hr.run; rw [hs] at he; cases he; exact ho
  | quote hq => exact preserve_owned_quote path hcut hbefore hp hq hs
  | anchor he => subst c; exact preserve_owned_anchor path hcut hbefore hp hs
  | alias he => subst c; exact preserve_owned_alias path hcut hbefore hp hs
  | tag he => subst c; exact preserve_owned_tag path hcut hbefore hp hs
  | plain hstk hphase hrole hcan hctx hg hstop =>
    have hland : skipSep (surf i s)=src.landing := by
      obtain ⟨sp,hs'⟩ := corr_of_prefix path
      obtain ⟨a,hca,hskip⟩ := land_skip hs' hp
      have he := ScannerSurfCorr_unique hca src.corr
      rw [surf_of_corr (prefix_input path) hs',hskip,he,prep_noncomment_stop hp src.corr hhash]
    rw [hland] at hinside
    have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    have hfree := native_inside_free hdoc hip src.corr hinside (plain_strict_any hg)
      (Nat.le_trans hend (selected_within src))
    exact preserve_flow_plain_free path hf hp src hfree hstk hphase hrole hcan hctx hg hstop hs


/-- Local flow replay preserves the actual source tape and every historical
block license across nested flow work. The document end is a separate
boundary from the current collection's end. -/
theorem local_flow_with_env {i : String} {s t : ScannerState} {A : Warrant} {b e z : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hcut : OwnedUntil i s z)
    (henv : NativeEnv i s A) (hbefore : skipSep (surf i s)≠skipSep z)
    (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (hdoc : DocumentWindow i b e) (hend : e.chars.length≤z.chars.length)
    (hs : scanNextToken s=.ok (some t)) :
    OwnedUntil i t z ∧ NativeEnv i t A :=
  ⟨preserve_local_flow path hf hcut hbefore hinside hdoc hend hs,henv.forward hs⟩

#print axioms enter_ordinary
#print axioms local_flow_with_env
end L4YAML.Tests.Guards.GrammarLicensedFlow
