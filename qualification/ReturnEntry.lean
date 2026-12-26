import GrammarDocumentEndCut
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.ReturnEntry

/- The body window can be restricted to a single outer collection, even
   for a key or a value far from the beginning of the document. -/
def Window (i : String) (s : ScannerState) : Prop :=
  ∃ q e : SurfPos, ∃ n : Nat, ∃ ctx : YamlContext, ∃ ev : List Event,
    GrammarContextTape.inside ctx = false ∧
    (TFlowSequence n ctx q e ev ∨ TFlowMapping n ctx q e ev) ∧
    SafeEnd e ∧ TrailingEnd e ∧ skipSep q=skipSep (surf i s) ∧ skipSep (surf i s) ≠ skipSep e

lemma window_cut {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (hzero : s.flowLevel=0) (hw : Window i s) :
    ∃ e, OwnedUntil i s e ∧ skipSep (surf i s) ≠ skipSep e := by
  obtain ⟨b,e,n,ctx,ev,hmode,hw,hs,ht,hstart,hne⟩ := hw
  have hb : Balanced false .quiet .starter .json b e none := by
    rw [←hmode]
    rcases hw with h | h
    · exact tFlowSequenceTape h hs (fun _ => ht)
    · exact tFlowMappingTape h hs (fun _ => ht)
  obtain ⟨u,q,htape,_,he⟩ := hb [] rfl (by simp) .mid (.inl rfl) false [] trivial
  have he' : q=false := he
  subst q
  have hsync := (FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hzero])
  have hsize := (GrammarLiveFlowKey.live_prefix path).explicitSize
  refine ⟨e,?_,hne⟩
  refine ⟨b,.mid,u,[false],[],[],#[],none,hstart,Or.inl hstack,?_,Sync.zero hzero,
    Aligned.seed hzero,ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack]
  · simp [hstack]
  · simp [ScannerState.inFlow,hzero]

lemma enter {i : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hc : c='[' ∨ c='{') (hw : Window i s) :
    ∃ e, OwnedUntil i t e := by
  obtain ⟨e,ht,hne⟩ := window_cut path hz hw
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hpk0 : p.peekAt? 0=p.peek? := rfl
  have hf : p.inFlow=false := by
    simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hp,hz]
  have hs : scanNextToken_dispatchStructural p c = .ok none := by
    rcases hc with rfl|rfl <;>
      simp [scanNextToken_dispatchStructural,bind,Except.bind,pure,Except.pure,hf,
        atDocumentStart,atDocumentEnd,hpk0,hpk]
  have hg : LandingGuards s p ∧ ContentGuards p := by
    unfold scanNextToken at hn
    simp only [hp,bind,Except.bind,pure,Except.pure,hs] at hn
    cases h1 : scanNextToken_checkDanglingNode s p with
    | error _ => simp [h1] at hn
    | ok a =>
      cases h2 : scanNextToken_checkFlowValueIndent s p with
      | error _ => simp [h1,h2] at hn
      | ok b =>
        cases h3 : scanNextToken_checkNoPendingDirectives p with
        | error _ => simp [h1,h2,hs,h3] at hn
        | ok d =>
          cases h4 : scanNextToken_checkBareDocument p with
          | error _ => simp [h1,h2,hs,h3,h4] at hn
          | ok f => exact ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  have hchar : GrammarRoleFlowSeek.FlowChar c := by
    rcases hc with rfl|rfl <;> simp [GrammarRoleFlowSeek.FlowChar]
  obtain ⟨u,hr,_,hu⟩ := GrammarOwnedFlowUntil.accept_flow_until path ht hne hp hchar hg.1 hs hg.2
  rw [hr.run] at hn
  cases hn
  exact ⟨e,hu⟩

#print axioms enter
end L4YAML.Tests.Guards.ReturnEntry
