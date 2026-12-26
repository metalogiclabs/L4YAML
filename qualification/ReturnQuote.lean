import GrammarSourceQuote
import GrammarOwnedDispatchUntil
import GrammarOwnedSelectedPlain
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek
open L4YAML.Tests.Guards.GrammarOwnedContentUntil L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Demand)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
namespace L4YAML.Tests.Guards.ReturnQuote

/- A successful step inside flow already passed the structural floor.
   Do not ask a grammar witness for this a second time. -/
lemma passed_floor {s p t : ScannerState} {c : Char}
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) :
    ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by
  rintro ⟨ha,hb⟩
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have h := GrammarFlowCommon.inside_landing_guards s p hf
  simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,h.dangling,h.flowIndent,
    scanNextToken_dispatchStructural,hf',ha,hb] at hn

lemma quote_tokens {p t : ScannerState} {c : Char} (hq : QuoteChar c)
    (hd : scanNextToken_dispatchContent p c = .ok t) :
    nativeRole t=.json ∧ LastTokenReal t.tokens := by
  rcases hq with rfl|rfl
  · unfold scanNextToken_dispatchContent at hd
    simp only [bind,Except.bind,pure,Except.pure] at hd
    simp at hd
    split at hd
    · cases hd
    · rename_i u hu
      obtain ⟨str,h⟩ := L4YAML.Proofs.StreamAccum.scanDoubleQuoted_tokens hu
      split at hd <;> simp at hd <;> subst t
      all_goals
        unfold nativeRole
        change ((lastRealTokenVal? u.tokens).map tokenRole).getD .mid = .json ∧ LastTokenReal u.tokens
        rw [h,lastRealTokenVal_push (by simp)]
        exact ⟨rfl,lastTokenReal_push (by simp)⟩
  · unfold scanNextToken_dispatchContent at hd
    simp only [bind,Except.bind,pure,Except.pure] at hd
    simp at hd
    split at hd
    · cases hd
    · rename_i u hu
      obtain ⟨str,h⟩ := L4YAML.Proofs.StreamAccum.scanSingleQuoted_tokens hu
      split at hd <;> simp at hd <;> subst t
      all_goals
        unfold nativeRole
        change ((lastRealTokenVal? u.tokens).map tokenRole).getD .mid = .json ∧ LastTokenReal u.tokens
        rw [h,lastRealTokenVal_push (by simp)]
        exact ⟨rfl,lastTokenReal_push (by simp)⟩

lemma quote_step {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (ht : OwnedUntil i s e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : QuoteChar c)
    (hn : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  have hh : c ≠ '#' := by rcases hq with rfl|rfl <;> decide
  obtain ⟨src⟩ := owned_source_step_until path ht hf hp hh
  have hne : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hh' := GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse)
      rfl (FlowEofLeaf.prefix_keys path).1
    simp [he,hf] at hh'
  obtain ⟨ha,hps,hy,hcan,hlex⟩ := GrammarSourceQuote.sig_quote src.fragment hne
    (prep_noncomment_stop hp src.corr hh) src.byte hq
  have hr := src.rest
  rw [←ha,←hps,hy] at hr
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hprep := (role_prepare_preserves hf (src.real hf) hp).trans (src.role.resolve_left hne)
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hz : p.peekAt? 0=p.peek? := rfl
  have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro _; rcases hq with rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
  have hdir : c ≠ '%' := by rcases hq with rfl|rfl <;> decide
  have hflow : scanNextToken_dispatchFlowIndicators p c=.ok none := by
    rcases hq with rfl|rfl <;> simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']
  have hblock : scanNextToken_dispatchBlockIndicators p c=.ok none := by
    rcases hq with rfl|rfl <;> simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure]
  have hd : scanNextToken_dispatchContent p c = .ok t := by
    have had := GrammarAlignedEntryPhase.adOf_flow_prep path hf hp
    rcases hq with rfl|rfl
    · simpa only [had] using GrammarTapeQuote.native_double_dispatch hp hn
    · simpa only [had] using GrammarTapeSingle.native_single_dispatch hp hn
  have hc : ScannerSurfCorr t src.finish := by
    cases hlex with
    | double h => exact (GrammarTapeQuote.dispatch_double_receipt h src.corr hpk hd).1
    | single h hs => exact (GrammarTapeSingle.dispatch_single_receipt h hs src.corr hpk hd).1
  have hnot : ¬ QuestionHead src.landing := by
    intro h
    have hx := Option.some.inj (src.byte.symm.trans h.1)
    rcases hq with rfl|rfl <;> cases hx
  obtain ⟨hout,hlast⟩ := quote_tokens hq hd
  exact (replay_owned_content_until path hf hp src.corr (passed_floor hf hp hn)
    src.role src.phaseSync src.align src.explicitAlign (src.real hf) (src.fresh hf)
    hr src.delta src.explicitDelta hm hdir hflow hblock hd hc rfl hout hlast (by decide) hnot).2

#print axioms quote_step
end L4YAML.Tests.Guards.ReturnQuote
