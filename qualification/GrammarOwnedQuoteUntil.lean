import GrammarOwnedUntil
import GrammarSourceQuote
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedSpanCut L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarQuotedSiteSafety
open L4YAML.Tests.Guards.GrammarAcceptancePlan
namespace L4YAML.Tests.Guards.GrammarOwnedQuoteUntil

/-- Source selection in both block and flow, conditional only on being before the
current original document's significant endpoint. No independent Cursor twin. -/
theorem owned_source_step_before_end {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s e) (hbefore : skipSep (surf i s) ≠ skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hhash : c ≠ '#') :
    Nonempty (UntilSourceStep i s p c e) := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,hq,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hland : skipSep q=landing := by rw [hq,surf_of_corr (prefix_input path) hs,hskip,prep_noncomment_stop hp hcl hhash]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hstack : agrees s s.flowStack.toList.reverse := rfl
  have halen : s.flowStack.toList.reverse.length=s.flowLevel := (agreesSize hstack hsync).symm
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next hTape with ⟨_,_,_,hempty,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hfrag,hrest,hdelta,hex,_,hquiet,henotes,hown⟩
  · exact (hbefore (hq.symm.trans hempty)).elim
  · rw [hland,halen] at hdelta hex
    rw [hland] at hfrag hown
    have hreal' : s.inFlow=true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    exact ⟨⟨landing,r,k,x,y,v,ps,rs,live,ls,ex,es,ks,o,hcl,hhead,hrole.trans hrel,hphase,hAlign,hExplicit,hreal',hfresh,hfrag,hrest,hdelta,hex,hquiet,hown,henotes⟩⟩



/-- The original quote reading follows from the same source selection in all
contexts; the caller supplies the actual document cut and its nonexhaustion. -/
theorem selected_double_sites {i : String} {s p : ScannerState} {e : ScanError} {z : SurfPos}
    (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (src : UntilSourceStep i s p '"' z)
    (he : scanNextToken_dispatchContent (adOf p) '"'=.error e) :
    e.ctorIdx ≠ 2 ∧ e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 ∧ e.ctorIdx ≠ 23 := by
  have hl := sig_quote_all src.fragment src.byte (.inl rfl)
  cases hl with
  | double hq => exact six_sites (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr) (by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp) hq he

theorem owned_double_sites {i : String} {s p : ScannerState} {e : ScanError} {z : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s z)
    (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (he : scanNextToken_dispatchContent (adOf p) '"'=.error e) :
    e.ctorIdx ≠ 2 ∧ e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 ∧ e.ctorIdx ≠ 23 := by
  obtain ⟨src⟩ := owned_source_step_before_end path ht hbefore hp (by decide)
  exact selected_double_sites hp src he

#print axioms owned_source_step_before_end
#print axioms selected_double_sites
#print axioms owned_double_sites
end L4YAML.Tests.Guards.GrammarOwnedQuoteUntil
