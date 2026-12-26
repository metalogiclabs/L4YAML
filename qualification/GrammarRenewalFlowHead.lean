import GrammarRenewalBlockHead
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarRenewalFlowHead

/-- Every actual prepared closer of an original active flow collection
    has the exact native top kind from the protected source tape. The
    theorem applies before dispatch, including a refused dispatch. -/
lemma floor_close_kind {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hpos := floor_native_depth path h
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro he
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [he] at hsz; simp at hsz; omega
    have ht := agrees_top (stack:=[]) (floor_equal_stack h hne hend)
    have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;> exact ht
  · obtain ⟨q,u,v,ps,live,ex,ks,o,hq,_,ht,_,_,_,_,_⟩ := h
    obtain ⟨a,ha⟩ := corr_of_prefix path
    obtain ⟨landing,hcorr,hskip⟩ := land_skip ha hp
    have hland : skipSep q=landing := by
      rw [hq,surf_of_corr (prefix_input path) ha,hskip,prep_noncomment_stop hp hcorr hhash]
    have hhead := (peek_eq_head_of_corr hcorr).symm.trans (preprocess_peek_eq s p c hp)
    have hflow : FlowChar c := hc.elim (fun he => .inr (.inl he)) (fun he => .inr (.inr (.inr (.inl he))))
    rcases L4YAML.Tests.Guards.GrammarOwnedFlowSeek.seek ht hflow hland hhead with
      ⟨_,_,_,he,_,_⟩|⟨r',k',x,y,qs,ls,es,_,hpiece,_,_,_,_,_,_⟩
    · exact (hend (hq.symm.trans (hland.trans he.symm))).elim
    · generalize heq : s.flowStack.toList.reverse = stack at hpiece
      rcases hc with rfl|rfl
      · cases hpiece with | closeSeq hl _ =>
          exact agrees_top heq
      · cases hpiece with | closeMap hl _ =>
          exact agrees_top heq

lemma collection_close_kind {i : String} {s p : ScannerState} {r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  cases h with
  | seq hl ht => exact floor_close_kind (kind:=true) path ht hl hp hc
  | map hl ht => exact floor_close_kind (kind:=false) path ht hl hp hc

theorem correct_native_closer {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  cases stream_cursor hm path with
  | boundary hb _ _ => exact (hz hb.depth).elim
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact (hz hb.depth).elim
    | flow ht _ _ => exact collection_close_kind path ht hp hc
    | key _ _ _ hb _ _ _ _ => exact (hz hb.depth).elim
    | keyFlow _ _ _ ht _ _ _ _ _ => exact collection_close_kind path ht hp hc

#print axioms correct_native_closer
end L4YAML.Tests.Guards.GrammarRenewalFlowHead
