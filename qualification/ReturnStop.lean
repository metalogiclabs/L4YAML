import ReturnFrontier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedCut (OwnedCut)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarTrackedCut
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.Acceptance L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept
open L4YAML.Tests.Guards.GrammarFlowGlued
open L4YAML.Tests.Guards.GrammarOwnedPlainAccept
open L4YAML.Tests.Guards.GrammarOwnedPlainSource
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarOwnedContentUntil
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarOwnedPlainExact
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Proofs.ScalarProduction
namespace L4YAML.Tests.Guards.ReturnStop

lemma accepted_adj {i : String} {s p u : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hn : scanNextToken s=.ok (some u)) :
    scanNextToken_checkFlowAdjacency p c = .ok () := by
  have ha : p.allowDirectives=false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s p c hp]
    cases he : s.allowDirectives with
    | false => rfl
    | true =>
      have hx := (L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm he
      simp [hf] at hx
  have hm : atDocumentStart p=false ∧ atDocumentEnd p=false := by
    by_cases hz : p.col=0
    · simpa [atDocumentBoundary] using ReturnKey.passed_marker hf hp hn hz
    · simp [atDocumentStart,atDocumentEnd,hz]
  obtain ⟨p',c',hp',h⟩ := step_kind hn
  rw [hp] at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp'))
  obtain ⟨out,hout⟩ : ∃ out, scanNextToken_dispatchFlowIndicators p c=.ok out := by
    rw [←adOf_flow_prep path hf hp]
    rcases h with ⟨_,_,_,hd⟩|hm'|⟨_,h⟩|⟨hb,_⟩|⟨hb,_⟩
    · simp [scanDirective,ha] at hd
    · simp [MarkerStep,hm.1,hm.2] at hm'
    · exact ⟨_,h⟩
    · exact ⟨_,hb.2⟩
    · exact ⟨_,hb.2⟩
  cases he : scanNextToken_checkFlowAdjacency p c with
  | ok a => cases a; rfl
  | error e => simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,he] at hout

lemma next_stop {i : String} {s : ScannerState} {out : Option ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hs : ScannerSurfCorr s q)
    (hr : LastTokenReal s.tokens) (hy : nativeRole s=.yaml)
    (hn : scanNextToken s=.ok out) : (skipSep q).chars=[] ∨ LitStop (skipSep q) := by
  cases out with
  | none =>
    have he := RefusalEndReceipt.exhausted_of_scan_none path hn
    unfold RefusalFlowEnd.Exhausted at he
    rw [surf_of_corr (prefix_input path) hs] at he
    exact .inl he
  | some u =>
    right
    obtain ⟨p,c,hp,_⟩ := step_kind hn
    obtain ⟨r,hc,he⟩ := land_skip hs hp
    have hhash : c ≠ '#' := by intro h; subst c; exact ReturnPlain.no_hash hp hn
    rw [he,prep_noncomment_stop hp hc hhash]
    have hp' : p.inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hpRole := (role_prepare_preserves hf hr hp).trans hy
    have hadj := accepted_adj path hf hp hn
    have hx : c=',' ∨ c=']' ∨ c='}' ∨ (c=':' ∧ isValueCandidate p=true) := by
      cases hl : lastRealTokenVal? p.tokens with
      | none => simp [nativeRole,hl] at hpRole
      | some t =>
        have ht := (tokenRole_complete t).mp (.inl ((role_from_last hl).symm.trans hpRole))
        simp [scanNextToken_checkFlowAdjacency,hp',hl,ht] at hadj
        grind
    have hhead := (peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq _ _ _ hp)
    obtain ⟨xs,k⟩ := r
    cases xs with
    | nil => simp at hhead
    | cons x xs =>
      simp at hhead; subst x
      simp only [LitStop]
      rcases hx with h|h|h|⟨rfl,hval⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      refine .inr (.inr (.inr ⟨rfl,?_⟩))
      cases xs with
      | nil => trivial
      | cons y ys =>
        have hpk : p.peekAt? 1=some y := by rw [peekAt_of_corr hc]; rfl
        cases hb : (isBlankBool y || isFlowIndicatorBool y) with
        | false =>
          have hh := ((glued_candidate_iff path hf hr hp hpk hb).mp hval).1
          rw [hy] at hh; cases hh
        | true =>
          simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,
            isLineFeedBool,isCarriageReturnBool] at hb
          simp only [ColonFollow]
          rw [isFlowIndicator_iff] at hb
          grind

lemma no_more {n : Nat} {c : YamlContext} (hc : FlowCtx c) {m z : SurfPos}
    (hcol : 1 ≤ m.col) (hs : PStep n c m z) (hf : (skipSep m).chars=[] ∨ LitStop (skipSep m)) (hhash : m.chars.head? ≠ some '#') : False := by
  -- the step's plain character sits exactly where the separator stops
  have key : ∀ {e z}, skipSep m = skipSep e → SNsPlainChar c e z → False := by
    intro e z he hch
    obtain ⟨p, rest, col, rfl, -, h1, h2, h3⟩ := plainChar_pos hch
    have hstop : SepStop ⟨p :: rest, col⟩ := ⟨h1, h2, h3⟩
    rw [he, skipSep_stop hstop] at hf
    rcases hf with hx|hl
    · cases hx
    cases hch with
    | safe _ _ _ hsafe hnc _ =>
      have hfi := plainSafe_flow hc hsafe
      simp only [LitStop] at hl
      rcases hl with rfl | rfl | rfl | ⟨rfl, -⟩
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hnc rfl
    | colonSafe _ next _ _ hsafe =>
      simp only [LitStop] at hl
      rcases hl with h | h | h | ⟨-, hcf⟩
      · simp at h
      · simp at h
      · simp at h
      · obtain ⟨hw, hb⟩ := nsChar_facts (plainSafe_nsChar hsafe)
        have hfi := plainSafe_flow hc hsafe
        simp only [ColonFollow] at hcf
        rcases hcf with h | h | h | h | h
        · exact hw (Or.inl h)
        · exact hw (Or.inr h)
        · exact hb (Or.inl h)
        · exact hb (Or.inr h)
        · exact hfi h
  cases hs with
  | entry he =>
    cases he with
    | mk => exact key (skipSep_ws.gstar_sswhite ‹GStar SSWhite m _›) ‹SNsPlainChar c _ _›
    | hash =>
      cases ‹GLit '#' m z›
      exact hhash rfl

  | line hw hb hl' hp hch =>
    exact key ((skipSep_ws.gstar_sswhite hw).trans ((skipSep_ws.sbbreak hb).trans
      ((skipSep_ws.gstar_slEmpty hl').trans (skipSep_ws.flowLinePrefix hp)))) hch

lemma span {i : String} {p t : ScannerState} {c : Char} {q r : SurfPos} {n : Nat}
    {out : Option ScannerState}
    (path : ScanPrefix i t) (hf : p.inFlow=true)
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some c)
    (hdoc : p.col=0 → atDocumentBoundary p=false)
    (hg : SNsPlain n .flowIn q r) (hstop : FStop n .flowIn r)
    (hd : scanNextToken_dispatchContent p c=.ok t)
    (hn : scanNextToken t=.ok out) :
    ∃ landed, GStar SSWhite r landed ∧ ScannerSurfCorr t landed ∧
      nativeRole t=.yaml ∧ LastTokenReal t.tokens := by
  obtain ⟨hcan,ha,hb,ht,hpipe,hgt,hdq,hsq⟩ := original_plain_dispatch hf hc hpk hg
  have hscan : scanPlainScalar p=.ok t := by
    cases he : scanPlainScalar p <;>
      simp [scanNextToken_dispatchContent,ha,hb,ht,hpipe,hgt,hdq,hsq,hcan,he] at hd
    rw [hd]
  have hft : t.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_preserves_flowLevel _ _ hscan]; exact hf
  obtain ⟨str,htoks⟩ := L4YAML.Proofs.StreamAccum.scanPlainScalar_tokens hscan
  have hy : nativeRole t=.yaml := role_after_push htoks (by simp)
  have hr : LastTokenReal t.tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
  obtain ⟨g,x,hgram,hw,hhash,hx⟩ := scanPlainScalar_to_multiLine_native p q hc hpk hcan hdoc hscan
  have hctx : ctxOfInFlow p.inFlow = .flowIn := by rw [hf]; rfl
  rw [hctx] at hgram
  have hrem := GrammarPlainSpan.plain_no_overshoot (Or.inl rfl) hg hstop
    (show SNsPlain 0 .flowIn q g from hgram)
  have hnext := next_stop path hft hx hr hy hn
  rw [←gstar_sswhite_skip hw] at hnext
  have hh : g.chars.head? ≠ some '#' := by
    cases hw with
    | nil => rw [←peek_eq_head_of_corr hx]; exact hhash rfl
    | cons _ _ _ h _ => cases h <;> simp
  cases hrem with
  | nil => exact ⟨x,hw,hx,hy,hr⟩
  | cons _ _ _ h _ => exact (no_more (.inl rfl) (plain_col (show SNsPlain 0 .flowIn _ _ from hgram)) h hnext hh).elim

#print axioms span
end L4YAML.Tests.Guards.ReturnStop
