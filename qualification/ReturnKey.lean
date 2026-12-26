import ReturnPlain
import ReturnGuards
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
open L4YAML.Tests.Guards.GrammarOwnedContentUntil L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.ReturnPlain
namespace L4YAML.Tests.Guards.ReturnKey

lemma passed_marker {s p t : ScannerState} {c : Char}
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hz : p.col=0) : atDocumentBoundary p=false := by
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have h := inside_landing_guards s p hf
  have hfloor := ReturnQuote.passed_floor hf hp hn
  rw [hz] at hfloor
  have hneg : ¬ p.currentIndent ≥ 0 := by omega
  cases he : atDocumentBoundary p with
  | false => rfl
  | true =>
    simp [atDocumentBoundary] at he
    rcases he with he|he <;>
      simp [scanNextToken,bind,Except.bind,hp,h.dangling,h.flowIndent,
        scanNextToken_dispatchStructural,hf',hz,hneg,he] at hn

lemma replay_key_until {i : String} {s p : ScannerState} {c : Char} {q r : SurfPos} {e : SurfPos} {n : Nat}
    {u v : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r e s.flowStack.toList.reverse [] .yaml v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx) (hcan : Can true .starter u)
    (hg : SNsPlain n .flowKey q r) (hstop : FStop n .flowKey r)
    (hdoc : p.col=0 → atDocumentBoundary p=false) : ∃ t landed, Recipe s (some t) ∧ OwnedUntil i t e ∧ GStar SSWhite r landed ∧ ScannerSurfCorr t landed := by
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hder := flow_one_line_ok (Or.inr rfl) hg
  have hfirst := by cases hder with | mk _ _ he _ => exact first_dispatch hf' hc hpk he
  obtain ⟨hplain,_,_,_,_,_,_,_⟩ := hfirst
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hfa
  have hsource := hrole.resolve_left hn
  have hprep := (role_prepare_preserves hf hreal hp).trans hsource
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
  have hnotjson : nativeRole s ≠ .json := by
    rw [hsource]
    intro he; rw [he] at hcan; simp [Can] at hcan
  have hplainchar : c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ ',' ∧ c ≠ '%' := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals intro he; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hplain
  obtain ⟨hc1,hc2,hc3,hc4,hc5,hdir⟩ := hplainchar
  have hflow : scanNextToken_dispatchFlowIndicators p c=.ok none := by
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan',hc1,hc2,hc3,hc4,hc5]
  have hfollow : c='?' ∨ c=':' → ∃ x, p.peekAt? 1=some x ∧ (isBlankBool x || isFlowIndicatorBool x)=false := by
    intro h; rcases h with rfl|rfl
    all_goals
      cases he : p.peekAt? 1 with
      | none => simp [canStartPlainScalarBool,he] at hplain
      | some x =>
        refine ⟨x,rfl,?_⟩
        simp [canStartPlainScalarBool,he,hf',isBlankBool] at hplain ⊢
        exact hplain.1.1
  have hkey : c='?' → isKeyCandidate p=false := by
    intro he
    obtain ⟨x,hx,hnot⟩ := hfollow (.inl he)
    simpa [isKeyCandidate,hx,hf'] using hnot
  have hvalue : c=':' → isValueCandidate p=false := by
    intro he; subst c
    obtain ⟨x,hx,hnot⟩ := hfollow (.inr rfl)
    cases hcand : isValueCandidate p with
    | false => rfl
    | true => exact False.elim (hnotjson ((glued_candidate_iff path hf hreal hp hx hnot).mp hcand).1)
  have hblock : scanNextToken_dispatchBlockIndicators p c=.ok none := by
    by_cases hq : c='?'
    · subst c; simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hkey rfl,hf']
    · by_cases hc' : c=':'
      · subst c; simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hvalue rfl,hf']
      · simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hq,hc',hf']
  have hmark : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro he; have hh := hdoc he
    simp [atDocumentBoundary] at hh
    exact hh
  obtain ⟨t,landed,hw,hd,hcorr,hout,hreal'⟩ := native_flow_key_plain hf' hc hpk hg hstop hdoc
  have hQuestion : ¬ QuestionHead q := by
    intro hh
    have hhead := (peek_eq_head_of_corr hc).symm.trans hpk
    have he : c='?' := Option.some.inj (hhead.symm.trans hh.1)
    obtain ⟨x,hx,hnot⟩ := hfollow (.inl he)
    have hblank := hh.2
    rw [←peekAt_of_corr hc,hx] at hblank
    simp at hblank
    simp [hblank] at hnot
  obtain ⟨hr,ho⟩ := replay_owned_content_until path hf hp hc hfloor hrole hphase hAlign hExplicit hreal hfresh hrest hdelta hex hmark hdir hflow hblock hd hcorr (gstar_sswhite_skip hw) hout hreal' (by decide) hQuestion
  exact ⟨t,landed,hr,ho,hw,hcorr⟩

def Multi (i : String) (s p : ScannerState) (c : Char) (e : SurfPos) : Prop :=
  ∃ (src : UntilSourceStep i s p c e) (n : Nat),
    src.nextStack=s.flowStack.toList.reverse ∧ src.nextPhase=src.phase ∧
    src.after=.yaml ∧ Can true .starter src.before ∧
    SNsPlain n .flowIn src.landing src.finish ∧ FStop n .flowIn src.finish

lemma narrow {i : String} {s p t : ScannerState} {c : Char} (hb : BreakAt i s p t c) :
    (s.flowLevel=0 ∧ (c='[' ∨ c='{') ∧ ¬ ReturnEntry.Window i s) ∨
    ∃ e, s.inFlow=true ∧ OwnedUntil i s e ∧ Multi i s p c e ∧ ¬ Selected i s p c e := by
  rcases residual hb with h | ⟨e,hf,ht,⟨src,n,ctx,ha,hs,hy,hcan,hctx,hg,hstop⟩,hn⟩
  · exact .inl h
  rcases hctx with rfl|rfl
  · exact .inr ⟨e,hf,ht,⟨src,n,ha,hs,hy,hcan,hg,hstop⟩,hn⟩
  obtain ⟨path,hp,hr,hl,_⟩ := hb
  have rest := src.rest
  rw [ha,hs,hy] at rest
  obtain ⟨u,_,hu,hout,_⟩ := replay_key_until path hf hp src.corr
    (ReturnQuote.passed_floor hf hp hr) src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) rest src.delta src.explicitDelta hcan hg hstop (passed_marker hf hp hr)
  rw [hu.run] at hr
  cases hr
  exact (hl (.inr ⟨e,hout⟩)).elim

#print axioms narrow
end L4YAML.Tests.Guards.ReturnKey
