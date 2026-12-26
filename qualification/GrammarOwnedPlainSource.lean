import FlowPlainSourceAcceptance
import GrammarOwnedContent
import GrammarTrackedPlainAccept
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
open L4YAML.Tests.Guards.GrammarOwnedPlainAccept
namespace L4YAML.Tests.Guards.GrammarOwnedPlainSource
/-- Use the first character of the original grammar, not a successful
scanner dispatch, to select the correct native plain content arm. -/
lemma original_plain_dispatch {s : ScannerState} {q m : SurfPos} {c : Char} {n : Nat}
    (hf : s.inFlow=true) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hg : SNsPlain n .flowIn q m) :
    canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true ∧
    c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  change SNsPlainMultiLine n .flowIn q m at hg
  cases hg with
  | mk _ _ hfirst _ =>
    have hder := flow_one_line_ok (Or.inl rfl) hfirst
    cases hder with | mk _ _ he _ => exact first_dispatch hf hc hpk he

theorem native_flow_plain_positive {s : ScannerState} {q m : SurfPos} {n : Nat} {c : Char}
    (hf : s.inFlow=true) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hg : SNsPlain n .flowIn q m) (hstop : FStop n .flowIn m)
    (hn : 0<n) (hq : n≤q.col) (hfloor : (n : Int)>s.currentIndent) :
    ∃ t p, GStar SSWhite m p ∧ scanNextToken_dispatchContent s c=.ok t ∧
      ScannerSurfCorr t p ∧ nativeRole t=.yaml ∧ LastTokenReal t.tokens := by
  obtain ⟨hcan,ha,hb,ht,hpipe,hgt,hdq,hsq⟩ := original_plain_dispatch hf hc hpk hg
  obtain ⟨t,p,text,hscan,hcorr,hw,htoks⟩ :=
    L4YAML.Tests.Guards.FlowPlainSourceAcceptance.scan_plain_original_positive s hf hc hg hstop hn hq hfloor
  refine ⟨t,p,hw,?_,hcorr,role_after_push htoks (by simp),?_⟩
  · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,ha,hb,ht,hpipe,hgt,hdq,hsq,hcan,hscan]
  · rw [htoks]; exact lastTokenReal_push (by simp)

theorem replay_owned_plain_positive {i : String} {s p : ScannerState} {c : Char} {q r : SurfPos} {col n : Nat}
    {u v : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hnpos : 0<n) (hq : n≤q.col) (hi : (n : Int)>p.currentIndent)
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [] .yaml v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx) (hcan : Can true .starter u)
    (hg : SNsPlain n .flowIn q r) (hstop : FStop n .flowIn r)
    : ∃ t landed, Recipe s (some t) ∧ OwnedCut i t ∧ GStar SSWhite r landed ∧ ScannerSurfCorr t landed := by
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hcol := hc.col_eq
  have hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by omega
  have hdoc : p.col=0 → atDocumentBoundary p=false := by intro hz; omega
  have hfirst := original_plain_dispatch hf' hc hpk hg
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
  obtain ⟨t,landed,hw,hd,hcorr,hout,hreal'⟩ := native_flow_plain_positive hf' hc hpk hg hstop hnpos hq hi
  have hQuestion : ¬ QuestionHead q := by
    intro hh
    have hhead := (peek_eq_head_of_corr hc).symm.trans hpk
    have he : c='?' := Option.some.inj (hhead.symm.trans hh.1)
    obtain ⟨x,hx,hnot⟩ := hfollow (.inl he)
    have hblank := hh.2
    rw [←peekAt_of_corr hc,hx] at hblank
    simp at hblank
    simp [hblank] at hnot
  obtain ⟨hr,ho⟩ := replay_owned_content_borrowed path hf hp hc hfloor hrole hphase hAlign hExplicit hreal hfresh hrest hdelta hex hmark hdir hflow hblock hd hcorr (gstar_sswhite_skip hw) hout hreal' (by decide) hQuestion
  exact ⟨t,landed,hr,ho,hw,hcorr⟩

#print axioms native_flow_plain_positive
#print axioms replay_owned_plain_positive
end L4YAML.Tests.Guards.GrammarOwnedPlainSource
