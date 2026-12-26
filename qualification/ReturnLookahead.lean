import ReturnStop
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
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.ReturnFrontier
namespace L4YAML.Tests.Guards.ReturnLookahead

lemma replay_followed {i : String} {s p t : ScannerState} {out : Option ScannerState} {c : Char} {q r e : SurfPos} {n : Nat}
    {u v : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hstep : scanNextToken s=.ok (some t)) (hnext : scanNextToken t=.ok out)
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r e s.flowStack.toList.reverse [] .yaml v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx) (hcan : Can true .starter u)
    (hg : SNsPlain n .flowIn q r) (hstop : FStop n .flowIn r)
    : OwnedUntil i t e := by
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hfloor := ReturnQuote.passed_floor hf hp hstep
  have hdoc := ReturnKey.passed_marker hf hp hstep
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
  have hd : scanNextToken_dispatchContent p c=.ok t := by
    obtain ⟨p',c',hp',h⟩ := step_kind hstep
    rw [hp] at hp'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp'))
    have had := adOf_flow_prep path hf hp
    rcases h with ⟨he,_⟩|hm|⟨_,h⟩|⟨_,hi⟩|⟨_,_,h⟩
    · exact (hdir he).elim
    · by_cases hz : p.col=0
      · simp [MarkerStep,(hmark hz).1,(hmark hz).2] at hm
      · simp [MarkerStep,atDocumentStart,atDocumentEnd,hz] at hm
    · rw [had,hflow] at h; cases h
    · have h : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t) := hi.2
      rw [had,hblock] at h; cases h
    · have h' : scanNextToken_dispatchContent (adOf p) c=.ok t := h.2.2
      rwa [had] at h'
  obtain ⟨landed,hw,hcorr,hout,hreal'⟩ :=
    ReturnStop.span (.step path hstep) hf' hc hpk hdoc hg hstop hd hnext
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
  exact ho

lemma break_is_entry {i : String} {s p t : ScannerState} {c : Char} {out : Option ScannerState}
    (hb : BreakAt i s p t c) (hn : scanNextToken t=.ok out) :
    s.flowLevel=0 ∧ (c='[' ∨ c='{') ∧ ¬ ReturnEntry.Window i s := by
  rcases ReturnKey.narrow hb with h | ⟨e,hf,_,⟨src,n,ha,hs,hy,hcan,hg,hstop⟩,_⟩
  · exact h
  obtain ⟨path,hp,hr,hl,_⟩ := hb
  have rest := src.rest
  rw [ha,hs,hy] at rest
  have hu := replay_followed path hf hp src.corr hr hn src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) rest src.delta src.explicitDelta hcan hg hstop
  exact (hl (.inr ⟨e,hu⟩)).elim

def Openers : Prop := ∀ i, Member i → ∀ s p t c, ScanPrefix i s → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    (c='[' ∨ c='{') → ReturnEntry.Window i s

lemma active_if_next (h : Openers) {i : String} {s : ScannerState} {out : Option ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hn : scanNextToken s=.ok out) : Active i s := by
  induction path generalizing out with
  | seed => exact .inl (scanSeed_depth0 i).1
  | @step a t path hr ih =>
    have ha := ih hr
    obtain ⟨p,c,hp,_⟩ := step_kind hr
    apply Classical.byContradiction
    intro ht
    obtain ⟨hz,hc,hw⟩ := break_is_entry (classify path hp hr ha ht) hn
    exact hw (h i hm a p t c path hz hp hr hc)

lemma leaf33_of_openers (h : Openers) : IffGapCensus.ScansAt 33 := by
  apply GrammarDocumentEndCut.leaf33_from_document_cut
  intro i s hm path hn hz
  exact (active_if_next h hm path hn).resolve_left hz

#print axioms break_is_entry
#print axioms leaf33_of_openers
end L4YAML.Tests.Guards.ReturnLookahead
