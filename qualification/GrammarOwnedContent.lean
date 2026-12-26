import GrammarOwnedQuestionAccept
import GrammarTrackedContent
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
namespace L4YAML.Tests.Guards.GrammarOwnedContent

/-- The lexical content arm need only supply its actual native dispatch,
exact endpoint and output role. Native active and parked origin/phase
preservation and all common flow guards are charged here once. -/
theorem replay_owned_content {i : String} {s p t : ScannerState} {c : Char} {q r : SurfPos} {col : Nat}
    {u v y : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [] y v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx)
    (hmark : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false)
    (hdir : c ≠ '%')
    (hflow : scanNextToken_dispatchFlowIndicators p c = .ok none)
    (hblock : scanNextToken_dispatchBlockIndicators p c = .ok none)
    (hd : scanNextToken_dispatchContent p c = .ok t)
    (hcorr : ScannerSurfCorr t r) (hout : nativeRole t=y) (hreal' : LastTokenReal t.tokens)
    (hnot : y ≠ .fresh) (hQuestion : ¬ QuestionHead q) : Recipe s (some t) ∧ OwnedCut i t := by
  have hf' : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hdp : p.directivesPresent=false := by
    rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact prefix_flow_no_directives path hf
  have had := adOf_flow_prep path hf hp
  have hstruct := inside_structural_none hf' hfloor hmark hdir
  have hrecipe : Recipe s (some t) := .content hp (inside_landing_guards _ _ hf) hstruct
    (inside_content_guards _ hf' hdp) (by simpa [had] using hflow) (by simpa [had] using hblock)
    (by simp [had,scanNextToken_checkAdjacentValue,hf']) (by simpa [had] using hd)
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hfa
  have hentry : u=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none := by
    intro hu
    exact hfresh ((hrole.resolve_left hn).trans hu)
  obtain ⟨active,ha⟩ := L4YAML.Tests.Guards.GrammarOriginAlignment.aligned_content hAlign hdelta hf hp hc hentry hd
  have hpsync := prep_sync path hphase (fun _ => hreal) hp
  have htsync := flow_content_sync hpsync hf' hd
  have hstk : t.flowStack = s.flowStack :=
    (L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hd).trans
      (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp)
  have heAligned := L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.aligned_content hExplicit hex hQuestion hf hp hd
  refine ⟨hrecipe,r,col,y,v,ps,nextLive,nextEx,ks,active,?_,Or.inr hout,?_,htsync,ha,heAligned,fun _ => hreal',?_⟩
  · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]
  · rwa [hstk]
  · intro _ he
    exact False.elim (hnot (hout.symm.trans he))

open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarQuoteAcceptance

/-- Double-quoted grammar keys have a real native recipe, not an assumed
successful step. This uses the original quote derivation and live key cut. -/
theorem replay_owned_double_key {i : String} {s p : ScannerState} {q r : SurfPos} {col n : Nat}
    {u v : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,'"'))) (hc : ScannerSurfCorr p q)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [] .json v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx)
    (hcan : Can true .starter u)
    (hg : SCDoubleQuoted n .flowKey q r) : ∃ t, Recipe s (some t) ∧ OwnedCut i t := by
  have hf' : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hs := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hs
    simp [he,hf] at hfa
  have hr := (role_prepare_preserves hf hreal hp).trans (hrole.resolve_left hn)
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hr]
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp
  have hz : p.peekAt? 0 = p.peek? := rfl
  have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro _; simp [atDocumentStart,atDocumentEnd,hz,hpk]
  have hflow : scanNextToken_dispatchFlowIndicators p '"' = .ok none := by
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']
  have hblock : scanNextToken_dispatchBlockIndicators p '"' = .ok none := by
    simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure]
  obtain ⟨t,hd,hcorr,hout,hreal'⟩ := native_dq_dispatch hc (dq_key_ok (.inl rfl) hg) (.inl hf')
  exact ⟨t,replay_owned_content path hf hp hc hfloor hrole hphase hAlign hExplicit hreal hfresh hrest hdelta hex hm (by decide) hflow hblock hd hcorr hout hreal' (by decide) (by intro h; have hhead := h.1; rw [(peek_eq_head_of_corr hc).symm.trans hpk] at hhead; contradiction)⟩

theorem replay_owned_single_key {i : String} {s p : ScannerState} {q r : SurfPos} {col n : Nat}
    {u v : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,'\''))) (hc : ScannerSurfCorr p q)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [] .json v ps [false] nextLive nextEx 0 true)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx)
    (hcan : Can true .starter u)
    (hg : SCSingleQuoted n .flowKey q r) (hnq : NotQuote r) : ∃ t, Recipe s (some t) ∧ OwnedCut i t := by
  have hf' : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hs := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hs
    simp [he,hf] at hfa
  have hr := (role_prepare_preserves hf hreal hp).trans (hrole.resolve_left hn)
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hr]
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
  have hz : p.peekAt? 0 = p.peek? := rfl
  have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro _; simp [atDocumentStart,atDocumentEnd,hz,hpk]
  have hflow : scanNextToken_dispatchFlowIndicators p '\'' = .ok none := by
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']
  have hblock : scanNextToken_dispatchBlockIndicators p '\'' = .ok none := by
    simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure]
  obtain ⟨t,hd,hcorr,hout,hreal'⟩ := native_sq_dispatch hc (sq_key_ok (.inl rfl) hg) hnq (.inl hf')
  exact ⟨t,replay_owned_content path hf hp hc hfloor hrole hphase hAlign hExplicit hreal hfresh hrest hdelta hex hm (by decide) hflow hblock hd hcorr hout hreal' (by decide) (by intro h; have hhead := h.1; rw [(peek_eq_head_of_corr hc).symm.trans hpk] at hhead; contradiction)⟩

#print axioms replay_owned_double_key
#print axioms replay_owned_single_key
#print axioms replay_owned_content
end L4YAML.Tests.Guards.GrammarOwnedContent
