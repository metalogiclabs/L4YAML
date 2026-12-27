import GrammarNativePhaseStack
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape
open L4YAML.Tests.Guards.GrammarEntryPhaseGrammar
open L4YAML.Tests.Guards.GrammarEntryPhaseCut
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase

/-- A grammar suffix with its native key-phase stack aligned. This is the
strengthened cut, not an assumed successful step. -/
def PhaseCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col before after ps,
    skipSep q = skipSep (surf i s) ∧
    RoleRel s.flowStack.toList.reverse (nativeRole s) before ∧
    Tape q ⟨[],col⟩ s.flowStack.toList.reverse [] before after ps [false] ∧
    Sync s ps (activeMark s) ∧
    (s.flowStack.toList.reverse ≠ [] → LastTokenReal s.tokens)

lemma erase_cut {i : String} {s : ScannerState} (h : PhaseCut i s) :
    L4YAML.Tests.Guards.GrammarRoleCut.TapeCut i s := by
  obtain ⟨q,col,u,v,ps,hq,hr,ht,_,hl⟩ := h
  exact ⟨q,col,u,v,hq,hr,tape_erase ht,hl⟩

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
lemma chain_phase {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced false .quiet .any .any s m := by
  induction h with
  | nil => exact empty
  | skip _ _ _ _ _ hc _ ih => exact seq (oneSep (P:=.any) (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact seq (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact seq (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact seq (anyDoc hd) ih

theorem cut_seed {i : String} (h : Member i) : PhaseCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h.1
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := seq (gstar (fun h => oneSep (P:=.any) (.lineComment h)) hmark) (chain_phase hch)
  obtain ⟨after,q,hta,_,he⟩ := hbal [] rfl .mid trivial false [] trivial
  have he' : q = false := he
  subst q
  refine ⟨behindMark i.toList,col,.mid,after,[false],?_,?_,?_,?_,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · exact Or.inl (L4YAML.Tests.Guards.GrammarTapeNext.seed_stack i)
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; exact hta
  · exact Sync.zero (scanSeed_depth0 i).1
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; simp

lemma native_false_of_phase_fragment {s : ScannerState}
    {p q : Bool} {ps : List Bool} {act : Action}
    (hf : s.inFlow = true) (hm : Sync s (p::ps) (activeMark s))
    (hphase : PhaseAction true act p q) (ha : act = .colon ∨ act = .gluedColon) :
    activeMark s = false := by
  have he := flow_colon_phase rfl ha hphase
  have hs := hm.active hf
  simpa [he.1] using hs.symm

#print axioms cut_seed
#print axioms native_false_of_phase_fragment
end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)

def SourceColonFollower (r : SurfPos) : Prop :=
  r.chars[1]?.all (fun c => isBlankBool c || isFlowIndicatorBool c) = true

/-- The positioned phase fragment determines whether ':' is an indicator or
the start of a plain scalar. A real JSON predecessor or an ordinary
separator excludes the latter. -/
lemma colon_fragment {s m : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps rs)
    (hf : a ≠ []) (hc : s.chars.head? = some ':')
    (hselect : SourceColonFollower s ∨ u = .json)
    (hskip : skipSep s = s) :
    (∃ tail, ps = false::tail ∧ rs = true::tail ∧ a=b ∧ v=.mid ∧
      GLit ':' s m ∧ (OrdinaryColonFollow m.chars ∨ u=.json)) ∨
    (a=b ∧ ps=rs ∧ u=v ∧ skipSep s=skipSep m) := by
  have hm : (!a.isEmpty) = true := by cases a <;> simp_all
  cases h with
  | seqOpen h _ => cases h; simp at hc
  | seqClose h _ => cases h; simp at hc
  | mapOpen h _ => cases h; simp at hc
  | mapClose h _ => cases h; simp at hc
  | neutral h hn hp =>
    cases h with
    | sep h => cases hp; exact .inr ⟨rfl,rfl,rfl,sep_skip h⟩
    | inlineSep h => cases hp; exact .inr ⟨rfl,rfl,rfl,sepInLine_skip h⟩
    | indent h => cases hp; exact .inr ⟨rfl,rfl,rfl,sindent_skip h⟩
    | comments h => cases hp; exact .inr ⟨rfl,rfl,rfl,sslComments_skip h⟩
    | lineComment h => cases hp; exact .inr ⟨rfl,rfl,rfl,slComment_skip h⟩
    | emptyNode h => cases h; cases hp; exact .inr ⟨rfl,rfl,rfl,rfl⟩
    | docPrefix h => simp [Need,hm] at hn
    | directive h => simp [Need,hm] at hn
    | docStart h => simp [Need,hm] at hn
    | docEnd h => simp [Need,hm] at hn
    | literal h _ => simp [Need,hm] at hn
    | folded h _ => simp [Need,hm] at hn
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc
    | quotedSingle h _ _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | quotedDouble h _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | dash h => cases h; simp at hc
    | question h _ => cases h; simp at hc
    | comma h => cases h; simp at hc
    | plain h hctx _ =>
      rcases hselect with hs | hj
      · obtain ⟨_,hf',_⟩ := plain_steps h
        cases hf' with
        | nonIndicator ch rest col _ hi =>
          simp at hc; subst ch; exact (hi (by decide)).elim
        | dashSafe _ _ _ _ => simp at hc
        | questionSafe _ _ _ _ => simp at hc
        | colonSafe next rest col hs' =>
          simp [SourceColonFollower] at hs
          rcases hs with hblank | hflow
          · exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hblank (plainSafe_nsChar hs')).elim
          · have hc' : inside _ = true := hctx.symm.trans hm
            cases ‹YamlContext› <;> simp [inside] at hc'
            all_goals exact (hs'.2 ((isFlowIndicator_iff next).mp hflow)).elim
      · rw [hj] at hn
        simp [Need,Can,hm] at hn
    | colon h ho =>
      obtain ⟨hp1,hp2⟩ := flow_colon_phase hm (Or.inl rfl) hp
      refine .inl ⟨_,by rw [hp1],by rw [hp2],rfl,rfl,h,Or.inl ?_⟩
      exact ho.resolve_left (by simp [hm])
    | gluedColon h =>
      obtain ⟨hp1,hp2⟩ := flow_colon_phase hm (Or.inr rfl) hp
      exact .inl ⟨_,by rw [hp1],by rw [hp2],rfl,rfl,h,Or.inr hn.2⟩

#print axioms colon_fragment
end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase
lemma tape_seek_colon {s f landing : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps rs) (hf : a ≠ [])
    (hq : skipSep s = landing) (hc : landing.chars.head? = some ':')
    (hselect : SourceColonFollower landing ∨ u = .json) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=landing) ∨
    ∃ r tail, ps=false::tail ∧ GLit ':' landing r ∧
      (OrdinaryColonFollow r.chars ∨ u=.json) ∧ Tape r f a b .mid v (true::tail) rs := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,hq⟩
  | atom h =>
    rcases fragment_next h with ⟨hab,hps,hr,he⟩ | ⟨hskip,_⟩
    · exact .inl ⟨hab,hps,hr,he.symm.trans hq⟩
    · rw [hskip] at hq
      subst landing
      rcases colon_fragment h hf hc hselect hskip with ⟨tail,he1,he2,rfl,rfl,hl,ho⟩ | ⟨rfl,rfl,rfl,he⟩
      · exact .inr ⟨_,tail,he1,hl,ho,he2 ▸ Tape.nil⟩
      · exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,he.symm.trans hskip⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,tail,hps,hfcol,hfol,ht⟩
    · have hrole' := hrole.resolve_left hf
      rcases ih2 hf hskip (by rwa [←hrole']) with ⟨rfl,rfl,hrel',hf'⟩ | ⟨r,tail,hps,hfcol,hfol,ht⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hrel',hf'⟩
      · exact .inr ⟨r,tail,hps,hfcol,by rwa [hrole'],ht⟩
    · exact .inr ⟨r,tail,hps,hfcol,hfol,.append ht hr⟩

#print axioms tape_seek_colon
end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (flow_agrees)

lemma adOf_flow_prep {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) : adOf p = p := by
  have ha : s.allowDirectives = false := by
    cases he : s.allowDirectives
    · rfl
    · have hn := ((L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm he).1
      rw [hf] at hn
      cases hn
  have hpa := L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp
  simp [adOf,hpa,ha]

lemma colon_adjacency {p : ScannerState} (hc : isValueCandidate p = true) :
    scanNextToken_checkFlowAdjacency p ':' = .ok () := by
  simp [scanNextToken_checkFlowAdjacency,hc]
  split <;> simp_all

lemma colon_dispatch_value {p t : ScannerState}
    (hsel : isValueCandidate p = true)
    (hd : scanNextToken_dispatchBlockIndicators p ':' = .ok (some t)) :
    scanValue p = .ok t := by
  simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,hsel] at hd
  split at hd <;> simp_all

/-- Consume a grammar flow colon with a synchronized native entry phase.
No predecessor or glued-colon assumption remains. The only non-common
scanner guard is the sequence key's exact source-line witness. -/
theorem accept_phase_colon {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (ht : PhaseCut i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hselect : (p.peekAt? 1).all (fun c => isBlankBool c || isFlowIndicatorBool c) = true ∨ nativeRole s = .json)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hline : p.simpleKey.possible = true → p.isInFlowSequence = true →
      p.explicitKeyLine = none → p.simpleKey.pos.line = p.line ∧ p.col ≤ p.simpleKey.pos.col + 1024) :
    ∃ t, Recipe s (some t) ∧ PhaseCut i t := by
  obtain ⟨q,col,u,v,ps,hq,hrole,hTape,hphase,hreal⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ':' hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    have hh := flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    intro he
    simp [he,hf] at hh
  have hrole' := hrole.resolve_left hnonempty
  have hselect' : SourceColonFollower landing ∨ u = .json := by
    rcases hselect with he | he
    · exact .inl (by unfold SourceColonFollower; rwa [peekAt_of_corr hcl] at he)
    · exact .inr (hrole'.symm.trans he)
  rcases tape_seek_colon hTape hnonempty hland hhead hselect' with ⟨_,_,_,hempty⟩ | ⟨r,tail,hps,hpiece,hfol,hrest⟩
  · have hh := congrArg (fun a : SurfPos => a.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · subst ps
    have hmark : activeMark s = false := by
      have hh := hphase.active hf
      simpa using hh.symm
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have had := adOf_flow_prep path hf hp
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hfollow : OrdinaryColonFollow r.chars ∨ (LastTokenReal s.tokens ∧ nativeRole s = .json) := by
      rcases hfol with he | he
      · exact .inl he
      · exact .inr ⟨hreal hnonempty,hrole'.trans he⟩
    have hsel : isValueCandidate p = true := by
      rcases hfollow with he | ⟨hr,hj⟩
      · exact ordinary_colon_candidate hcl hpiece hpf he.1
      · have hh := prefix_glued path hf hr hj hp
        rwa [had] at hh
    have hv := (prepared_value_iff_one_line path hf hp hcl hpiece hfollow (hreal hnonempty) hmark).mpr hline
    obtain ⟨t,hd,hcorr,hstk,hnrole,hrreal⟩ := colon_receipt hcl hpiece hpf hsel hv hstack
    have hdp : p.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hmarker : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
      intro hz
      have hzero : p.peekAt? 0 = p.peek? := rfl
      simp [atDocumentStart,atDocumentEnd,hzero,hpk]
    have hstruct := inside_structural_none hpf hfloor hmarker (c:=':') (by decide)
    have hfa := flow_other_none (s:=p) (Or.inr rfl) (colon_adjacency hsel)
    have hrecipe : Recipe s (some t) :=
      .indicator hp (inside_landing_guards _ _ hf) hstruct
        (inside_content_guards _ hpf hdp) (by simpa [had] using hfa) (by simpa [had] using hd)
    have hpSync := prep_sync path hphase (fun _ => hreal hnonempty) hp
    have hslots := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hp (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path).akpi
    have hval := colon_dispatch_value hsel hd
    have htSync := flow_value_sync hpSync hpf (prepared_flow_clear_identity path hf hp) hslots hval
    refine ⟨t,hrecipe,r,col,.mid,v,true::tail,?_,Or.inr hnrole,?_,htSync,fun _ => hrreal⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]
    · rw [hstk]
      exact hrest

#print axioms accept_phase_colon
end L4YAML.Tests.Guards.GrammarAlignedEntryPhase
