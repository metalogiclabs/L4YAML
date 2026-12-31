import GrammarContextTape
import GrammarContextColon
import GrammarTapeColonBlank
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.StructureProduction
open L4YAML.Tests.Guards.GrammarContextTape
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarTapeBracketCut (IsBracket)
namespace L4YAML.Tests.Guards.GrammarContextReplay

lemma erase_neutral {s m : SurfPos} (h : Neutral s m) :
    L4YAML.Tests.Guards.GrammarReceiptTape.Neutral s m := by
  cases h with
  | sep h => exact .sep h
  | inlineSep h => exact .inlineSep h
  | indent h => exact .indent h
  | comments h => exact .comments h
  | lineComment h => exact .lineComment h
  | docPrefix h => exact .docPrefix h
  | directive h => exact .directive h
  | docStart h => exact .docStart h
  | docEnd h => exact .docEnd h
  | emptyNode h => exact .emptyNode h
  | quotedSingle h k => exact .quotedSingle h k
  | quotedDouble h => exact .quotedDouble h
  | literal h k => exact .literal h k
  | folded h k => exact .folded h k
  | tag h k => exact .tag h k
  | anchor h => exact .anchor h
  | alias h => exact .alias h
  | dash h => exact .dash h
  | question h => exact .question h
  | colon h => exact .colon h
  | comma h => exact .comma h

lemma erase_fragment {s m a b} (h : Fragment s m a b) :
    L4YAML.Tests.Guards.GrammarReceiptTape.Fragment s m a b := by
  cases h with
  | neutral h => exact .neutral (erase_neutral h)
  | plain h _ => exact .neutral (.plain h)
  | seqOpen h => exact .seqOpen h
  | seqClose h => exact .seqClose h
  | mapOpen h => exact .mapOpen h
  | mapClose h => exact .mapClose h

lemma erase_tape {s m a b} (h : Tape s m a b) :
    L4YAML.Tests.Guards.GrammarReceiptTape.Tape s m a b := by
  induction h with
  | nil => exact .nil
  | atom h => exact .atom (erase_fragment h)
  | append _ _ h1 h2 => exact .append h1 h2

def TapeCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col, skipSep q = skipSep (surf i s) ∧ Tape q ⟨[], col⟩ s.flowStack.toList.reverse []

lemma cut_erase {i : String} {s : ScannerState} (h : TapeCut i s) :
    L4YAML.Tests.Guards.GrammarTapeEof.TapeCut i s := by
  obtain ⟨q,col,hq,ht⟩ := h
  exact ⟨q,col,hq,erase_tape ht⟩

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
lemma chain_tape {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced false s m := by
  induction h with
  | nil => exact fun _ _ => .nil
  | skip _ _ _ _ _ hc _ ih => exact join (one (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact join (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact join (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact join (anyDoc hd) ih

theorem tape_cut_seed {i : String} (h : ∃ ev, TraceOf i ev) : TapeCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := join (gstar (fun h => one (.lineComment h)) hmark) (chain_tape hch)
  refine ⟨behindMark i.toList,col,?_ ,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]
    exact hbal [] rfl

theorem tape_seek {s f q : SurfPos} {a b : List Bool} {c : Char}
    (h : Tape s f a b) (hc : IsBracket c) (hq : skipSep s = q) (hch : q.chars.head? = some c) :
    (a = b ∧ skipSep f = q) ∨ ∃ r k, Bracket c q r a k ∧ Tape r f k b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    rcases L4YAML.Tests.Guards.GrammarTapeBracketCut.fragment_seek (erase_fragment h) hc hq hch with hh | hb
    · exact .inl hh
    · exact .inr ⟨_,_,hb,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨hab,hm⟩ | ⟨r,k,hb,ht⟩
    · subst hab
      exact ih2 hm
    · exact .inr ⟨r,k,hb,.append ht hr⟩

theorem tape_cut_bracket_step {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hn : scanNextToken s = .ok (some t)) (hc : IsBracket c) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r =>
      simp at hhead
      subst x
      rcases hc with rfl | rfl | rfl | rfl <;> simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq, L4YAML.Tests.Guards.OwedHere.surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek ht hc hland hhead with ⟨_,hempty⟩ | ⟨r,k,hb,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · obtain ⟨hcr,hstack⟩ := replay_native_bracket hb hcl rfl hp hn
    have hi := prefix_input (.step path hn)
    have hs' := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcr
    exact ⟨r,col,by rw [hs'],hstack ▸ hrest⟩

#print axioms tape_cut_bracket_step
lemma tape_seek_double {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '"') :
    (a = b ∧ skipSep f = q) ∨ ∃ r n c, SCDoubleQuoted n c q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeQuote.fragment_seek_double (erase_fragment h) hq hch
    rcases hh with hq2 | ⟨n,c,hd⟩
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,n,c,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,n,c,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,n,c,hd,.append ht hr⟩

theorem replay_double_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col n c}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'"')))
    (hc : ScannerSurfCorr p q) (hder : SCDoubleQuoted n c q r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '"' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '"' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeQuote.dispatch_double_receipt hder hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_double_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'"')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '"' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_double ht hland hhead with ⟨_,he⟩ | ⟨r,n,c,hd,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_double_cut path hn hp hcl hd hrest (L4YAML.Tests.Guards.GrammarTapeQuote.native_double_dispatch hp hn)

#print axioms tape_cut_double_step
lemma tape_seek_anchor {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '&') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, SCNsAnchorProperty q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeAnchor.fragment_seek_anchor (erase_fragment h) hq hch
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem replay_anchor_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'&')))
    (hc : ScannerSurfCorr p q) (hder : SCNsAnchorProperty q r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '&' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '&' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '&' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeAnchor.dispatch_anchor_receipt hder hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_anchor_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'&')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '&' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_anchor ht hland hhead with ⟨_,he⟩ | ⟨r,hd,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_anchor_cut path hn hp hcl hd hrest (L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hn)

#print axioms tape_cut_anchor_step
lemma tape_seek_alias {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '*') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, SCNsAliasNode q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeAlias.fragment_seek_alias (erase_fragment h) hq hch
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem replay_alias_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hc : ScannerSurfCorr p q) (hder : SCNsAliasNode q r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '*' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '*' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '*' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeAlias.dispatch_alias_receipt hder hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_alias_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '*' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_alias ht hland hhead with ⟨_,he⟩ | ⟨r,hd,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_alias_cut path hn hp hcl hd hrest (L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hn)

#print axioms tape_cut_alias_step
lemma tape_seek_single {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '\'') :
    (a = b ∧ skipSep f = q) ∨ ∃ r n c, SCSingleQuoted n c q r ∧ NotQuote r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeSingle.fragment_seek_single (erase_fragment h) hq hch
    rcases hh with hq2 | ⟨n,c,hd,hs⟩
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,n,c,hd,hs,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,n,c,hd,hs,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,n,c,hd,hs,.append ht hr⟩

theorem replay_single_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col n c}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'\'')))
    (hc : ScannerSurfCorr p q) (hder : SCSingleQuoted n c q r) (hm : NotQuote r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '\'' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '\'' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeSingle.dispatch_single_receipt hder hm hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_single_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'\'')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_single ht hland hhead with ⟨_,he⟩ | ⟨r,n,c,hd,hs,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_single_cut path hn hp hcl hd hs hrest (L4YAML.Tests.Guards.GrammarTapeSingle.native_single_dispatch hp hn)

#print axioms tape_cut_single_step
lemma tape_seek_tag {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '!') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, SCNsTagProperty q r ∧ TagStop r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeTag.fragment_seek_tag (erase_fragment h) hq hch
    rcases hh with hq2 | ⟨hd,hs⟩
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,hs,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,hs,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,hs,.append ht hr⟩

theorem replay_tag_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'!')))
    (hc : ScannerSurfCorr p q) (hder : SCNsTagProperty q r) (hm : TagStop r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '!' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '!' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '!' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeTag.dispatch_tag_receipt hder hm hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_tag_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'!')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '!' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_tag ht hland hhead with ⟨_,he⟩ | ⟨r,hd,hs,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_tag_cut path hn hp hcl hd hs hrest (L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hn)

#print axioms tape_cut_tag_step
lemma tape_seek_comma {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some ',') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit ',' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeComma.fragment_seek_comma (erase_fragment h) hq hch
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem replay_comma_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,',')))
    (hc : ScannerSurfCorr p q) (hder : GLit ',' q r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchFlowIndicators (adOf p) ',' = .ok (some t)) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some ',' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ',' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := L4YAML.Tests.Guards.GrammarTapeComma.dispatch_comma_receipt hder hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

theorem tape_cut_comma_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,',')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ',' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_comma ht hland hhead with ⟨_,he⟩ | ⟨r,hd,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_comma_cut path hn hp hcl hd hrest (L4YAML.Tests.Guards.GrammarTapeComma.native_comma_dispatch hp hn)

#print axioms tape_cut_comma_step
lemma tape_seek_directive {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '%') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, SLDirective q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeDirective.fragment_seek_directive (erase_fragment h) hq hch
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem tape_cut_directive_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'%')))
    (hn : scanNextToken s = .ok (some t)) (hd : scanDirective p = .ok t) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '%' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_directive ht hland hhead with ⟨_,he⟩ | ⟨r,hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · obtain ⟨m,hcm,hend⟩ := L4YAML.Tests.Guards.GrammarTapeDirective.directive_receipt hder hcl hpk hd
    have hstack := (L4YAML.Proofs.ScannerFlowStack.scanDirective_preserves_flowStack p t hd).trans
      (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack s p '%' hp)
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hcm]; exact hend.symm,by rwa [hstack]⟩

#print axioms tape_cut_directive_step
lemma tape_seek_dash {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '-') (hblank : q.chars[1]?.all isBlankBool = true) :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit '-' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeDash.fragment_seek_dash (erase_fragment h) hq hch hblank
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem tape_cut_dash_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hn : scanNextToken s = .ok (some t))
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) '-' = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '-' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hc' : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
  have hpk' : (adOf p).peek? = some '-' := by unfold adOf; split <;> exact hpk
  obtain ⟨r,hl,hr,hblank⟩ := L4YAML.Tests.Guards.GrammarIndicatorReceipt.dash_native_receipt hc' hpk' hd
  rcases tape_seek_dash ht hland hhead hblank with ⟨_,he⟩ | ⟨r',hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · have eq := glit_det hl hder
    subst r'
    have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack (adOf p) '-' t hd
    have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hstack
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hr],by rwa [hstack]⟩

#print axioms tape_cut_dash_step
lemma tape_seek_question {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '?') (hblank : q.chars[1]?.all isBlankBool = true) :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit '?' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeQuestion.fragment_seek_question (erase_fragment h) hq hch hblank
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem tape_cut_question_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'?')))
    (hn : scanNextToken s = .ok (some t))
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) '?' = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '?' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hc' : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
  have hpk' : (adOf p).peek? = some '?' := by unfold adOf; split <;> exact hpk
  obtain ⟨r,hl,hr,hblank⟩ := L4YAML.Tests.Guards.GrammarIndicatorReceipt.question_native_receipt hc' hpk' hd
  rcases tape_seek_question ht hland hhead hblank with ⟨_,he⟩ | ⟨r',hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · have eq := glit_det hl hder
    subst r'
    have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack (adOf p) '?' t hd
    have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hstack
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hr],by rwa [hstack]⟩

#print axioms tape_cut_question_step
lemma tape_seek_colon_blank {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some ':') (hblank : q.chars[1]?.all isBlankBool = true) :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit ':' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := L4YAML.Tests.Guards.GrammarTapeColonBlank.fragment_seek_colon (erase_fragment h) hq hch hblank
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩

theorem tape_cut_colon_blank_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hn : scanNextToken s = .ok (some t))
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t))
    (hblank : ((adOf p).peekAt? 1).all isBlankBool = true) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ':' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hc' : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
  have hpk' : (adOf p).peek? = some ':' := by unfold adOf; split <;> exact hpk
  obtain ⟨r,hl,hr⟩ := L4YAML.Tests.Guards.GrammarColonReceipt.colon_native_receipt hc' hpk' hd
  rw [peekAt_of_corr hc' 1] at hblank
  rcases tape_seek_colon_blank ht hland hhead hblank with ⟨_,he⟩ | ⟨r',hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · have eq := glit_det hl hder
    subst r'
    have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack (adOf p) ':' t hd
    have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hstack
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hr],by rwa [hstack]⟩

#print axioms tape_cut_colon_blank_step
theorem tape_cut_colon_flow_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hn : scanNextToken s = .ok (some t))
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t))
    (hfollow : ((adOf p).peekAt? 1).any isFlowIndicatorBool = true)
    (hflow : (!s.flowStack.toList.reverse.isEmpty) = true) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ':' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hc' : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
  have hpk' : (adOf p).peek? = some ':' := by unfold adOf; split <;> exact hpk
  obtain ⟨r,hl,hr⟩ := L4YAML.Tests.Guards.GrammarColonReceipt.colon_native_receipt hc' hpk' hd
  rw [peekAt_of_corr hc' 1] at hfollow
  rcases L4YAML.Tests.Guards.GrammarContextColon.tape_seek_colon ht hland hhead hflow hfollow with ⟨_,he⟩ | ⟨r',hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · have eq := glit_det hl hder
    subst r'
    have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack (adOf p) ':' t hd
    have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hstack
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hr],by rwa [hstack]⟩

#print axioms tape_cut_colon_flow_step
theorem marker_tape {i : String} {s p t : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (h : scanNextToken s = .ok (some t))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hm : MarkerStep p t) : TapeCut i t := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨sq,hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hin : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (prefix_input path)
  have hfb := forbidden_of_boundary hcq (hm.imp And.left And.left)
  obtain ⟨pre,hpq,_⟩ := hcq.input_prefix
  rcases hm with ⟨hat,rfl⟩ | ⟨hat,hok⟩
  · have hfl := L4YAML.Tests.Guards.GrammarTapeMarker.start_marker_outside_flow h hpre hat
    have hz : (scanDocumentStart p).flowLevel = 0 := by
      simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
    obtain ⟨rest,hch,h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentStart_chars p sq hcq hat
    obtain ⟨f,hf,hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr,hde,hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod p sq hcq rest hch h0
    obtain ⟨cs,col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r,x,e,e',hq,hb,hc⟩ | ⟨r,x,e',hq,_⟩
    · obtain rfl : rest = r := by simpa using hq
      have ht := join (explicitBody hb) (chain_tape hc)
      refine ⟨⟨rest,3⟩,f.col,?_,?_⟩
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]
      · rw [L4YAML.Tests.Guards.GrammarTapeMarker.zero_stack (.step path h) hz]
        obtain ⟨cs,k⟩ := f
        simp only at hf
        subst cs
        exact ht [] rfl
    · simp at hq
  · have hfl := L4YAML.Proofs.StepFacts.marker_outside_flow h hpre hat
    have hz : t.flowLevel = 0 := by
      rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hok]
      simp [L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
    obtain ⟨rest,hch,h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentEnd_chars p sq hcq hat
    obtain ⟨f,hf,hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr,hde,hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p sq hcq rest hch h0 t hok
    obtain ⟨cs,col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r,x,e,e',hq,_⟩ | ⟨r,x,e',hq,hb,hc⟩
    · simp at hq
    · obtain rfl : rest = r := by simpa using hq
      have ht := join (one (.comments hb)) (chain_tape hc)
      refine ⟨⟨rest,3⟩,f.col,?_,?_⟩
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]
      · rw [L4YAML.Tests.Guards.GrammarTapeMarker.zero_stack (.step path h) hz]
        obtain ⟨cs,k⟩ := f
        simp only at hf
        subst cs
        exact ht [] rfl

#print axioms marker_tape
end L4YAML.Tests.Guards.GrammarContextReplay
