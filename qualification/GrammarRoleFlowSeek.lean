import GrammarRoleFlowPlan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarRoleFlowSeek

def FlowChar (c : Char) : Prop := c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ','

inductive Piece : Char → SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | openSeq {s m stack before} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Piece '[' s m stack (true::stack) before .fresh
  | closeSeq {s m stack before} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Piece ']' s m (true::stack) stack before .json
  | openMap {s m stack before} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Piece '{' s m stack (false::stack) before .fresh
  | closeMap {s m stack before} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Piece '}' s m (false::stack) stack before .json
  | comma {s m stack before} : GLit ',' s m → (!stack.isEmpty) = true → before ≠ .fresh →
      Piece ',' s m stack stack before .fresh

lemma read_seek_flow {mode : Bool} {act : Action} {before : Role} {s m q : SurfPos} {c : Char}
    (h : Read mode s m act) (hn : Need mode before act) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) : (skipSep m = q ∧ (act = .trivia ∨ mode = false)) ∨ (c = ',' ∧ act = .comma ∧ GLit ',' q m) := by
  have he : (skipSep s).chars.head? = some c := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,Or.inl rfl⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,Or.inl rfl⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,Or.inl rfl⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,Or.inl rfl⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,Or.inl rfl⟩
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ⟨(gstar_slComment_skip h).symm.trans hq,Or.inr hn⟩
    | bom _ _ _ _ =>
      simp [skipSep,skip] at he
      exfalso
      subst c
      simp [FlowChar] at hc
  | emptyNode h => cases h; exact .inl ⟨hq,Or.inl rfl⟩
  | plain h _ _ =>
    have hstop := contentHead_sepStop (plain_contentHead h)
    rw [skipSep_stop hstop] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he
      subst ch
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
    | colonSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
    | questionSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
  | directive h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | docStart h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | docEnd h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | quotedSingle h _ _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | quotedDouble h _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | literal h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | folded h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | dash h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | question h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | colon h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | gluedColon h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | comma h =>
    have hstop : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [hstop] at hq; subst q
    have hh : c = ',' := by cases h; simp at hch; exact hch.symm
    exact .inr ⟨hh,rfl,h⟩

lemma fragment_seek {s m q : SurfPos} {a b : List Bool} {u v : Role} {c : Char}
    (h : Fragment s m a b u v) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) :
    (a = b ∧ RoleRel a u v ∧ skipSep m = q) ∨ Piece c q m a b u v := by
  cases h with
  | neutral h hn =>
    rcases read_seek_flow h hn hc hq hch with ⟨hs,hact⟩ | ⟨rfl,rfl,hl⟩
    · rcases hact with rfl | he
      · exact .inl ⟨rfl,Or.inr rfl,hs⟩
      · have hnil : a = [] := by cases a <;> simp_all
        exact .inl ⟨rfl,Or.inl hnil,hs⟩
    · exact .inr (.comma hl hn.1 hn.2)
  | seqOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openSeq (.mk _ _) hr)
  | seqClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeSeq (.mk _ _) ht)
  | mapOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openMap (.mk _ _) hr)
  | mapClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeMap (.mk _ _) ht)

theorem tape_seek {s f q : SurfPos} {a b : List Bool} {u v : Role} {c : Char}
    (h : Tape s f a b u v) (hc : FlowChar c) (hq : skipSep s = q) (hch : q.chars.head? = some c) :
    (a = b ∧ RoleRel a u v ∧ skipSep f = q) ∨
      ∃ r k x y, RoleRel a u x ∧ Piece c q r a k x y ∧ Tape r f k b y v := by
  induction h with
  | nil => exact .inl ⟨rfl,Or.inr rfl,hq⟩
  | atom h =>
    rcases fragment_seek h hc hq hch with h0 | hp
    · exact .inl h0
    · exact .inr ⟨_,_,_,_,Or.inr rfl,hp,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hrole,hskip⟩ | ⟨r,k,x,y,hrel,hp,ht⟩
    · rcases ih2 hskip with ⟨rfl,hr',hf⟩ | ⟨r,k,x,y,hr',hp,ht⟩
      · exact .inl ⟨rfl,hrole.trans hr',hf⟩
      · exact .inr ⟨r,k,x,y,hrole.trans hr',hp,ht⟩
    · exact .inr ⟨r,k,x,y,hrel,hp,.append ht hr⟩

lemma flow_agrees {s : ScannerState} {a : List Bool} (hs : agrees s a) (hf : FlowSync s) :
    s.inFlow = !a.isEmpty := by
  have hl := agreesSize hs hf
  unfold ScannerState.inFlow
  rw [hl]
  cases a <;> rfl

lemma starter_agrees {s : ScannerState} {a : List Bool} {u : Role}
    (hs : agrees s a) (hf : FlowSync s) (hr : RoleRel a (nativeRole s) u)
    (hc : Can (!a.isEmpty) .starter u) : Can s.inFlow .starter (nativeRole s) := by
  rw [flow_agrees hs hf]
  rcases hr with rfl | rfl
  · exact Or.inl rfl
  · exact hc

/-- Only the outermost close can need a further trailing-content check. -/
def OuterCloseGuard (s : ScannerState) (c : Char) : Prop :=
  (c = ']' → s.flowLevel = 1 → validateFlowClose (scanFlowSequenceEnd s) = .ok ()) ∧
  (c = '}' → s.flowLevel = 1 → validateFlowClose (scanFlowMappingEnd s) = .ok ())

theorem piece_receipt {s : ScannerState} {q r : SurfPos} {a b : List Bool}
    {u v : Role} {c : Char} (h : Piece c q r a b u v)
    (hc : ScannerSurfCorr s q) (hs : agrees s a) (hf : FlowSync s)
    (hr : RoleRel a (nativeRole s) u) :
    FlowReceipt s c r b v := by
  cases h with
  | openSeq hl hcan => exact open_seq hc hl hs (starter_agrees hs hf hr hcan)
  | openMap hl hcan => exact open_map hc hl hs (starter_agrees hs hf hr hcan)
  | closeSeq hl ht =>
    apply close_seq hc hl hs hf
    have hlev := agreesSize hs hf
    by_cases h1 : s.flowLevel = 1
    · have hnil : b = [] := by
        have := agreesSize hs hf
        cases b <;> simp_all
      exact validateFlowClose_from_trailing (scanFlowSequenceEnd_accepts s hc hl).1 (ht hnil)
    · have hpos : 0 < s.flowLevel := by simp_all
      have hnew := L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s hpos
      have hne : (scanFlowSequenceEnd s).flowLevel ≠ 0 := by omega
      simp [validateFlowClose,hne,pure,Except.pure]
  | closeMap hl ht =>
    apply close_map hc hl hs hf
    have hlev := agreesSize hs hf
    by_cases h1 : s.flowLevel = 1
    · have hnil : b = [] := by
        have := agreesSize hs hf
        cases b <;> simp_all
      exact validateFlowClose_from_trailing (scanFlowMappingEnd_accepts s hc hl).1 (ht hnil)
    · have hpos : 0 < s.flowLevel := by simp_all
      have hnew := L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s hpos
      have hne : (scanFlowMappingEnd s).flowLevel ≠ 0 := by omega
      simp [validateFlowClose,hne,pure,Except.pure]
  | comma hl hpos hn =>
    have hflow : s.inFlow = true := (flow_agrees hs hf).trans hpos
    have hrole : nativeRole s = u := by
      rcases hr with h | h
      · simp [h] at hpos
      · exact h
    exact comma hc hl hs hflow (hrole.symm ▸ hn)

theorem accept_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ TapeCut i t := by
  obtain ⟨q,col,u,v,hq,hrole,hTape,hreal⟩ := ht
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
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek hTape hf hland hhead with ⟨_,_,hempty⟩ | ⟨r,k,x,y,hrel,hpiece,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · have hcorr : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
    have hstack : agrees (adOf p) s.flowStack.toList.reverse := by
      unfold agrees
      have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
      rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hsyncp := FlowSync_preprocess s p c hp hsync
    have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsyncp
    have hrol : RoleRel s.flowStack.toList.reverse (nativeRole (adOf p)) x := by
      rcases hrole.trans hrel with hnil | hx
      · exact .inl hnil
      · by_cases hnil : s.flowStack.toList.reverse = []
        · exact .inl hnil
        · have hflow : s.inFlow = true := by
            have hh := flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
            rw [hh]
            cases hz : s.flowStack.toList.reverse <;> simp_all
          have hprep := role_prepare_preserves hflow (hreal hnil) hp
          have had : nativeRole (adOf p) = nativeRole p := by unfold adOf nativeRole; split <;> rfl
          exact .inr (had.trans (hprep.trans hx))
    exact consume_flow_receipt path hp hg hstruct hcontent
      (piece_receipt hpiece hcorr hstack hsyncad hrol) hrest

#print axioms accept_flow_cut
#print axioms tape_seek
end L4YAML.Tests.Guards.GrammarRoleFlowSeek
