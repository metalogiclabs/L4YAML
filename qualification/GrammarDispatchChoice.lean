import GrammarLayoutPlainFloor
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor (RootEnv)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarDispatchChoice

/-- The grammar identifies the native dispatch arm without assuming that its
guards pass. A recognized structural or indicator branch can fail, but it
cannot fall through as an unknown byte. The residual content arm has an
actual lexical start witness. -/
inductive Choice (p : ScannerState) (c : Char) : Prop where
  | structural : scanNextToken_dispatchStructural p c ≠ .ok none → Choice p c
  | flow : scanNextToken_dispatchFlowIndicators (adOf p) c ≠ .ok none → Choice p c
  | block : scanNextToken_dispatchBlockIndicators (adOf p) c ≠ .ok none → Choice p c
  | content : (c='&' ∨ c='*' ∨ c='!' ∨ c='|' ∨ c='>' ∨ c='"' ∨ c='\'' ∨
      canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) → Choice p c

lemma flow_choice (p : ScannerState) {c : Char}
    (h : c='[' ∨ c=']' ∨ c='{' ∨ c='}' ∨ c=',') : Choice p c := by
  apply Choice.flow
  intro he
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    unfold scanNextToken_dispatchFlowIndicators at he <;>
    simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at he <;>
    repeat' split at he <;> simp_all [pure,Except.pure]
  all_goals
    by_cases hz : (adOf p).flowLevel=0
    · simp [hz] at he
    · simp [hz] at he
      first
      | (by_cases hb : (adOf p).flowStack.back?=some true
         · simp [hb] at he; cases hh : validateFlowClose (scanFlowSequenceEnd (adOf p)) <;> simp [hh] at he
         · simp [hb] at he)
      | (by_cases hb : (adOf p).flowStack.back?=some false
         · simp [hb] at he; cases hh : validateFlowClose (scanFlowMappingEnd (adOf p)) <;> simp [hh] at he
         · simp [hb] at he)
      | cases hh : scanFlowEntry (adOf p) <;> simp [hh] at he

lemma block_colon (p : ScannerState) (hv : isValueCandidate (adOf p)=true) : Choice p ':' := by
  apply Choice.block
  intro h
  unfold scanNextToken_dispatchBlockIndicators at h
  simp [hv,bind,Except.bind] at h
  cases hh : scanValue (adOf p) <;> simp_all [hh,bind,Except.bind,pure,Except.pure]

lemma block_dash (p : ScannerState) (hf : (adOf p).inFlow=false)
    (hd : isBlockEntryCandidate (adOf p)=true) : Choice p '-' := by
  apply Choice.block
  intro h
  unfold scanNextToken_dispatchBlockIndicators at h
  simp [hf,hd,bind,Except.bind] at h
  cases he : scanBlockEntry (adOf p) <;> simp_all [he,bind,Except.bind,pure,Except.pure]

lemma block_question (p : ScannerState) (hk : isKeyCandidate (adOf p)=true)
    (hp : flowKeyPredecessorOk (adOf p)=true) (hf : flowKeyFollowerOk (adOf p)=true) :
    Choice p '?' := by
  apply Choice.block
  intro h
  unfold scanNextToken_dispatchBlockIndicators at h
  simp [hk,hp,hf,bind,Except.bind] at h
  cases he : scanKey (adOf p) <;> simp_all [he,bind,Except.bind,pure,Except.pure]

lemma indicator_choice {p : ScannerState} {q r : SurfPos} {c : Char}
    (h : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hl : GLit c q r) (hb : blankHead r.chars=true) (hi : c='-' ∨ c='?' ∨ c=':') :
    Choice p c := by
  have hq : q.chars=c::r.chars := by cases hl; rfl
  obtain ⟨hd,hk,hv⟩ := block_candidate (ad_corr h) hq (ad_noflow hf)
  rcases hi with rfl|rfl|rfl
  · exact block_dash p (ad_noflow hf) (hd.trans hb)
  · have hpf := ad_noflow hf
    exact block_question p (hk.trans hb) (by simp [flowKeyPredecessorOk,hpf]) (by simp [flowKeyFollowerOk,hpf])
  · exact block_colon p (hv.trans hb)

lemma plain_first_can {p : ScannerState} {q r : SurfPos} {b : Bool} {c : Char}
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=b) (hh : q.chars.head?=some c)
    (hg : PlainFirstOk b q r) :
    canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true := by
  cases hg with
  | nonIndicator ch rest col hs hi =>
    simp at hh; subst c
    have hne : ¬(ch='-' ∨ ch='?' ∨ ch=':') := by rintro (rfl|rfl|rfl) <;> contradiction
    cases b <;> simp [isPlainSafeBool] at hs <;> simp [canStartPlainScalarBool,hne,hi,hf,hs]
  | indicator ch next rest col hi hs =>
    simp at hh; subst c
    have hpk : p.peekAt? 1=some next := by rw [peekAt_of_corr hc]; rfl
    simp only [canStartPlainScalarBool,hi,if_true,hpk,hf]
    cases b <;> simpa [isPlainSafeBool] using hs

lemma plain_choice {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hg : SNsPlain n ctx q r)
    (hh : q.chars.head?=some c) (hf : (adOf p).inFlow=inside ctx) : Choice p c := by
  obtain ⟨a,hfirst,_⟩ := plain_steps hg
  have hn : PlainFirstOk (inside ctx) q a := by
    cases ctx <;> first | exact block_first_ok (by rfl) hfirst | exact flow_first_ok (.inl rfl) hfirst | exact flow_first_ok (.inr rfl) hfirst
  exact .content (.inr (.inr (.inr (.inr (.inr (.inr (.inr (plain_first_can (ad_corr hc) hf hh hn))))))))

lemma key_choice {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : c≠'#') : Choice p c := by
  have hsrc := KeyProductive.source (A:=A) hprod
  have hs := skipSep_stop (productive_sepStop hsrc)
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | plain hg _ => exact plain_choice hcorr (n:=0) (ctx:=.blockKey) hg hh (ad_noflow hf)
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact .content (by simp)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact .content (by simp)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact .content (by simp)
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact flow_choice _ (by decide)
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact flow_choice _ (by decide)
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact .content (by simp)
    | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact .content (by simp)

lemma productive_choice {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (hc : c≠'#') : Choice p c := by
  have hs := skipSep_stop (productive_sepStop hprod.source)
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact .content (by simp)
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact .content (by simp)
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact .content (by simp)
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact flow_choice _ (by decide)
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact flow_choice _ (by decide)
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact .content (by simp)
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact .content (by simp)
  | nodePlain _ _ h _ _ _ _ => exact plain_choice hcorr (ctx:=.flowOut) h hh (ad_noflow hf)
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; exact .content (by simp)
  | dash _ _ hl hb _ =>
    have he : q.chars.head?=some '-' := by cases hl; rfl
    rw [he] at hh; cases hh; exact indicator_choice hcorr hf hl hb (.inl rfl)
  | question _ _ hl hb _ =>
    have he : q.chars.head?=some '?' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact indicator_choice hcorr hf hl (by cases hl; exact blankBool_head hb.2) (.inr (.inl rfl))
  | explicitColon _ _ hl hcol _ _ _ | emptyColon _ _ hl hcol _ _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact indicator_choice hcorr hf hl (colon_literal_blank hl hcol) (.inr (.inr rfl))
  | implicitPair _ _ hk hcol hplan hl _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have he := prepared_head path hp hbc.aligned hstop hc
      have hcorr := prepared_corr path hp hbc.aligned hstop hc
      cases hl
      simp at he; subst c
      exact indicator_choice hcorr hf (.mk _ _) (colon_literal_blank (.mk _ _) hcol) (.inr (.inr rfl))
    · exact key_choice path hp hba hkey hc



lemma flow_selected_choice {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : Choice p c := by
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have hne := native_nonempty path hf
  have had := adOf_flow_prep path hf hp
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hpr : nativeRole p=u := (role_prepare_preserves hf hreal hp).trans hrole
  generalize hstack : s.flowStack.toList.reverse=stack at hfrag hne
  cases hfrag with
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ =>
    cases hl; simp at hbyte; subst c; exact flow_choice _ (by decide)
  | neutral hr hn hsig =>
    have hm0 : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | plain h hctx hg => exact plain_choice hcorr h hbyte (by rw [had,hpf,←hctx,hm0])
    | comma hl => cases hl; simp at hbyte; subst c; exact flow_choice _ (by decide)
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; exact .content (by simp)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; exact .content (by simp)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; exact .content (by simp)
    | quotedSingle h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hbyte; subst c; exact .content (by simp)
    | quotedDouble h _ => cases h; cases ‹GLit '"' q _›; simp at hbyte; subst c; exact .content (by simp)
    | question hl hb =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '?' from by cases hl; rfl))
      subst c
      have hb' := hb.resolve_left (by rw [hm0]; decide)
      have hru : u=.fresh := hn.resolve_left (by rw [hm0]; decide)
      obtain ⟨hk,hfol⟩ := question_candidates hcorr hl hpf hb'
      have hpred := role_question_predecessor (hpr.trans hru)
      exact block_question p (by rwa [had]) (by rwa [had]) (by rwa [had])
    | colon hl hb =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hfol := hb.resolve_left (by rw [hm0]; decide)
      have hsel := ordinary_colon_candidate hcorr hl hpf hfol.1
      exact block_colon p (by rwa [had])
    | gluedColon hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      exact block_colon p (prefix_glued path hf hreal (hrole.trans hn.2) hp)

lemma body_next_choice {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#') :
    AtBoundary i s (RootEnv b) e ∨ Choice p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled hlin hb hphase hsrc henv.source with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,_,_⟩
    · exact .inl hd
    · exact .inr (productive_choice path hp hba hprod hc)
  | flow ht _ hl _ _ _ =>
    exact .inr (flow_selected_choice path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hl.1 hp)
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv _ _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop hc
      have hcorr := prepared_corr path hp hbc.aligned hstop hc
      have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hbc.depth]
      cases hl; simp at hh; subst c
      exact .inr (indicator_choice hcorr hf (.mk _ _) (colon_literal_blank (.mk _ _) hcolon) (.inr (.inr rfl)))
    · exact .inr (key_choice path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    exact .inr (flow_selected_choice path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hLayout hp)

lemma boundary_choice {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : c≠'#') : Choice p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs hc
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | directive hm hz _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm.trans hz
    simp at hh; subst c
    have hns : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hc']
    have hne : atDocumentEnd p=false := by simp [atDocumentEnd,peekAt_of_corr hc']
    apply Choice.structural
    intro he
    unfold scanNextToken_dispatchStructural at he
    simp [hf,hcol,hns,hne,bind,Except.bind,pure,Except.pure] at he
    cases hd : scanDirective p <;> simp [hd] at he
  | start hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm
    have hmark := marker_start_test hc' hblank
    exact .structural (by simp [scanNextToken_dispatchStructural,hf,hcol,hmark,pure,Except.pure])
  | finish hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm
    have hmark := marker_finish_test hc' hblank
    apply Choice.structural
    intro he
    unfold scanNextToken_dispatchStructural at he
    simp [hf,hcol,hmark,bind,Except.bind,pure,Except.pure] at he
    repeat' split at he <;> simp_all
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_next_choice path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

theorem member_nonhash_choice {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#') : Choice p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_choice path hp ht he hb hc
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_next_choice path hcur hp hc with hd|hn
    · exact boundary_choice path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc
    · exact hn

#print axioms member_nonhash_choice
end L4YAML.Tests.Guards.GrammarDispatchChoice
