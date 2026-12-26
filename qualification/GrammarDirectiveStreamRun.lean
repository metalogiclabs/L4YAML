import GrammarDirectiveStreamPlan
import GrammarRenewalStreamRun
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarDirectiveStreamPlan L4YAML.Tests.Guards.GrammarRenewalBodyRun
open L4YAML.Tests.Guards.GrammarRenewalStreamRun (start_ready finish_root)
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarDirectiveStreamRun

structure DStreamBoundary (i : String) (s : ScannerState) (ready allow : Bool) (q : SurfPos) : Prop where
  depth : s.flowLevel=0
  aligned : skipSep q=skipSep (surf i s)
  root : ready=true → NativeFloor s=0 ∧ s.simpleKeyAllowed=true
  suffix : q.chars <:+ (behindMark i.toList).chars
  authorized : allow=true → s.allowDirectives=true

inductive DStreamCursor (i : String) (s : ScannerState) : Prop where
  | boundary {ready allow q f} : DStreamBoundary i s ready allow q → DStreamPlan ready allow q f → f.chars=[] →
      DStreamCursor i s
  | body {b e f} : DocumentWindow i b e → InBody i s b →
      (s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) →
      RCursor i s b e → DStreamPlan false false e f → f.chars=[] →
      e.chars <:+ (behindMark i.toList).chars → DStreamCursor i s

lemma directive_allowed_next {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SLDirective q r) : t.allowDirectives=true := by
  obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
  subst d
  obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
  simp at hch; subst c
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hd := directive_step hp hs hpz
  exact (L4YAML.Proofs.DirectiveRuns.scanDirective_fields _ _ hd).2.2.trans
    (L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd)

lemma finish_allowed {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : t.allowDirectives=true := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_finish_test hcorr hb
    have hnot : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hcorr]
    have hstr : scanNextToken_dispatchStructural p '.'≠.ok none := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure]
      split <;> simp
    have hr := actual_structural hp hs hstr
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hd]
    
/-- Consume a source boundary or enter the real source body using only
    successful native transitions. A zero-width source operation consumes
    no native token, and the induction continues on the source tail. -/
theorem step_boundary {i : String} {s t : ScannerState} {ready allow : Bool} {q f : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hp : DStreamPlan ready allow q f) (hend : f.chars=[])
    (hb : DStreamBoundary i s ready allow q) : DStreamCursor i t := by
  induction hp with
  | @nil ready allow q =>
    have he : (skipSep (surf i s)).chars=[] := by
      rw [←hb.aligned]
      simp [skipSep, hend, skip]
    exact (exhausted_no_success path he hs).elim
  | trivia hsub he _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.authorized⟩
  | directive hm ht _ =>
    obtain ⟨hz,he⟩ := directive_receipt path hb.depth hs hb.aligned hm
    exact .boundary ⟨hz,he.symm,by simp,
      (slDirective_suffix hm).trans hb.suffix,fun _ => directive_allowed_next path hb.depth hs hb.aligned hm⟩ ht hend
  | start hm hblank ht _ =>
    obtain ⟨hz,he⟩ := start_receipt path hb.depth hs hb.aligned hm hblank
    have hw := document_root_grant path hb.depth hs hb.aligned hm hblank rfl
    have hfloor := (warrant_floor_at_custody hw (custody_start (.root _)) he.symm).1
    exact .boundary ⟨hz,he.symm,fun _ => ⟨hfloor,start_ready path hb.depth hs hb.aligned hm hblank⟩,(scDirectivesEnd_suffix hm).trans hb.suffix,by simp⟩ ht hend
  | finish hm hblank ht _ =>
    obtain ⟨hz,he⟩ := finish_receipt path hb.depth hs hb.aligned hm hblank
    exact .boundary ⟨hz,he.symm,fun _ => finish_root path hb.depth hs hb.aligned hm hblank,
      (scDocumentEnd_suffix hm).trans hb.suffix,fun _ => finish_allowed path hb.depth hs hb.aligned hm hblank⟩ ht hend
  | @body allow q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hpos := initial_body hb.aligned
    have hzero : s.inFlow=true → (skipSep (surf i s)).chars.length < q.chars.length := by
      simp [ScannerState.inFlow,hb.depth]
    have hsub := (schedule_suffix hlin).trans hb.suffix
    rcases step_scheduled_body path hdoc hpos hzero (RCursor.block (m:=none) hba (hb.root rfl).2 hlin) hs with hd|hcur
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,hsub,by simp⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hcur ht hend hsub
  | forget _ ih =>
    exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.authorized⟩

theorem stream_step {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) (h : DStreamCursor i s)
    (hs : scanNextToken s=.ok (some t)) : DStreamCursor i t := by
  cases h with
  | boundary hb hp he => exact step_boundary path hs hp he hb
  | body hdoc hpos hinside hcur ht he hsub =>
    rcases step_scheduled_body path hdoc hpos hinside hcur hs with hd|hnext
    · exact step_boundary path hs ht he ⟨hd.depth,hd.aligned,by simp,hsub,by simp⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hnext ht he hsub

lemma stream_seed {i : String} (hm : Member i) : DStreamCursor i (scanSeed i) := by
  obtain ⟨ev,hev⟩ := hm.1
  obtain ⟨col,hp⟩ := original_directive_stream hev
  have he : skipSep (behindMark i.toList)=skipSep (surf i (scanSeed i)) := by
    rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  have hw := seed_root_grant he
  have hf := (warrant_floor_at_custody hw (custody_start (.root _)) he).1
  have ha : (scanSeed i).simpleKeyAllowed=true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have had : (scanSeed i).allowDirectives=true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact .boundary ⟨(scanSeed_depth0 i).1,he,fun _ => ⟨hf,ha⟩,List.suffix_refl _,fun _ => had⟩ hp rfl

theorem stream_cursor {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : DStreamCursor i s := by
  induction path with
  | seed => exact stream_seed hm
  | step hpath hs ih => exact stream_step hpath ih hs

#print axioms stream_cursor
end L4YAML.Tests.Guards.GrammarDirectiveStreamRun
