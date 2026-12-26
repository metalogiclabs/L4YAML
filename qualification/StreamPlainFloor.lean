import StreamQuoteFloor
import GrammarOwnedPlainExact
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutRole L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutNativeCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (Piece piece_receipt)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarFlowLayout (Path Edge path_end path_suffix)
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarFlowCommon L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarDocumentEndCut L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept
open L4YAML.Tests.Guards.GrammarOwnedPlainSource
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteLex)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep colon_adjacency)
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.FlowPlainSuccessfulSpan
open L4YAML.Tests.Guards.GrammarBlockColonLine
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.GrammarLayoutScheduleNative L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarLayoutStreamRun
namespace L4YAML.Tests.Guards.StreamPlainFloor
theorem selected_plain {i : String} {s p : ScannerState} {b e f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hle : e.chars.length≤f.chars.length)
    {c : Char} (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hblock : scanNextToken_dispatchBlockIndicators p c=.ok none)
    (hc : canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true) :
    ∃ t, scanNextToken_dispatchContent p c=.ok t := by
  obtain ⟨_,hfloor⟩ := layout_prepared path hf h hp
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have hne := native_nonempty path hf
  have hlt := significant_progress hfrag hne
  have hfree := body_free path hdoc hpos hp hcorr halign hlt (Nat.le_trans hle (path_suffix (tape_path hrest)).length_le)
  have hmarker := boundary_false hcorr (forbidden_head hfree hlt)
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hstack : agrees p s.flowStack.toList.reverse := by
    unfold agrees; rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
  have hpr : nativeRole p=u := (role_prepare_preserves hf hreal hp).trans hrole
  have had := adOf_flow_prep path hf hp
  have hpk := preprocess_peek_eq s p c hp
  generalize hsrcstack : s.flowStack.toList.reverse=stack at hfrag hstack hne

  have ban : ∀ d : Char, q.chars.head?=some d →
      (∀ x y, canStartPlainScalarBool d x y=false) → False := by
    intro d he hbad
    have hx := Option.some.inj (hbyte.symm.trans he)
    subst c
    rw [hbad] at hc; contradiction
  cases hfrag with
  | seqOpen hl _ => exact (ban '[' (by cases hl; rfl) (by intros; rfl)).elim
  | seqClose hl _ => exact (ban ']' (by cases hl; rfl) (by intros; rfl)).elim
  | mapOpen hl _ => exact (ban '{' (by cases hl; rfl) (by intros; rfl)).elim
  | mapClose hl _ => exact (ban '}' (by cases hl; rfl) (by intros; rfl)).elim
  | neutral hr hn hsig =>
    have hm0 : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | comma hl => exact (ban ',' (by cases hl; rfl) (by intros; rfl)).elim
    | quotedSingle h _ _ => exact (ban '\'' (by cases h; cases ‹GLit '\'' q _›; rfl) (by intros; rfl)).elim
    | quotedDouble h _ => exact (ban '"' (by cases h; cases ‹GLit '"' q _›; rfl) (by intros; rfl)).elim
    | tag h _ => exact (ban '!' (by obtain ⟨_,_,rfl⟩ := tag_head h; rfl) (by intros; rfl)).elim
    | anchor h => exact (ban '&' (by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl) (by intros; rfl)).elim
    | alias h _ => exact (ban '*' (by obtain ⟨_,_,rfl⟩ := alias_head h; rfl) (by intros; rfl)).elim
    | question hl hb =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '?' from by cases hl; rfl))
      subst c
      have hblank := hb.resolve_left (by rw [hm0]; decide)
      have hru : u=.fresh := hn.resolve_left (by rw [hm0]; decide)
      have hreceipt := question_receipt hcorr hl hpf (hpr.trans hru) hblank hstack
      obtain ⟨_,hd,_⟩ := hreceipt
      rw [hd] at hblock; cases hblock
    | colon hl hfol =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hfol' := hfol.resolve_left (by rw [hm0]; decide)
      have hsel := ordinary_colon_candidate hcorr hl hpf hfol'.1
      have hv := native_flow_colon_ready hm path (by simp [ScannerState.inFlow] at hf; omega) hp (by rwa [had])
      rw [had] at hv
      have hreceipt := colon_receipt hcorr hl hpf hsel hv hstack
      obtain ⟨_,hd,_⟩ := hreceipt
      rw [hd] at hblock; cases hblock
    | gluedColon hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hsel := prefix_glued path hf hreal (hrole.trans hn.2) hp
      have hv := native_flow_colon_ready hm path (by simp [ScannerState.inFlow] at hf; omega) hp hsel
      rw [had] at hsel hv
      have hreceipt := colon_receipt hcorr hl hpf hsel hv hstack
      obtain ⟨_,hd,_⟩ := hreceipt
      rw [hd] at hblock; cases hblock
    | plain hlex hctx hg =>
      rename_i ctx
      have hinside : inside ctx=true := hctx.symm.trans hm0
      have hctx' : FlowCtx ctx := by cases ctx <;> simp_all [inside,FlowCtx]
      have hcan : Can true .starter u := by simpa [Need,hm0] using hn
      have hstop : FStop n ctx r := hg hinside

      rcases hctx' with rfl|rfl
      · have hflo : p.currentIndent<(n:Int) := by rwa [GrammarRootFlow.prep_flow_indent hf hp]
        obtain ⟨t,_,_,hd,_⟩ := GrammarOwnedPlainExact.native_flow_plain_exact hpf hcorr hpk hlex hstop hq hflo hfree
        exact ⟨t,hd⟩
      · obtain ⟨t,_,_,hd,_⟩ := native_flow_key_plain hpf hcorr hpk hlex hstop (fun _ => hmarker)
        exact ⟨t,hd⟩

theorem flow_plain {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hf : (adOf p).inFlow=true)
    (hb : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none)
    (hc : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) :
    ∃ t, scanNextToken_dispatchContent (adOf p) c=.ok t := by
  have hs : s.inFlow=true := by
    simpa [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp] using hf
  rw [adOf_flow_prep path hs hp] at hb hc ⊢
  cases (StreamFusion.joint hm path).layout with
  | boundary hb' _ _ => simp [ScannerState.inFlow,hb'.depth] at hs
  | body hd hpos _ hcur _ _ _ =>
    cases hcur with
    | block hb' _ _ => simp [ScannerState.inFlow,hb'.depth] at hs
    | key _ _ _ hb' _ _ _ _ => simp [ScannerState.inFlow,hb'.depth] at hs
    | flow _ _ lay ht => exact selected_plain hm path hs lay.1 hd hpos (schedule_suffix ht).length_le hp hb hc
    | keyFlow _ _ hl _ _ lay _ _ prog ht =>
      exact selected_plain hm path hs lay hd hpos (Nat.le_trans (Nat.le_trans (schedule_suffix ht).length_le
        (glit_suffix hl).length_le) (key_suffix prog).length_le) hp hb hc

#print axioms flow_plain
end L4YAML.Tests.Guards.StreamPlainFloor
