import StreamQuotes
import StreamFusion
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote L4YAML.Tests.Guards.GrammarRenewalSingleQuote
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarDocumentEndCut

open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutEntry
open L4YAML.Tests.Guards.GrammarLayoutRoleNext L4YAML.Tests.Guards.GrammarFlowLayout 
open L4YAML.Tests.Guards.GrammarRenewalQuoteWindow (quote_progress)
namespace L4YAML.Tests.Guards.StreamQuoteFloor

inductive AtFloor (n : Nat) : Char → SurfPos → SurfPos → Prop where
  | single {ctx q r} : SCSingleQuoted n ctx q r → NotQuote r → AtFloor n '\'' q r
  | double {ctx q r} : SCDoubleQuoted n ctx q r → AtFloor n '"' q r

lemma AtFloor.lex {n : Nat} {c : Char} {q r : SurfPos} (h : AtFloor n c q r) : QuoteLex c q r := by
  cases h with
  | single h hn => exact .single h hn
  | double h => exact .double h

lemma single_key {n : Nat} {q r : SurfPos} (h : SCSingleQuoted n .blockKey q r) :
    SCSingleQuoted (q.col+1) .blockKey q r := by
  cases h with | mk _ _ _ hl ht hr => exact .mk _ _ _ _ _ _ hl ht hr

lemma double_key {n : Nat} {q r : SurfPos} (h : SCDoubleQuoted n .blockKey q r) :
    SCDoubleQuoted (q.col+1) .blockKey q r := by
  cases h with | mk _ _ _ hl ht hr => exact .mk _ _ _ _ _ _ hl ht hr

def NativeWindow (p : ScannerState) (c : Char) : Prop :=
  ∃ q z n, ScannerSurfCorr p q ∧ AtFloor n c q z ∧ SForbiddenFree q z ∧ p.currentIndent<(n:Int)

lemma scheduled_productive {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive A B m n q r) : Productive A B q r := by
  cases h with
  | ordinary h => exact .ordinary h.source
  | nodePlain ha hc hg hcom hf => exact .nodePlain ha hc hg hcom hf
  | literal ha hc hg he => exact .literal ha hc hg he
  | folded ha hc hg he => exact .folded ha hc hg he
  | dash _ hl hf => exact .dash hl hf
  | question _ hl hf => exact .question hl hf
  | explicitColon _ hl hf => exact .explicitColon hl hf
  | emptyColon _ hl hf => exact .emptyColon hl hf
  | implicitPair _ hk hc hp hl => exact .implicitPair hk hc hp hl

lemma implicit_quote {c : Char} {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hcolon : colonAt r=true) (hh : q.chars.head?=some c) (hc : QuoteChar c) :
    ∃ z, AtFloor (q.col+1) c q z ∧ r.chars.length≤z.chars.length := by
  cases h with
  | yamlKey _ _ _ hp _ =>
    rcases hc with rfl|rfl
    · exact (plain_not_double (n:=0) (ctx:=.blockKey) hp hh).elim
    · exact (plain_not_single (n:=0) (ctx:=.blockKey) hp hh).elim
  | jsonKey _ mid _ _ hn hs =>
    have hle := (gopt_suffix (fun _ _ => sSeparateInLine_suffix) hs).length_le
    have hsafe : SafeEnd mid := by
      obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hcolon
      exact safeOptInline hs (safeColon (.mk xs col))
    cases hn with
    | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; rcases hc with rfl|rfl <;> simp at hh
    | content _ _ _ _ _ hcontent =>
      cases hcontent with
      | plain _ _ _ _ hp =>
        rcases hc with rfl|rfl
        · exact (plain_not_double (n:=0) (ctx:=.blockKey) hp hh).elim
        · exact (plain_not_single (n:=0) (ctx:=.blockKey) hp hh).elim
      | flowSeq => rename_i h; rw [(seq_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
      | flowMap => rename_i h; rw [(map_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
      | singleQ _ _ _ _ h =>
        have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; exact ⟨mid,.single (single_key h) (safeSingle h hsafe),hle⟩
      | doubleQ _ _ _ _ h =>
        have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; exact ⟨mid,.double (double_key h),hle⟩
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht.1; rcases hc with rfl|rfl <;> simp at hh
      | anchorFirst _ _ _ _ _ ha _ => obtain ⟨_,_,rfl⟩ := anchor_head ha.1; rcases hc with rfl|rfl <;> simp at hh


lemma initial {i : String} {s p : ScannerState} {c : Char} {A : Warrant} {q : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hc : ScannerSurfCorr p q) : p.currentIndent<((q.col+1:Nat):Int) := by
  have hl := prepared_floor path hp (native_outside hb.depth hp)
  rw [adOf_preserves_indent,adOf_preserves_col,←hc.col_eq] at hl
  omega

lemma productive_window {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {b e q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (hb : AtBoundary i s A q) (hprod : SProductive A B m n q r) (hle : e.chars.length≤r.chars.length) :
    NativeWindow p c := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  have hstop := skipSep_stop (productive_sepStop (scheduled_productive hprod))
  have hcorr := prepared_corr path hp hb.aligned hstop hhash
  have hh := prepared_head path hp hb.aligned hstop hhash
  have hqa : q=skipSep (surf i s) := hstop.symm.trans hb.aligned
  have done : ∀ {z n}, AtFloor n c q z → e.chars.length≤z.chars.length → p.currentIndent<(n:Int) → NativeWindow p c :=
    fun h hlen hi => ⟨_,_,_,hcorr,h,body_free path hdoc hpos hp hcorr hqa (quote_progress h.lex) hlen,hi⟩
  have hi := initial path hp hb hcorr
  cases hprod with
  | nodePlain _ _ h _ _ =>
    rcases hc with rfl|rfl
    · exact (plain_not_double (ctx:=.flowOut) h hh).elim
    · exact (plain_not_single (ctx:=.flowOut) h hh).elim
  | literal _ _ h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | folded _ _ h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | dash _ h _ | question _ h _ | explicitColon _ h _ | emptyColon _ h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | implicitPair _ hk hcolon _ hl =>
    obtain ⟨z,hz,hle'⟩ := implicit_quote hk hcolon hh hc
    exact done hz (Nat.le_trans hle (Nat.le_trans (glit_suffix hl).length_le hle')) hi
  | ordinary h =>
    cases h with
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
    | simple h =>
      cases h with
      | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp at hh
      | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp at hh
      | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp at hh
      | singleQuote ho h hn _ =>
        have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; obtain ⟨o,ha,hcu,rfl⟩ := ho; exact done (.single h hn) hle (owned_prepared_floor hb ha hcu hcorr hp)
      | doubleQuote ho h _ =>
        have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; obtain ⟨o,ha,hcu,rfl⟩ := ho; exact done (.double h) hle (owned_prepared_floor hb ha hcu hcorr hp)

lemma key_window {i : String} {s p : ScannerState} {A : Warrant} {b e q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hle : e.chars.length≤r.chars.length) :
    NativeWindow p c := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hcorr := prepared_corr path hp hb.aligned hstop hhash
  have hh := prepared_head path hp hb.aligned hstop hhash
  have hqa : q=skipSep (surf i s) := hstop.symm.trans hb.aligned
  have done : ∀ {z n}, AtFloor n c q z → e.chars.length≤z.chars.length → p.currentIndent<(n:Int) → NativeWindow p c :=
    fun h hlen hi => ⟨_,_,_,hcorr,h,body_free path hdoc hpos hp hcorr hqa (quote_progress h.lex) hlen,hi⟩
  have hi := initial path hp hb hcorr
  cases hprod with
  | plain h _ =>
    rcases hc with rfl|rfl
    · exact (plain_not_double (n:=0) (ctx:=.blockKey) h hh).elim
    · exact (plain_not_single (n:=0) (ctx:=.blockKey) h hh).elim
  | ordinary h _ =>
    cases h with
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; rcases hc with rfl|rfl <;> contradiction
    | simple h =>
      cases h with
      | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp at hh
      | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp at hh
      | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp at hh
      | singleQuote ho h hn _ =>
        have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; subst_vars; exact done (.single (single_key h) hn) hle hi
      | doubleQuote ho h _ =>
        have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; subst_vars; exact done (.double (double_key h)) hle hi


lemma collection_window {i : String} {s p : ScannerState} {b e f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hf : s.inFlow=true) (h : NativeLayout i s f) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : QuoteChar c) (hle : e.chars.length≤f.chars.length) : NativeWindow p c := by
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hh,hrole,hreal,hfrag,hrest⟩ := src
  have hne := native_nonempty path hf
  have hlt := significant_progress hfrag hne
  have hfree := body_free path hdoc hpos hp hcorr halign hlt (Nat.le_trans hle (path_suffix (tape_path hrest)).length_le)
  refine ⟨q,r,n,hcorr,?_,hfree,by rwa [GrammarRootFlow.prep_flow_indent hf hp]⟩
  generalize s.flowStack.toList.reverse=stack at hfrag
  cases hfrag with
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ => cases hl; rcases hc with rfl|rfl <;> simp at hh
  | neutral hr hn0 hsig =>
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | question hl _ | colon hl _ | gluedColon hl | comma hl => cases hl; rcases hc with rfl|rfl <;> simp at hh
    | plain h hctx hg =>
      rename_i ctx
      rcases hc with rfl|rfl
      · exact (plain_not_double (ctx:=ctx) (n:=n) h hh).elim
      · exact (plain_not_single (ctx:=ctx) (n:=n) h hh).elim
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp at hh
    | quotedSingle h hn _ =>
      have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      have he := Option.some.inj (hh.symm.trans hhead)
      subst c; exact .single h hn
    | quotedDouble h _ =>
      have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      have he := Option.some.inj (hh.symm.trans hhead)
      subst c; exact .double h
lemma body_window {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c) :
    AtBoundary i s (RootEnv b) e ∨ NativeWindow p c := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,hrest⟩
    · exact .inl hd
    · exact .inr (productive_window path hdoc hpos hp hc hba hprod (schedule_suffix hrest).length_le)
  | flow ht _ hlay htail => exact .inr (collection_window path hdoc hpos (by have := collection_depth path ht; simp [ScannerState.inFlow]; omega) hlay.1 hp hc (schedule_suffix htail).length_le)
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_window path hdoc hpos hp hc hbc (.explicitColon (m:=none) (.inl rfl) hl hcolon) (schedule_suffix ht).length_le)
    · exact .inr (key_window path hdoc hpos hp hc hba hprod
        (Nat.le_trans (schedule_suffix ht).length_le (Nat.le_trans (glit_suffix hl).length_le (key_suffix hrest).length_le)))
  | keyFlow _ _ hl ht _ hlay _ _ hprog htail =>
    exact .inr (collection_window path hdoc hpos (by have := collection_depth path ht; simp [ScannerState.inFlow]; omega) hlay hp hc
        (Nat.le_trans (schedule_suffix htail).length_le (Nat.le_trans (glit_suffix hl).length_le (key_suffix hprog).length_le)))

lemma boundary_window {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q) :
    NativeWindow p c := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hhead := prepared_head path hp hb.aligned hs hhash
    rw [hend] at hhead; cases hhead
  | trivia hsub he _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hhead := prepared_head path hp hb.aligned (by rfl) hhash
    rcases hc with rfl|rfl <;> simp at hhead
  | start hm hblank _ _ =>
    cases hm
    have hhead := prepared_head path hp hb.aligned (by rfl) hhash
    rcases hc with rfl|rfl <;> simp at hhead
  | finish hm hblank _ _ =>
    cases hm
    have hhead := prepared_head path hp hb.aligned (by rfl) hhash
    rcases hc with rfl|rfl <;> simp at hhead
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_window path hdoc (initial_body hb.aligned) hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem native_window {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : QuoteChar c) : NativeWindow p c := by
  cases (StreamFusion.joint hm path).layout with
  | boundary hb ht he => exact boundary_window path hp hc ht he hb
  | body hd hpos _ hcur ht he hsub =>
    rcases body_window path hd hpos hcur hp hc with hb|hn
    · exact boundary_window path hp hc ht he ⟨hb.depth,hb.aligned,by simp,hsub⟩
    · exact hn

#print axioms native_window


theorem quotes {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (c='"' → ∀ e, scanDoubleQuoted (adOf p)=.error e → e.ctorIdx≠20) ∧
    (c='\'' → ∀ e, scanSingleQuoted (adOf p)=.error e → e.ctorIdx≠20) := by
  have hle : (adOf p).currentIndent ≤ ((adOf p).col:Int) := by
    cases hf : p.inFlow with
    | false => exact GrammarBlockOwnerNative.prepared_floor path hp hf
    | true =>
      rw [adOf_preserves_indent,adOf_preserves_col]
      exact Int.le_of_lt ((StreamFusion.joint hm path).floor hp hf)
  constructor
  · intro he e h h20
    obtain ⟨q,r,n,hcorr,hg,hfree,hn⟩ := native_window hm path hp (.inl he)
    subst c
    cases hg with
    | double hg =>
      have hq := hcorr.col_eq
      rw [adOf_preserves_indent,adOf_preserves_col] at hle
      have hx := StreamQuotes.double_bound (k:=min (q.col+1) n) (by omega) (by omega) (ad_corr hcorr) hg hfree e h
      unfold StreamQuotes.Errors at hx
      rw [adOf_preserves_indent] at hx
      omega
  · intro he e h h20
    obtain ⟨q,r,n,hcorr,hg,hfree,hn⟩ := native_window hm path hp (.inr he)
    subst c
    cases hg with
    | single hg hnot =>
      have hq := hcorr.col_eq
      rw [adOf_preserves_indent,adOf_preserves_col] at hle
      have hx := StreamQuotes.single_bound (k:=min (q.col+1) n) (by omega) (by omega) (ad_corr hcorr) hg hnot hfree e h
      unfold StreamQuotes.Errors at hx
      rw [adOf_preserves_indent] at hx
      omega

#print axioms quotes
end L4YAML.Tests.Guards.StreamQuoteFloor
