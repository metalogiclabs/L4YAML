import QuotedMarkerWalk
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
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
namespace L4YAML.Tests.Guards.GrammarRenewalQuoteWindow

def BoundedQuote (c : Char) (q r : SurfPos) : Prop :=
  ∃ z, QuoteLex c q z ∧ r.chars.length≤z.chars.length

def NativeWindow (p : ScannerState) (c : Char) : Prop :=
  ∃ q z, ScannerSurfCorr p q ∧ QuoteLex c q z ∧ SForbiddenFree q z

lemma quote_progress {c : Char} {q z : SurfPos} (h : QuoteLex c q z) : z.chars.length<q.chars.length := by
  cases h with
  | single h _ => exact sq_len h
  | double h => exact dq_len h

lemma ordinary_quote {c : Char} {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some c)
    (hc : QuoteChar c) : BoundedQuote c q r := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp at hh
    | singleQuote h hn _ =>
      have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      have he := Option.some.inj (hh.symm.trans hhead)
      subst c; exact ⟨r,.single h hn,Nat.le_refl _⟩
    | doubleQuote h _ =>
      have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      have he := Option.some.inj (hh.symm.trans hhead)
      subst c; exact ⟨r,.double h,Nat.le_refl _⟩
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> rcases hc with rfl|rfl <;> contradiction

lemma implicit_quote {c : Char} {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hcolon : colonAt r=true) (hh : q.chars.head?=some c) (hc : QuoteChar c) :
    BoundedQuote c q r := by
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
        subst c; exact ⟨mid,.single h (safeSingle h hsafe),hle⟩
      | doubleQ _ _ _ _ h =>
        have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
        have he := Option.some.inj (hh.symm.trans hhead)
        subst c; exact ⟨mid,.double h,hle⟩
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht.1; rcases hc with rfl|rfl <;> simp at hh
      | anchorFirst _ _ _ _ _ ha _ => obtain ⟨_,_,rfl⟩ := anchor_head ha.1; rcases hc with rfl|rfl <;> simp at hh

lemma productive_quote {c : Char} {A B : Warrant} {q r : SurfPos} (h : Productive A B q r)
    (hh : q.chars.head?=some c) (hc : QuoteChar c) : BoundedQuote c q r := by
  cases h with
  | ordinary h => exact ordinary_quote h hh hc
  | keyPlain h _ =>
    rcases hc with rfl|rfl
    · exact (plain_not_double (n:=0) (ctx:=.blockKey) h hh).elim
    · exact (plain_not_single (n:=0) (ctx:=.blockKey) h hh).elim
  | nodePlain _ _ h _ _ =>
    rcases hc with rfl|rfl
    · exact (plain_not_double (ctx:=.flowOut) h hh).elim
    · exact (plain_not_single (ctx:=.flowOut) h hh).elim
  | literal _ _ h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | folded _ _ h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; rcases hc with rfl|rfl <;> simp at hh
  | implicitPair hk hcolon _ hl =>
    obtain ⟨z,hz,hle⟩ := implicit_quote hk hcolon hh hc
    exact ⟨z,hz,Nat.le_trans (glit_suffix hl).length_le hle⟩

lemma productive_window {i : String} {s p : ScannerState} {A B : Warrant} {b e q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) (hle : e.chars.length≤r.chars.length) :
    NativeWindow p c := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  have hstop := skipSep_stop (productive_sepStop hprod)
  have hcorr := prepared_corr path hp hb.aligned hstop hhash
  obtain ⟨z,hq,hz⟩ := productive_quote hprod (prepared_head path hp hb.aligned hstop hhash) hc
  have hqa : q=skipSep (surf i s) := hstop.symm.trans hb.aligned
  exact ⟨q,z,hcorr,hq,body_free path hdoc hpos hp hcorr hqa (quote_progress hq) (Nat.le_trans hle hz)⟩

lemma floor_window {i : String} {s p : ScannerState} {b e m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (hle : e.chars.length≤r.chars.length) : NativeWindow p c := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> rcases hc with rfl|rfl <;> simp at hhead
  · have hdep := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp hhash
    have hlex := L4YAML.Tests.Guards.GrammarSourceQuote.sig_quote_all step.fragment step.byte hc
    obtain ⟨a,ha⟩ := corr_of_prefix path
    obtain ⟨land,hland,hskip⟩ := land_skip ha hp
    have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    have hq : step.landing=skipSep (surf i s) := by
      rw [surf_of_corr (prefix_input path) ha,hskip,prep_noncomment_stop hp hland hhash,
        ←surf_of_corr hip hland,surf_of_corr hip step.corr]
    have hlen := Nat.le_trans hle (Nat.le_trans (glit_suffix hl).length_le (tape_suffix step.rest).length_le)
    exact ⟨step.landing,_,step.corr,hlex,body_free path hdoc hpos hp step.corr hq (quote_progress hlex) hlen⟩

lemma collection_window {i : String} {s p : ScannerState} {b e r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (hle : e.chars.length≤r.chars.length) : NativeWindow p c := by
  cases h with
  | seq hl ht => exact floor_window path hdoc hpos (kind:=true) ht hl hp hc hle
  | map hl ht => exact floor_window path hdoc hpos (kind:=false) ht hl hp hc hle

lemma body_window {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c) :
    AtBoundary i s (RootEnv b) e ∨ NativeWindow p c := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,hrest⟩
    · exact .inl hd
    · exact .inr (productive_window path hdoc hpos hp hc hba (scheduled_productive hprod) (schedule_suffix hrest).length_le)
  | flow ht _ htail => exact .inr (collection_window path hdoc hpos ht hp hc (schedule_suffix htail).length_le)
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_window path hdoc hpos hp hc hbc (.explicitColon hl hcolon) (schedule_suffix ht).length_le)
    · exact .inr (productive_window path hdoc hpos hp hc hba (KeyProductive.source hprod)
        (Nat.le_trans (schedule_suffix ht).length_le (Nat.le_trans (glit_suffix hl).length_le (key_suffix hrest).length_le)))
  | keyFlow _ _ hl ht _ _ _ hprog htail =>
    exact .inr (collection_window path hdoc hpos ht hp hc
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
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_window path hp hc ht he hb
  | body hd hpos _ hcur ht he hsub =>
    rcases body_window path hd hpos hcur hp hc with hb|hn
    · exact boundary_window path hp hc ht he ⟨hb.depth,hb.aligned,by simp,hsub⟩
    · exact hn

#print axioms native_window
end L4YAML.Tests.Guards.GrammarRenewalQuoteWindow

