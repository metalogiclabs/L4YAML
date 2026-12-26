import GrammarLicensedKeyExec
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarLicensedBodyCursor

lemma atom_suffix {A B : Warrant} {q r : SurfPos} (h : Atom A B q r) : r.chars <:+ q.chars := by
  cases h with
  | trivia hs _ => exact hs
  | release _ => exact List.suffix_refl _
  | ordinary ho => exact ordinary_suffix ho
  | keyPlain hg _ => exact snsPlainOneLine_suffix hg
  | nodePlain _ _ hg _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ => exact sclFolded_suffix hg
  | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => exact glit_suffix hl
  | implicitPair hk _ _ hl => exact (glit_suffix hl).trans (implicit_key_line hk).suffix

lemma linear_suffix {A B : Warrant} {q r : SurfPos} (h : Linear A B q r) : r.chars <:+ q.chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons h1 _ ih => exact ih.trans (atom_suffix h1)

lemma key_suffix {q r : SurfPos} (h : KeyProgram q r) : r.chars <:+ q.chars := (key_program_line h).suffix

lemma skip_same_length (q : SurfPos) (h : (skipSep q).chars.length=q.chars.length) : skipSep q=q := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => rfl
  | cons c rest =>
    by_cases hw : c=' ' ∨ c='\t'
    · have hs := (skip_suffix false rest (col+1)).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw] at h; omega
    by_cases hb : c='\n' ∨ c='\r'
    · have hs := (skip_suffix false rest 0).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw,hb] at h; omega
    by_cases hc : c='#'
    · have hs := (skip_suffix true rest (col+1)).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw,hb,hc] at h; omega
    · simp [skipSep,skip,hw,hb,hc]

def InBody (i : String) (s : ScannerState) (b : SurfPos) : Prop :=
  skipSep (surf i s)=b ∨ (skipSep (surf i s)).chars.length<b.chars.length

lemma initial_body {i : String} {s : ScannerState} {b : SurfPos}
    (h : skipSep b=skipSep (surf i s)) : InBody i s b := by
  have hle := (skip_suffix false b.chars b.col).length_le
  change (skipSep b).chars.length≤b.chars.length at hle
  by_cases he : (skipSep b).chars.length=b.chars.length
  · exact .inl (h.symm.trans (skip_same_length b he))
  · right; rw [←h]; omega

lemma advance_body {i : String} {s t : ScannerState} {b : SurfPos}
    (path : ScanPrefix i s) (h : InBody i s b) (hs : scanNextToken s=.ok (some t)) :
    InBody i t b := by
  have hlt := (native_success_advance path hs).2
  rcases h with he|he
  · rw [he] at hlt; exact .inr hlt
  · exact .inr (by omega)

lemma body_free {i : String} {s p : ScannerState} {b e q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (h : InBody i s b)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hq : q=skipSep (surf i s)) (hprogress : r.chars.length<q.chars.length)
    (hend : e.chars.length≤r.chars.length) : SForbiddenFree q r := by
  unfold InBody at h
  rw [←hq] at h
  rcases h with rfl|hlt
  · have hfree : SForbiddenFree q e := by obtain ⟨_,hd⟩ := hdoc.body; cases hd; assumption
    exact L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree hend
  · have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    exact native_inside_free hdoc hip hc hlt hprogress hend

abbrev RootEnv (b : SurfPos) : Warrant := fun o => o=.root b

/-- The four actual body states: at a block boundary, inside a protected
    value collection, at a licensed implicit-key boundary, or inside a
    protected key collection with its original parked native origin. -/
inductive Cursor (i : String) (s : ScannerState) (b e : SurfPos) : Prop where
  | block {A q} : AtBoundary i s A q → Linear A (RootEnv b) q e → Cursor i s b e
  | flow {A r} : CollectionCut i s r → NativeEnv i s A → Linear A (RootEnv b) r e → Cursor i s b e
  | key {A key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram q colon → Linear (add A (.implicitValue key colon)) (RootEnv b) after e → Cursor i s b e
  | keyFlow {A key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → Parked s 0 key →
      LineSpan key r → KeyProgram r colon → Linear (add A (.implicitValue key colon)) (RootEnv b) after e → Cursor i s b e

structure BodyState (i : String) (s : ScannerState) (b e : SurfPos) : Prop where
  doc : DocumentWindow i b e
  pos : InBody i s b
  cursor : Cursor i s b e

/-- Only genuine source entry readiness and direct-colon effective-key
    readiness remain external to the executable proof, and only at the
    corresponding original productive source operations. -/
structure EntryPolicy : Prop where
  fresh : ∀ i s b e A key colon after ev, ScanPrefix i s → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A key → TImplicitKey key colon ev → colonAt colon=true → GLit ':' colon after →
    Linear (add A (.implicitValue key colon)) (RootEnv b) after e → FreshAt s key
  direct : ∀ i s b e A q r p, ScanPrefix i s → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A q → GLit ':' q r → colonAt q=true →
    scanNextToken_preprocess s=.ok (some (p,':')) → ScannerSurfCorr p q →
    ((Linear (add A (.explicitValue q)) (RootEnv b) r e) ∨ (Linear (add A (.emptyValue q)) (RootEnv b) r e)) →
      ((scanValueClearKey (adOf p)).simpleKey.possible=true →
        (scanValueClearKey (adOf p)).simpleKey.pos.col=(scanValueClearKey (adOf p)).col)

open L4YAML.Tests.Guards.GrammarOuterTrailing

lemma ordinary_cases {q r : SurfPos} (h : Ordinary q r) : SimpleOrdinary q r ∨ FlowOrdinary q r := by
  cases h with
  | tag h hs => exact .inl (.tag h hs)
  | anchor h => exact .inl (.anchor h)
  | alias h hs => exact .inl (.alias h hs)
  | singleQuote h hs ht => exact .inl (.singleQuote h hs ht)
  | doubleQuote h ht => exact .inl (.doubleQuote h ht)
  | flowSeq h h1 h2 h3 => exact .inr (.seq h h1 h2 h3)
  | flowMap h h1 h2 h3 => exact .inr (.map h h1 h2 h3)

lemma KeyProductive.source {q r : SurfPos} {A : Warrant} (h : KeyProductive q r) : Productive A A q r := by
  cases h with
  | ordinary ho _ _ => exact .ordinary ho
  | plain hg hf => exact .keyPlain hg hf

lemma key_start_stop {key colon : SurfPos} {ev : List Event} (h : TImplicitKey key colon ev) :
    skipSep key=key := skipSep_stop (nsP_sepStop ((key_head h).mono (fun _ _ => flowP_ns)))

lemma boundary_same_skip {i : String} {s : ScannerState} {A B : Warrant} {q r : SurfPos}
    (h : AtBoundary i s A q) (h' : AtBoundary i s B r) : skipSep q=skipSep r :=
  h.aligned.trans h'.aligned.symm

/-- Every actual successful step of the original implicit-key subprogram,
    including its own colon, preserves the original body cursor. Initial
    entry readiness is explicit in KeyMode; thereafter all origin facts
    are transported by actual native transitions. -/
theorem step_key_boundary {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon) (htail : Linear (add A (.implicitValue key colon)) (RootEnv b) after e)
    (hs : scanNextToken s=.ok (some t)) : Cursor i t b e := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have htaille := (linear_suffix htail).length_le
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact .block (run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk) htail
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    cases hprod with
    | ordinary ho hsp _ =>
      rcases ordinary_cases ho with ho|ho
      · obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp ho hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail
      · obtain ⟨hcut,henv,hpark⟩ := enter_key_collection path hba hmode hlin ho hs
        exact .keyFlow hk hc hl hcut henv hpark (hlin.trans hsp) hrest htail
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      exact .key hk hc hl ha (.held hh) (hlin.trans (plain_one hg)) hrest htail

-- An inside-flow source state has strictly advanced within the document.
lemma advance_body_inside {i : String} {s t : ScannerState} {b : SurfPos}
    (path : ScanPrefix i s) (h : InBody i s b) (hs : scanNextToken s=.ok (some t)) :
    (skipSep (surf i t)).chars.length<b.chars.length := by
  have hlt := (native_success_advance path hs).2
  rcases h with he|he
  · rw [he] at hlt; exact hlt
  · omega

/-- Source-driven actual block step for any productive operation. The
    only entry-side hypotheses are supplied through EntryPolicy. -/
theorem step_productive {i : String} {s t : ScannerState} {b e : SurfPos} {A B : Warrant}
    {q r : SurfPos} (policy : EntryPolicy) (path : ScanPrefix i s)
    (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) (htail : Linear B (RootEnv b) r e)
    (hs : scanNextToken s=.ok (some t)) : Cursor i t b e := by
  have hend := (linear_suffix htail).length_le
  cases hprod with
  | ordinary ho =>
    rcases ordinary_cases ho with ho|ho
    · exact .block (run_simple_ordinary path hb ho hs) htail
    · obtain ⟨hcut,henv⟩ := enter_collection path hb ho hs
      exact .flow hcut henv htail
  | keyPlain hg hf =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.keyPlain hg hf) hs
    have hq := (skipSep_stop (plain_one_sepStop hg)).symm.trans hb.aligned
    have hfree := body_free path hdoc hpos hp hcorr hq (plain_one_strict hg) hend
    exact .block (run_actual_key_plain path hb hg hf hfree hs) htail
  | nodePlain ha hc hg hcomment hfollow =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.nodePlain ha hc hg hcomment hfollow) hs
    have hq := (skipSep_stop (plain_multi_sepStop hg)).symm.trans hb.aligned
    have hfree := body_free path hdoc hpos hp hcorr hq (plain_multi_strict hg) hend
    exact .block (run_actual_node_plain path hb ha hc hg hcomment hfollow hfree hs) htail
  | literal ha hc hg hsrc => exact .block (run_actual_literal path hb ha hc hg hsrc hs) htail
  | folded ha hc hg hsrc => exact .block (run_actual_folded path hb ha hc hg hsrc hs) htail
  | dash hl hblank => exact .block (run_actual_dash path hb hl hblank hs) htail
  | question hl hf => exact .block (run_actual_question path hb hl hf hs) htail
  | explicitColon hl hf =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := policy.direct _ _ _ _ _ _ _ _ path hdoc hpos hb hl hf hp hcorr (.inl htail)
    exact .block (run_effective_direct_colon path hb hp hs hcorr hl hd hready).1 htail
  | emptyColon hl hf =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := policy.direct _ _ _ _ _ _ _ _ path hdoc hpos hb hl hf hp hcorr (.inr htail)
    exact .block (run_effective_direct_colon path hb hp hs hcorr hl hd hready).2 htail
  | implicitPair hk hc hplan hl =>
    have hready := policy.fresh _ _ _ _ _ _ _ _ _ path hdoc hpos hb hk hc hl htail
    exact step_key_boundary path hdoc hpos hk hc hl hb (.fresh rfl hready)
      (.refl _) (original_key_program hk hc) htail hs

/-- Global current-body cursor. If the source body finishes before another
    native token, return its exact boundary at the OLD scanner state so
    the caller can advance the outer document program instead. -/
theorem step_body_cursor {i : String} {s t : ScannerState} {b e : SurfPos}
    (policy : EntryPolicy) (path : ScanPrefix i s) (hdoc : DocumentWindow i b e)
    (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : Cursor i s b e) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i s (RootEnv b) e ∨ Cursor i t b e := by
  cases h with
  | block hb hlin =>
    rcases next_productive hlin hb with hdone|⟨C,D,a,r,hba,hprod,hrest⟩
    · exact .inl hdone
    · exact .inr (step_productive policy path hdoc hpos hba hprod hrest hs)
  | flow hcut henv ht =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    rcases step_collection path hcut henv hdoc (hinside hf) (linear_suffix ht).length_le hs with hb|⟨hc,he⟩
    · exact .inr (.block hb ht)
    · exact .inr (.flow hc he ht)
  | key hk hc hl hb hm hline hprog ht =>
    exact .inr (step_key_boundary path hdoc hpos hk hc hl hb hm hline hprog ht hs)
  | keyFlow hk hc hl hcut henv hp hline hprog ht =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    have he := Nat.le_trans (Nat.le_trans (linear_suffix ht).length_le (glit_suffix hl).length_le)
      (key_suffix hprog).length_le
    rcases step_key_collection path hcut henv hp hline hdoc (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',he',hp'⟩
    · exact .inr (.key hk hc hl hb (.held hh) hline hprog ht)
    · exact .inr (.keyFlow hk hc hl hc' he' hp' hline hprog ht)

theorem body_cursor_eof {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (h : Cursor i s b e) (hs : scanNextToken s=.ok none) : s.flowLevel=0 := by
  cases h with
  | block hb _ => exact hb.depth
  | flow ht _ _ => exact (collection_eof_impossible path ht hs).elim
  | key _ _ _ hb _ _ _ _ => exact hb.depth
  | keyFlow _ _ _ ht _ _ _ _ _ => exact (collection_eof_impossible path ht hs).elim

#print axioms step_body_cursor
#print axioms body_cursor_eof
#print axioms body_free
end L4YAML.Tests.Guards.GrammarLicensedBodyCursor
