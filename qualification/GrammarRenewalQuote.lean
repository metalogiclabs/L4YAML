import GrammarRenewalFlowHead
import GrammarQuotedSiteSafety
import QuoteEscapeNative
import SingleQuotedLexicalWalk
import GrammarSourceQuote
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
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex read_seek)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarQuotedSiteSafety
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.GrammarRenewalQuote

/-- The source lexeme at a real prepared quote, including its original
    closing position. This witness is independent of scanner success. -/
def DoubleSource (q : SurfPos) : Prop := ∃ n ctx r, SCDoubleQuoted n ctx q r
def NativeDouble (p : ScannerState) : Prop :=
  ∃ q, ScannerSurfCorr p q ∧ DoubleSource q

lemma prepared_corr {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (halign : skipSep q=skipSep (surf i s)) (hstop : skipSep q=q) (hhash : c≠'#') :
    ScannerSurfCorr p q := by
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,hcorr,hskip⟩ := land_skip hsp hp
  have he : skipSep (surf i s)=a := by
    rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hcorr hhash]
  have hq : q=a := hstop.symm.trans (halign.trans he)
  subst q; exact hcorr

lemma plain_not_double {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r)
    (hh : q.chars.head?=some '"') : False := by
  obtain ⟨c,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh
  simp at hh
  subst c
  exact hf.noQuote (.inl rfl)

lemma ordinary_double {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some '"') :
    DoubleSource q := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | doubleQuote h _ => exact ⟨_,_,_,h⟩
  · rcases h.head_strict.1 with he|he
    · rw [he] at hh; contradiction
    · rw [he] at hh; contradiction

lemma implicit_double {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hh : q.chars.head?=some '"') : DoubleSource q := by
  cases h with
  | yamlKey _ _ _ hp _ => exact (plain_not_double (n:=0) (ctx:=.blockKey) hp hh).elim
  | jsonKey _ _ _ _ hn hs =>
    cases hn with
    | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; simp at hh
    | content _ _ _ _ _ hc =>
      cases hc with
      | plain _ _ _ _ hp => exact (plain_not_double (n:=0) (ctx:=.blockKey) hp hh).elim
      | flowSeq => rename_i h; rw [(seq_source_head_strict h).1] at hh; contradiction
      | flowMap => rename_i h; rw [(map_source_head_strict h).1] at hh; contradiction
      | singleQ _ _ _ _ h => cases h; cases ‹GLit '\'' q _›; simp at hh
      | doubleQ _ _ _ _ h => exact ⟨_,_,_,h⟩
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht.1; simp at hh
      | anchorFirst _ _ _ _ _ ha _ => obtain ⟨_,_,rfl⟩ := anchor_head ha.1; simp at hh

lemma productive_double {A B : Warrant} {q r : SurfPos} (h : Productive A B q r)
    (hh : q.chars.head?=some '"') : DoubleSource q := by
  cases h with
  | ordinary h => exact ordinary_double h hh
  | keyPlain h _ => exact (plain_not_double (n:=0) (ctx:=.blockKey) h hh).elim
  | nodePlain _ _ h _ _ => exact (plain_not_double (ctx:=.flowOut) h hh).elim
  | literal _ _ h _ => cases h; simp at hh
  | folded _ _ h _ => cases h; simp at hh
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; simp at hh
  | implicitPair hk _ _ _ => exact implicit_double hk hh

lemma productive_native_double {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) : NativeDouble p := by
  have hstop := skipSep_stop (productive_sepStop hprod)
  exact ⟨q,prepared_corr path hp hb.aligned hstop (by decide),
    productive_double hprod (prepared_head path hp hb.aligned hstop (by decide))⟩

lemma significant_double {q r : SurfPos} {a b ps qs : List Bool}
    {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role}
    (hne : a≠[]) (h : Significant q r a b u v ps qs) (hstop : skipSep q=q)
    (hc : q.chars.head?=some '"') : DoubleSource q := by
  have hlex := L4YAML.Tests.Guards.GrammarSourceQuote.sig_quote_all h hc (.inl rfl)
  cases hlex with | double h => exact ⟨_,_,_,h⟩

lemma floor_native_double {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"'))) : NativeDouble p := by
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh (by decide)
    cases kind <;> cases hl <;> simp at hhead
  · have hpos := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro hx
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [hx] at hsz; simp at hsz; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp (by decide)
    exact ⟨step.landing,step.corr,
      significant_double hne step.fragment (prep_noncomment_stop hp step.corr (by decide)) step.byte⟩

lemma collection_native_double {i : String} {s p : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"'))) : NativeDouble p := by
  cases h with
  | seq hl ht => exact floor_native_double (kind:=true) path ht hl hp
  | map hl ht => exact floor_native_double (kind:=false) path ht hl hp

lemma body_next_double {i : String} {s p : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"'))) :
    AtBoundary i s (RootEnv b) e ∨ NativeDouble p := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_native_double path hp hba (scheduled_productive hprod))
  | flow ht _ _ => exact .inr (collection_native_double path ht hp)
  | key hk hc hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_native_double path hp hbc (.explicitColon hl hc))
    · exact .inr (productive_native_double path hp hba (L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source hprod))
  | keyFlow _ _ _ ht _ _ _ _ _ => exact .inr (collection_native_double path ht hp)

lemma boundary_double {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'"')))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q) :
    NativeDouble p := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hc := prepared_head path hp hb.aligned hs (by decide)
    rw [hend] at hc; cases hc
  | trivia hsub he _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hc := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hc
  | start hm _ _ _ =>
    cases hm
    have hc := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hc
  | finish hm _ _ _ =>
    cases hm
    have hc := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hc
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_next_double path hcur hp with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem native_double_at_member {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'"'))) : NativeDouble p := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_double path hp ht he hb
  | body _ _ _ hc ht he hsub =>
    rcases body_next_double path hc hp with hd|hn
    · exact boundary_double path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩
    · exact hn

theorem four_escape_leaves : ∀ k, 3≤k → k≤6 → ScansAt k := by
  intro k hk1 hk2 i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : L4YAML.Tests.Guards.QuoteEscapeNative.RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · apply (L4YAML.Tests.Guards.QuoteEscapeNative.step_ok (tc:=false) s (fun p hp => ?_)).ok e hx
      obtain ⟨q,hcorr,n,ctx,r,hquote⟩ := native_double_at_member hm path hp
      have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
      refine ⟨fun er her => ?_⟩
      obtain ⟨_,h3,h4,h5,h6,_⟩ := six_sites (ad_corr hcorr) hpk hquote her
      exact L4YAML.Tests.Guards.QuoteEscapeNative.raised_of_four_not ⟨h3,h4,h5,h6⟩
    · exact L4YAML.Tests.Guards.QuoteEscapeNative.four_end hend
  obtain ⟨h3,h4,h5,h6⟩ := L4YAML.Tests.Guards.QuoteEscapeNative.four_not hsafe
  omega

theorem leaf3_universal : ScansAt 3 := four_escape_leaves 3 (by decide) (by decide)
theorem leaf4_universal : ScansAt 4 := four_escape_leaves 4 (by decide) (by decide)
theorem leaf5_universal : ScansAt 5 := four_escape_leaves 5 (by decide) (by decide)
theorem leaf6_universal : ScansAt 6 := four_escape_leaves 6 (by decide) (by decide)

#print axioms native_double_at_member
#print axioms four_escape_leaves
end L4YAML.Tests.Guards.GrammarRenewalQuote

