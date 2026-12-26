import GrammarRenewalQuote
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
open L4YAML.Tests.Guards.GrammarRenewalQuote
namespace L4YAML.Tests.Guards.GrammarRenewalSingleQuote

def SingleSource (q : SurfPos) : Prop := ∃ n ctx r, SCSingleQuoted n ctx q r ∧ NotQuote r
def NativeSingle (p : ScannerState) : Prop := ∃ q, ScannerSurfCorr p q ∧ SingleSource q

lemma plain_not_single {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r)
    (hh : q.chars.head?=some '\'') : False := by
  obtain ⟨c,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh
  simp at hh; subst c
  exact hf.noQuote (.inr rfl)

lemma ordinary_single {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some '\'') :
    SingleSource q := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | singleQuote h hn _ => exact ⟨_,_,_,h,hn⟩
    | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at hh
  · rcases h.head_strict.1 with he|he
    · rw [he] at hh; contradiction
    · rw [he] at hh; contradiction

lemma implicit_single {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hc : colonAt r=true) (hh : q.chars.head?=some '\'') : SingleSource q := by
  cases h with
  | yamlKey _ _ _ hp _ => exact (plain_not_single (n:=0) (ctx:=.blockKey) hp hh).elim
  | jsonKey _ mid _ _ hn hs =>
    have hsafe : SafeEnd mid := by
      obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
      exact safeOptInline hs (safeColon (.mk xs col))
    cases hn with
    | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; simp at hh
    | content _ _ _ _ _ hc' =>
      cases hc' with
      | plain _ _ _ _ hp => exact (plain_not_single (n:=0) (ctx:=.blockKey) hp hh).elim
      | flowSeq => rename_i h; rw [(seq_source_head_strict h).1] at hh; contradiction
      | flowMap => rename_i h; rw [(map_source_head_strict h).1] at hh; contradiction
      | singleQ _ _ _ _ h => exact ⟨_,_,_,h,safeSingle h hsafe⟩
      | doubleQ _ _ _ _ h => cases h; cases ‹GLit '"' q _›; simp at hh
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht.1; simp at hh
      | anchorFirst _ _ _ _ _ ha _ => obtain ⟨_,_,rfl⟩ := anchor_head ha.1; simp at hh

lemma productive_single {A B : Warrant} {q r : SurfPos} (h : Productive A B q r)
    (hh : q.chars.head?=some '\'') : SingleSource q := by
  cases h with
  | ordinary h => exact ordinary_single h hh
  | keyPlain h _ => exact (plain_not_single (n:=0) (ctx:=.blockKey) h hh).elim
  | nodePlain _ _ h _ _ => exact (plain_not_single (ctx:=.flowOut) h hh).elim
  | literal _ _ h _ => cases h; simp at hh
  | folded _ _ h _ => cases h; simp at hh
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; simp at hh
  | implicitPair hk hc _ _ => exact implicit_single hk hc hh

lemma productive_native_single {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'\'')))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) : NativeSingle p := by
  have hstop := skipSep_stop (productive_sepStop hprod)
  exact ⟨q,prepared_corr path hp hb.aligned hstop (by decide),
    productive_single hprod (prepared_head path hp hb.aligned hstop (by decide))⟩

lemma significant_single {q r : SurfPos} {a b ps qs : List Bool}
    {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role}
    (hne : a≠[]) (h : Significant q r a b u v ps qs) (hstop : skipSep q=q)
    (hc : q.chars.head?=some '\'') : SingleSource q := by
  have hlex := L4YAML.Tests.Guards.GrammarSourceQuote.sig_quote_all h hc (.inr rfl)
  cases hlex with | single h hn => exact ⟨_,_,_,h,hn⟩
lemma floor_native_single {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'\''))) : NativeSingle p := by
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
      significant_single hne step.fragment (prep_noncomment_stop hp step.corr (by decide)) step.byte⟩

lemma collection_native_single {i : String} {s p : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'\''))) : NativeSingle p := by
  cases h with
  | seq hl ht => exact floor_native_single (kind:=true) path ht hl hp
  | map hl ht => exact floor_native_single (kind:=false) path ht hl hp

lemma body_next_single {i : String} {s p : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,'\''))) :
    AtBoundary i s (RootEnv b) e ∨ NativeSingle p := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_native_single path hp hba (scheduled_productive hprod))
  | flow ht _ _ => exact .inr (collection_native_single path ht hp)
  | key hk hc hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_native_single path hp hbc (.explicitColon hl hc))
    · exact .inr (productive_native_single path hp hba (L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source hprod))
  | keyFlow _ _ _ ht _ _ _ _ _ => exact .inr (collection_native_single path ht hp)

lemma boundary_single {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'\'')))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q) :
    NativeSingle p := by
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
    rcases body_next_single path hcur hp with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem native_single_at_member {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'\''))) : NativeSingle p := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_single path hp ht he hb
  | body _ _ _ hc ht he hsub =>
    rcases body_next_single path hc hp with hd|hn
    · exact boundary_single path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩
    · exact hn


#print axioms native_single_at_member
end L4YAML.Tests.Guards.GrammarRenewalSingleQuote

