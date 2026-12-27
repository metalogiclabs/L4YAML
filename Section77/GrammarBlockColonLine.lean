import GrammarRenewalQuoteWindow
import GrammarFlowValueReady
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarFlowValueReady
namespace L4YAML.Tests.Guards.GrammarBlockColonLine

lemma plain_no_candidate {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some ':') (hc : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hsel : isValueCandidate (adOf p)=true) : False := by
  obtain ⟨c,rest,hq,hf'⟩ := plain_facts h
  rw [hq] at hh
  simp at hh; subst c
  have hcand := (block_candidate (ad_corr hc) hq (ad_noflow hf)).2.2
  rw [hcand,hf'.attached (.inr (.inr rfl))] at hsel
  cases hsel

lemma ordinary_no_colon {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some ':') : False := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at hh
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> contradiction

lemma implicit_no_candidate {p : ScannerState} {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hh : q.chars.head?=some ':') (hc : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hsel : isValueCandidate (adOf p)=true) : False := by
  cases h with
  | yamlKey _ _ _ hp _ => exact plain_no_candidate (n:=0) (ctx:=.blockKey) hp hh hc hf hsel
  | jsonKey _ _ _ _ hn hs =>
    cases hn with
    | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; simp at hh
    | content _ _ _ _ _ hcontent =>
      cases hcontent with
      | plain _ _ _ _ hp => exact plain_no_candidate (n:=0) (ctx:=.blockKey) hp hh hc hf hsel
      | flowSeq => rename_i h; rw [(seq_source_head_strict h).1] at hh; contradiction
      | flowMap => rename_i h; rw [(map_source_head_strict h).1] at hh; contradiction
      | singleQ _ _ _ _ h => cases h; cases ‹GLit '\'' q _›; simp at hh
      | doubleQ _ _ _ _ h => cases h; cases ‹GLit '"' q _›; simp at hh
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht.1; simp at hh
      | anchorFirst _ _ _ _ _ ha _ => obtain ⟨_,_,rfl⟩ := anchor_head ha.1; simp at hh

lemma line_from_active {p : ScannerState} {key q : SurfPos}
    (h : Active p key) (hc : ScannerSurfCorr p q) (hl : LineSpan key q) (hw : ImplicitKeySpan key q) :
    (adOf p).simpleKey.pos.line=(adOf p).line ∧ (adOf p).col ≤ (adOf p).simpleKey.pos.col + 1024 := by
  constructor
  · exact reservation_line_of_oneLine (ad_active h).line (ad_corr hc) hl.suffix.length_le hl.keyLine
  · rw [(ad_active h).column, ← (ad_corr hc).col_eq]
    obtain ⟨pre,he,_,hcol⟩ := hl
    unfold ImplicitKeySpan at hw
    rw [he,List.length_append] at hw
    omega

lemma productive_line {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive A B m n q r) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hsel : isValueCandidate (adOf p)=true) : (adOf p).simpleKey.pos.line=(adOf p).line ∧ (adOf p).col ≤ (adOf p).simpleKey.pos.col + 1024 := by
  have hsrc := scheduled_productive hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hc := prepared_corr path hp hb.aligned hstop (by decide)
  have hh := prepared_head path hp hb.aligned hstop (by decide)
  have hf := native_outside hb.depth hp
  cases hprod with
  | ordinary h => exact (ordinary_no_colon h hh).elim
  | nodePlain _ _ h _ _ => exact (plain_no_candidate (ctx:=.flowOut) h hh hc hf hsel).elim
  | literal _ _ h _ => cases h; simp at hh
  | folded _ _ h _ => cases h; simp at hh
  | dash _ h _ | question _ h _ => cases h; simp at hh
  | explicitColon hr hl _ | emptyColon hr hl _ =>
    have hready := phase_ready path hphase hr (by cases hl; simp)
    have ha := mode_prepare (.fresh rfl hready) hb.depth hp hc (.refl q)
    exact line_from_active ha hc (.refl q) (by simp [ImplicitKeySpan])
  | implicitPair _ hk _ _ _ => exact (implicit_no_candidate hk hh hc hf hsel).elim

lemma key_fragment_no_candidate {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hprod : KeyProductive q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) : False := by
  have hsrc := KeyProductive.source (A:=A) hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hc := prepared_corr path hp hb.aligned hstop (by decide)
  have hh := prepared_head path hp hb.aligned hstop (by decide)
  have hf := native_outside hb.depth hp
  cases hprod with
  | ordinary h _ => exact ordinary_no_colon h hh
  | plain h _ => exact plain_no_candidate (n:=0) (ctx:=.blockKey) h hh hc hf hsel

lemma body_line {i : String} {s p : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    AtBoundary i s (RootEnv b) e ∨ (adOf p).simpleKey.pos.line=(adOf p).line ∧ (adOf p).col ≤ (adOf p).simpleKey.pos.col + 1024 := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,hpa,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_line path hba hpa hprod hp hsel)
  | flow hcut _ _ => have hh := collection_depth path hcut; omega
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hkey := key_start_stop hk
      have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
      have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
      have hc := prepared_corr path hp hbc.aligned hcolstop (by decide)
      exact .inr (line_from_active (mode_prepare hmode hbc.depth hp hc hlin) hc hlin (by cases hk <;> assumption))
    · exact (key_fragment_no_candidate path hba hprod hp hsel).elim
  | keyFlow _ _ _ hcut _ _ _ _ _ => have hh := collection_depth path hcut; omega

lemma boundary_line {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hsel : isValueCandidate (adOf p)=true) :
    (adOf p).simpleKey.pos.line=(adOf p).line ∧ (adOf p).col ≤ (adOf p).simpleKey.pos.col + 1024 := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hhead := prepared_head path hp hb.aligned hs (by decide)
    rw [hend] at hhead; cases hhead
  | trivia hsub he _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hhead := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hhead
  | start hm hblank _ _ =>
    cases hm
    have hhead := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hhead
  | finish hm hblank _ _ =>
    cases hm
    have hhead := prepared_head path hp hb.aligned (by rfl) (by decide)
    simp at hhead
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_line path hb.depth hcur hp hsel with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem native_block_colon_line {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    (adOf p).simpleKey.pos.line=(adOf p).line ∧ (adOf p).col ≤ (adOf p).simpleKey.pos.col + 1024 := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_line path hp ht he hb hsel
  | body _ _ _ hc ht he hsub =>
    rcases body_line path hz hc hp hsel with hd|hn
    · exact boundary_line path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩ hsel
    · exact hn

lemma floor_colon_ready {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh (by decide)
    cases kind <;> cases hl <;> simp at hhead
  · have hdep := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    exact floor_value_ready path h hf hend hp hsel

lemma collection_colon_ready {i : String} {s p : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  cases h with
  | seq hl ht => exact floor_colon_ready path (kind:=true) ht hl hp hsel
  | map hl ht => exact floor_colon_ready path (kind:=false) ht hl hp hsel

theorem native_flow_colon_ready {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  cases stream_cursor hm path with
  | boundary hb _ _ => exact (hz hb.depth).elim
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact (hz hb.depth).elim
    | flow ht _ _ => exact collection_colon_ready path ht hp hsel
    | key _ _ _ hb _ _ _ _ => exact (hz hb.depth).elim
    | keyFlow _ _ _ ht _ _ _ _ _ => exact collection_colon_ready path ht hp hsel

#print axioms native_flow_colon_ready
#print axioms native_block_colon_line
end L4YAML.Tests.Guards.GrammarBlockColonLine
