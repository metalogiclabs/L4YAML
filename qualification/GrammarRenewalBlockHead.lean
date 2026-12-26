import GrammarRenewalStreamRun
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarAcceptancePlan
namespace L4YAML.Tests.Guards.GrammarRenewalBlockHead

abbrev CloserOrComma (c : Char) : Prop := c=']' ∨ c='}' ∨ c=','

def SafeHead (q : SurfPos) : Prop := ∀ c, q.chars.head?=some c → ¬CloserOrComma c

lemma safe_of_head {q : SurfPos} {c : Char} (h : q.chars.head?=some c)
    (hn : ¬CloserOrComma c) : SafeHead q := by
  intro d hd
  have he := Option.some.inj (hd.symm.trans h)
  subst d; exact hn

lemma plain_safe {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r) : SafeHead q := by
  obtain ⟨c,cs,hq,hf⟩ := plain_facts h
  have hh : q.chars.head?=some c := by rw [hq]; rfl
  exact safe_of_head hh (fun he => he.elim hf.noFlow.2.1 (fun he => he.elim hf.noFlow.2.2.2.1 hf.noFlow.2.2.2.2))

lemma ordinary_safe {q r : SurfPos} (h : Ordinary q r) : SafeHead q := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; exact safe_of_head rfl (by decide)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact safe_of_head rfl (by decide)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; exact safe_of_head rfl (by decide)
    | singleQuote h _ _ =>
      have hh : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      exact safe_of_head hh (by decide)
    | doubleQuote h _ =>
      have hh : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      exact safe_of_head hh (by decide)
  · rcases h.head_strict.1 with hh|hh
    · exact safe_of_head hh (by decide)
    · exact safe_of_head hh (by decide)

lemma implicit_safe {q r : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (h : TImplicitKey q r ev) : SafeHead q := by
  cases h with
  | yamlKey _ _ _ hp _ => exact plain_safe (n:=0) (ctx:=.blockKey) hp
  | jsonKey _ _ _ _ hn hs =>
    cases hn with
    | alias _ _ _ _ _ ha =>
      obtain ⟨_,_,rfl⟩ := alias_head ha.1
      exact safe_of_head rfl (by decide)
    | content _ _ _ _ _ hc =>
      cases hc with
      | plain _ _ _ _ hp => exact plain_safe (n:=0) (ctx:=.blockKey) hp
      | flowSeq => rename_i h; exact safe_of_head (seq_source_head_strict h).1 (by decide)
      | flowMap => rename_i h; exact safe_of_head (map_source_head_strict h).1 (by decide)
      | singleQ _ _ _ _ h =>
        have hh : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
        exact safe_of_head hh (by decide)
      | doubleQ _ _ _ _ h =>
        have hh : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
        exact safe_of_head hh (by decide)
    | propsContent _ _ _ _ _ _ _ _ hp _ _ _ | propsEmpty _ _ _ _ _ hp =>
      cases hp with
      | tagFirst _ _ _ _ _ ht _ =>
        obtain ⟨_,_,rfl⟩ := tag_head ht.1; exact safe_of_head rfl (by decide)
      | anchorFirst _ _ _ _ _ ha _ =>
        obtain ⟨_,_,rfl⟩ := anchor_head ha.1; exact safe_of_head rfl (by decide)

lemma productive_safe {A B : Warrant} {q r : SurfPos} (h : Productive A B q r) : SafeHead q := by
  cases h with
  | ordinary h => exact ordinary_safe h
  | keyPlain h _ => exact plain_safe (n:=0) (ctx:=.blockKey) h
  | nodePlain _ _ h _ _ => exact plain_safe (ctx:=.flowOut) h
  | literal _ _ h _ => cases h; exact safe_of_head rfl (by decide)
  | folded _ _ h _ => cases h; exact safe_of_head rfl (by decide)
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ =>
    cases h; exact safe_of_head rfl (by decide)
  | implicitPair hk _ _ _ => exact implicit_safe hk

lemma scheduled_productive {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive A B m n q r) : Productive A B q r := by
  cases h with
  | ordinary h => exact .ordinary h
  | nodePlain ha hc hg hcom hf => exact .nodePlain ha hc hg hcom hf
  | literal ha hc hg he => exact .literal ha hc hg he
  | folded ha hc hg he => exact .folded ha hc hg he
  | dash _ hl hf => exact .dash hl hf
  | question _ hl hf => exact .question hl hf
  | explicitColon _ hl hf => exact .explicitColon hl hf
  | emptyColon _ hl hf => exact .emptyColon hl hf
  | implicitPair _ hk hc hp hl => exact .implicitPair hk hc hp hl

lemma prepared_head {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (halign : skipSep q=skipSep (surf i s)) (hstop : skipSep q=q) (hhash : c≠'#') :
    q.chars.head?=some c := by
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,hcorr,hskip⟩ := land_skip hsp hp
  have he : skipSep (surf i s)=a := by
    rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hcorr hhash]
  have hq : q=a := hstop.symm.trans (halign.trans he)
  subst q
  exact (peek_eq_head_of_corr hcorr).symm.trans (preprocess_peek_eq s p c hp)

lemma productive_no_close {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) : ¬CloserOrComma c := by
  intro hc
  have hhash : c≠'#' := by rcases hc with rfl|rfl|rfl <;> decide
  exact productive_safe hprod c (prepared_head path hp hb.aligned (skipSep_stop (productive_sepStop hprod)) hhash) hc

/-- At low depth a productive source body cannot begin with a flow closer
    or comma. If the body has ended, the caller must inspect its stream tail. -/
lemma body_next_no_close {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    AtBoundary i s (RootEnv b) e ∨ ¬CloserOrComma c := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_no_close path hp hba (scheduled_productive hprod))
  | flow hc _ _ => have hh := collection_depth path hc; omega
  | key hk hc hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_no_close path hp hbc (.explicitColon hl hc))
    · exact .inr (productive_no_close path hp hba (L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source hprod))
  | keyFlow _ _ _ ht _ _ _ _ _ => have hh := collection_depth path ht; omega


lemma boundary_no_close {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q) :
    ¬CloserOrComma c := by
  have hhash : CloserOrComma c → c≠'#' := fun he => by rcases he with rfl|rfl|rfl <;> decide
  induction ht with
  | @nil ready q =>
    intro he
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hc := prepared_head path hp hb.aligned hs (hhash he)
    rw [hend] at hc; cases hc
  | trivia hsub he _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    intro he
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hc := prepared_head path hp hb.aligned (by rfl) (hhash he)
    simp at hc; subst c; exact (by decide : ¬CloserOrComma '%') he
  | start hm hblank _ _ =>
    intro he
    cases hm
    have hc := prepared_head path hp hb.aligned (by rfl) (hhash he)
    simp at hc; subst c; exact (by decide : ¬CloserOrComma '-') he
  | finish hm hblank _ _ =>
    intro he
    cases hm
    have hc := prepared_head path hp hb.aligned (by rfl) (hhash he)
    simp at hc; subst c; exact (by decide : ¬CloserOrComma '.') he
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_next_no_close path hb.depth hcur hp with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem no_block_closer {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : ¬CloserOrComma c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_no_close path hp ht he hb
  | body _ _ _ hc ht he hsub =>
    rcases body_next_no_close path hz hc hp with hd|hn
    · exact boundary_no_close path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩
    · exact hn

#print axioms no_block_closer
#print axioms body_next_no_close
end L4YAML.Tests.Guards.GrammarRenewalBlockHead

