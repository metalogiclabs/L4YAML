import GrammarRenewalQuote
import GrammarPropertyLexical
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarPropertyLexical
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil (anchor_shape_all)
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil (alias_shape_all tag_shape_all)
namespace L4YAML.Tests.Guards.GrammarRenewalProperty

abbrev PropertyHead (c : Char) : Prop := c='&' ∨ c='*' ∨ c='!'

inductive PropertyLex : Char → SurfPos → SurfPos → Prop where
  | anchor {q r} : SCNsAnchorProperty q r → PropertyLex '&' q r
  | alias {q r} : SCNsAliasNode q r → PropertyLex '*' q r
  | tag {q r} : SCNsTagProperty q r → TagStop r → PropertyLex '!' q r

def NativeProperty (c : Char) (p : ScannerState) : Prop :=
  ∃ q r, ScannerSurfCorr p q ∧ PropertyLex c q r

lemma plain_not_property {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char} (h : SNsPlain n ctx q r)
    (hh : q.chars.head?=some c) (hc : PropertyHead c) : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; subst c
  rcases hc with rfl|rfl|rfl
  · exact hf.noAnchor rfl
  · exact hf.noAlias rfl
  · exact hf.noTag rfl

lemma ordinary_property {q r : SurfPos} {c : Char} (h : Ordinary q r)
    (hh : q.chars.head?=some c) (hc : PropertyHead c) : PropertyLex c q r := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h ht =>
      have he : c='!' := by obtain ⟨_,_,rfl⟩ := tag_head h; simpa using hh.symm
      subst c; exact .tag h ht
    | anchor h =>
      have he : c='&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; simpa using hh.symm
      subst c; exact .anchor h
    | alias h _ =>
      have he : c='*' := by obtain ⟨_,_,rfl⟩ := alias_head h; simpa using hh.symm
      subst c; exact .alias h
    | singleQuote h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; cases hh; simp [PropertyHead] at hc
    | doubleQuote h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; cases hh; simp [PropertyHead] at hc
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> cases hh <;> simp [PropertyHead] at hc

lemma property_nonhash {c : Char} (hc : PropertyHead c) : c≠'#' := by rcases hc with rfl|rfl|rfl <;> decide

lemma key_productive_native_property {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : PropertyHead c) :
    NativeProperty c p := by
  have hsrc := L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source (A:=A) hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hh := prepared_head path hp hb.aligned hstop (property_nonhash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (property_nonhash hc)
  cases hprod with
  | ordinary ho _ => exact ⟨q,r,hcorr,ordinary_property ho hh hc⟩
  | plain hg hf => exact (plain_not_property (n:=0) (ctx:=.blockKey) hg hh hc).elim

lemma productive_native_property {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) (hc : PropertyHead c) :
    NativeProperty c p := by
  have hstop := skipSep_stop (productive_sepStop hprod)
  have hh := prepared_head path hp hb.aligned hstop (property_nonhash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (property_nonhash hc)
  cases hprod with
  | ordinary ho => exact ⟨q,r,hcorr,ordinary_property ho hh hc⟩
  | keyPlain hg hf => exact (plain_not_property (n:=0) (ctx:=.blockKey) hg hh hc).elim
  | nodePlain _ _ h _ _ => exact (plain_not_property (ctx:=.flowOut) h hh hc).elim
  | literal _ _ h _ => cases h; simp at hh; subst c; simp [PropertyHead] at hc
  | folded _ _ h _ => cases h; simp at hh; subst c; simp [PropertyHead] at hc
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; simp at hh; subst c; simp [PropertyHead] at hc
  | implicitPair hk hcol hplan hl =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (property_nonhash hc)
      cases hl; simp at hhead; subst c; simp [PropertyHead] at hc
    · exact key_productive_native_property path hp hba hkey hc

lemma significant_property {q r : SurfPos} {a b ps qs : List Bool}
    {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role} {c : Char}
    (h : Significant q r a b u v ps qs) (hh : q.chars.head?=some c) (hc : PropertyHead c) :
    PropertyLex c q r := by
  rcases hc with rfl|rfl|rfl
  · exact .anchor (anchor_shape_all h hh).2.2.2
  · exact .alias (alias_shape_all h hh).2.2.2
  · exact .tag (tag_shape_all h hh).2.2.2.1 (tag_shape_all h hh).2.2.2.2

lemma floor_native_property {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyHead c) : NativeProperty c p := by
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh (property_nonhash hc)
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;> simp [PropertyHead] at hc
  · have hpos := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp (property_nonhash hc)
    exact ⟨step.landing,step.finish,step.corr,significant_property step.fragment step.byte hc⟩

lemma collection_native_property {i : String} {s p : ScannerState} {r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyHead c) : NativeProperty c p := by
  cases h with
  | seq hl ht => exact floor_native_property (kind:=true) path ht hl hp hc
  | map hl ht => exact floor_native_property (kind:=false) path ht hl hp hc

lemma body_next_property {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyHead c) :
    AtBoundary i s (RootEnv b) e ∨ NativeProperty c p := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_native_property path hp hba (scheduled_productive hprod) hc)
  | flow ht _ _ => exact .inr (collection_native_property path ht hp hc)
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_native_property path hp hbc (.explicitColon hl hcolon) hc)
    · exact .inr (key_productive_native_property path hp hba hprod hc)
  | keyFlow _ _ _ ht _ _ _ _ _ => exact .inr (collection_native_property path ht hp hc)

lemma boundary_property {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : PropertyHead c) : NativeProperty c p := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (property_nonhash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (property_nonhash hc)
    simp at hh; subst c; simp [PropertyHead] at hc
  | start hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (property_nonhash hc)
    simp at hh; subst c; simp [PropertyHead] at hc
  | finish hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (property_nonhash hc)
    simp at hh; subst c; simp [PropertyHead] at hc
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_next_property path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

theorem native_property_at_member {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyHead c) : NativeProperty c p := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_property path hp ht he hb hc
  | body _ _ _ hcur ht he hsub =>
    rcases body_next_property path hcur hp hc with hd|hn
    · exact boundary_property path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩ hc
    · exact hn

/-- From the reached source property, the native name/tag lexical read
    succeeds. Validation of semantic properties is a separate gate. -/
theorem native_property_reads {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyHead c) :
    (c='&' → ∃ t, scanAnchorOrAlias (adOf p) true=.ok t) ∧
    (c='*' → ∃ t, scanAnchorOrAlias (adOf p) false=.ok t) ∧
    (c='!' → ∃ t, scanTag (adOf p)=.ok t) := by
  obtain ⟨q,r,hcorr,hlex⟩ := native_property_at_member hm path hp hc
  cases hlex with
  | anchor h => exact ⟨fun _ => native_anchor_ok (ad_corr hcorr) h,by simp,by simp⟩
  | alias h => exact ⟨by simp,fun _ => native_alias_ok (ad_corr hcorr) h,by simp⟩
  | tag h hs => exact ⟨by simp,by simp,fun _ => native_tag_ok (ad_corr hcorr) h hs⟩

#print axioms native_property_reads
end L4YAML.Tests.Guards.GrammarRenewalProperty
