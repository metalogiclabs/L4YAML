import GrammarDirectiveStreamRun
import GrammarRenewalScalarHeader
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarDirectiveStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarDirectiveStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarRoleTape (Need Read)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarDirectiveSource

lemma plain_no_percent {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r)
    (hh : q.chars.head?=some '%') : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; subst d
  exact hf.noDirective rfl

lemma ordinary_no_percent {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some '%') : False := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | singleQuote h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; contradiction
    | doubleQuote h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; contradiction
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> contradiction

lemma key_productive_no_percent {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'%')))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) : False := by
  have hsrc := L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source (A:=A) hprod
  have hh := prepared_head path hp hb.aligned (skipSep_stop (productive_sepStop hsrc)) (by decide)
  cases hprod with
  | ordinary ho _ => exact ordinary_no_percent ho hh
  | plain hg _ => exact plain_no_percent (n:=0) (ctx:=.blockKey) hg hh

lemma productive_no_percent {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'%')))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) : False := by
  have hstop := skipSep_stop (productive_sepStop hprod)
  have hh := prepared_head path hp hb.aligned hstop (by decide)
  cases hprod with
  | ordinary ho => exact ordinary_no_percent ho hh
  | keyPlain hg _ => exact plain_no_percent (n:=0) (ctx:=.blockKey) hg hh
  | nodePlain _ _ hg _ _ => exact plain_no_percent (ctx:=.flowOut) hg hh
  | literal _ _ h _ => cases h; simp at hh
  | folded _ _ h _ => cases h; simp at hh
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; simp at hh
  | implicitPair hk hcol hplan hl =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (by decide)
      cases hl; simp at hhead
    · exact key_productive_no_percent path hp hba hkey

lemma significant_no_percent {q r : SurfPos} {a b ps qs : List Bool}
    {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role}
    (hne : a≠[]) (h : Significant q r a b u v ps qs) (hh : q.chars.head?=some '%') : False := by
  have hm : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral hread hneed hphase hsig hout =>
    cases hread with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact hsig rfl
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ => simp [Need,hm] at hneed
    | plain h _ _ => exact plain_no_percent h hh
    | quotedSingle h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | quotedDouble h _ => cases h; cases ‹GLit '"' q _›; simp at hh
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h; simp at hh
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ => cases hl; simp at hh

lemma floor_no_percent {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'%'))) : False := by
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
    exact significant_no_percent hne step.fragment step.byte

lemma collection_no_percent {i : String} {s p : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,'%'))) : False := by
  cases h with
  | seq hl ht => exact floor_no_percent (kind:=true) path ht hl hp
  | map hl ht => exact floor_no_percent (kind:=false) path ht hl hp

lemma body_next_percent {i : String} {s p : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,'%'))) :
    AtBoundary i s (RootEnv b) e := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact hd
    · exact (productive_no_percent path hp hba (scheduled_productive hprod)).elim
  | flow ht _ _ => exact (collection_no_percent path ht hp).elim
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact (productive_no_percent path hp hbc (.explicitColon hl hcolon)).elim
    · exact (key_productive_no_percent path hp hba hprod).elim
  | keyFlow _ _ _ ht _ _ _ _ _ => exact (collection_no_percent path ht hp).elim

lemma boundary_percent_allowed {i : String} {s p : ScannerState} {ready allow : Bool} {q f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'%')))
    (ht : DStreamPlan ready allow q f) (hend : f.chars=[]) (hb : DStreamBoundary i s ready allow q) :
    p.allowDirectives=true := by
  induction ht with
  | @nil ready allow q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (by decide)
    rw [hend] at hh; cases hh
  | trivia hsub he _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.authorized⟩
  | directive hm _ _ =>
    exact (L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp).trans (hb.authorized rfl)
  | start hm _ _ _ =>
    cases hm; have hh := prepared_head path hp hb.aligned (by rfl) (by decide); simp at hh
  | finish hm _ _ _ =>
    cases hm; have hh := prepared_head path hp hb.aligned (by rfl) (by decide); simp at hh
  | @body allow q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    have hd := body_next_percent path hcur hp
    exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,by simp⟩
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.authorized⟩

theorem native_directive_allowed {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'%'))) : p.allowDirectives=true := by
  cases L4YAML.Tests.Guards.GrammarDirectiveStreamRun.stream_cursor hm path with
  | boundary hb ht he => exact boundary_percent_allowed path hp ht he hb
  | body _ _ _ hc ht he hsub =>
    have hd := body_next_percent path hc hp
    exact boundary_percent_allowed path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,by simp⟩

#print axioms native_directive_allowed
end L4YAML.Tests.Guards.GrammarDirectiveSource
