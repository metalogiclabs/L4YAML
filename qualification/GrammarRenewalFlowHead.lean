import GrammarRenewalBlockHead
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarRoleTape (Read Need)
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.FlowPlainExactMarker L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarRenewalFlowHead

/-- Every actual prepared closer of an original active flow collection
    has the exact native top kind from the protected source tape. The
    theorem applies before dispatch, including a refused dispatch. -/
lemma floor_close_kind {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hpos := floor_native_depth path h
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro he
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [he] at hsz; simp at hsz; omega
    have ht := agrees_top (stack:=[]) (floor_equal_stack h hne hend)
    have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;> exact ht
  · obtain ⟨q,u,v,ps,live,ex,ks,o,hq,_,ht,_,_,_,_,_⟩ := h
    obtain ⟨a,ha⟩ := corr_of_prefix path
    obtain ⟨landing,hcorr,hskip⟩ := land_skip ha hp
    have hland : skipSep q=landing := by
      rw [hq.1,surf_of_corr (prefix_input path) ha,hskip,prep_noncomment_stop hp hcorr hhash]
    have hhead := (peek_eq_head_of_corr hcorr).symm.trans (preprocess_peek_eq s p c hp)
    have hflow : FlowChar c := hc.elim (fun he => .inr (.inl he)) (fun he => .inr (.inr (.inr (.inl he))))
    rcases L4YAML.Tests.Guards.GrammarOwnedFlowSeek.seek ht hflow hland hhead with
      ⟨_,_,_,he,_,_⟩|⟨r',k',x,y,qs,ls,es,_,hpiece,_,_,_,_,_,_⟩
    · exact (hend (hq.1.symm.trans (hland.trans he.symm))).elim
    · generalize heq : s.flowStack.toList.reverse = stack at hpiece
      rcases hc with rfl|rfl
      · cases hpiece with | closeSeq hl _ =>
          exact agrees_top heq
      · cases hpiece with | closeMap hl _ =>
          exact agrees_top heq

lemma collection_close_kind {i : String} {s p : ScannerState} {r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  cases h with
  | seq hl ht => exact floor_close_kind (kind:=true) path ht hl hp hc
  | map hl ht => exact floor_close_kind (kind:=false) path ht hl hp hc

theorem correct_native_closer {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c=']' ∨ c='}') :
    p.flowStack.back?=some (c==']') := by
  cases stream_cursor hm path with
  | boundary hb _ _ => exact (hz hb.depth).elim
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact (hz hb.depth).elim
    | flow ht _ _ => exact collection_close_kind path ht hp hc
    | key _ _ _ hb _ _ _ _ => exact (hz hb.depth).elim
    | keyFlow _ _ _ ht _ _ _ _ _ => exact collection_close_kind path ht hp hc


lemma significant_no_block_scalar {q r : SurfPos} {a b ps qs : List Bool} {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role}
    {c : Char} (hne : a≠[]) (h : Significant q r a b u v ps qs)
    (hc : q.chars.head?=some c) (hscalar : c='|' ∨ c='>') : False := by
  have hm : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral hread hneed hphase hsig hout =>
    cases hread with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact hsig rfl
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ => simp [Need,hm] at hneed
    | plain h _ _ =>
      obtain ⟨d,cs,he,hfacts⟩ := plain_facts h
      rw [he] at hc; simp at hc; subst c
      exact hfacts.noScalar hscalar
    | quotedSingle h _ _ =>
      cases h; cases ‹GLit '\'' q _›; simp at hc; subst c; simp at hscalar
    | quotedDouble h _ =>
      cases h; cases ‹GLit '"' q _›; simp at hc; subst c; simp at hscalar
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc; subst c; simp at hscalar
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc; subst c; simp at hscalar
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc; subst c; simp at hscalar
    | dash h | question h _ | colon h _ | gluedColon h | comma h =>
      cases h <;> simp at hc <;> subst c <;> simp at hscalar
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ =>
    cases hl <;> simp at hc <;> subst c <;> simp at hscalar

lemma floor_no_block_scalar {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c='|' ∨ c='>') : False := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;> simp at hc
  · have hpos := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro he
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [he] at hsz; simp at hsz; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp hhash
    exact significant_no_block_scalar hne step.fragment step.byte hc

lemma collection_no_block_scalar {i : String} {s p : ScannerState} {r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c='|' ∨ c='>') : False := by
  cases h with
  | seq hl ht => exact floor_no_block_scalar (kind:=true) path ht hl hp hc
  | map hl ht => exact floor_no_block_scalar (kind:=false) path ht hl hp hc

theorem no_flow_block_scalar {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : ¬(c='|' ∨ c='>') := by
  intro hc
  cases stream_cursor hm path with
  | boundary hb _ _ => exact hz hb.depth
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact hz hb.depth
    | flow ht _ _ => exact collection_no_block_scalar path ht hp hc
    | key _ _ _ hb _ _ _ _ => exact hz hb.depth
    | keyFlow _ _ _ ht _ _ _ _ _ => exact collection_no_block_scalar path ht hp hc


/-- A real prepared cursor inside the original document cannot be a
    document marker. The protected outer closer is classified separately;
    every inner fragment comes from its actual forbidden-free source span. -/
lemma floor_no_marker {i : String} {s p : ScannerState} {b e m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hdoc : DocumentWindow i b e)
    (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (he : e.chars.length≤r.chars.length)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    atDocumentBoundary p=false := by
  by_cases hhash : c='#'
  · subst c
    exact nonmarker_head (preprocess_peek_eq s p '#' hp) (by decide) (by decide)
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;>
      exact nonmarker_head (preprocess_peek_eq s p _ hp) (by decide) (by decide)
  · have hpos := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro hx
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [hx] at hsz; simp at hsz; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp hhash
    have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    obtain ⟨a,ha⟩ := corr_of_prefix path
    obtain ⟨land,hland,hskip⟩ := land_skip ha hp
    have hq : skipSep (surf i s)=step.landing := by
      rw [surf_of_corr (prefix_input path) ha,hskip,prep_noncomment_stop hp hland hhash,
        ←surf_of_corr hip hland,surf_of_corr hip step.corr]
    have hlt := significant_flow_progress step.fragment hne
    have hlen := Nat.le_trans he (Nat.le_trans (glit_suffix hl).length_le (tape_suffix step.rest).length_le)
    have hfree := native_inside_free hdoc hip step.corr (by rwa [←hq]) hlt hlen
    exact boundary_false step.corr (forbidden_head hfree hlt)

lemma collection_no_marker {i : String} {s p : ScannerState} {b e r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r) (hdoc : DocumentWindow i b e)
    (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (he : e.chars.length≤r.chars.length)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : atDocumentBoundary p=false := by
  cases h with
  | seq hl ht => exact floor_no_marker (kind:=true) path ht hl hdoc hinside he hp
  | map hl ht => exact floor_no_marker (kind:=false) path ht hl hdoc hinside he hp

theorem no_flow_marker {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : atDocumentBoundary p=false := by
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  cases stream_cursor hm path with
  | boundary hb _ _ => exact (hz hb.depth).elim
  | body hdoc _ hinside hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact (hz hb.depth).elim
    | flow ht _ htail => exact collection_no_marker path ht hdoc (hinside hf) (schedule_suffix htail).length_le hp
    | key _ _ _ hb _ _ _ _ => exact (hz hb.depth).elim
    | keyFlow _ _ hl ht _ _ _ hprog htail =>
      have he := Nat.le_trans (Nat.le_trans (schedule_suffix htail).length_le (glit_suffix hl).length_le)
        (L4YAML.Tests.Guards.GrammarLicensedBodyCursor.key_suffix hprog).length_le
      exact collection_no_marker path ht hdoc (hinside hf) he hp

#print axioms no_flow_marker
#print axioms no_flow_block_scalar
#print axioms correct_native_closer
end L4YAML.Tests.Guards.GrammarRenewalFlowHead

