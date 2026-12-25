/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.KeySlot
import L4YAML.Proofs.Scanner.StepFacts

/-!
# SideContentRest (Row 12)

The two transports requested by item 931 are read on the actual scanner
prefix. A right landing keeps the indent stack and its real tokens, with
zero or two saved-key placeholders. The full and alias readings retain
their respective unbounded and bounded scanner predicates. The remaining
left and right alternatives of the existing side are refuted without
changing ContentOwed or the scanner.
-/

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.Proofs.ContentRestPaid
set_option maxHeartbeats 4000000

private lemma property_step_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (hpl : PropLast sc) :
    ∃ prev p c, ScanPrefix input prev ∧ prev.flowLevel = 0 ∧
      scanNextToken_preprocess prev = .ok (some (p,c)) ∧
      scanNextToken prev = .ok (some sc) ∧ ContentStep p sc c ∧ (c = '&' ∨ c = '!') := by
  cases path with
  | seed =>
    obtain ⟨tok, ht, hv⟩ := hpl
    have htok : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed
      split
      · exact consumeBOM_preserves_tokens _
      · rfl
    rw [htok] at ht
    simp only [ScannerState.emit,Array.back?_push,Option.some.injEq] at ht
    subst ht
    cases hv
  | @step prev sc path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact not_propLast_docStart q hpl
      · obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        obtain ⟨t,ht,hv⟩ := hpl
        have htoks : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := by
          apply Array.ext'
          simpa using htk
        rw [htoks,Array.back?_push] at ht
        obtain rfl := Option.some.inj ht
        rw [hde] at hv
        cases hv
    · exfalso
      rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0).not_propLast hpl
    · exact (TPendingNode.not_propLast_dispatchBlock hi.2 hpl).elim
    · by_cases hpr : c = '&' ∨ c = '!'
      · have hfc := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have hprev : prev.flowLevel = 0 := by rw [← hfl,← adOf_flowLevel q]; exact hfc.symm.trans h0
        exact ⟨prev,q,c,path,hprev,hq,hok,hc,hpr⟩
      · exact ((nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast hpl).elim

open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency in
private lemma property_last_on_line {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (hpl : PropLast sc) :
    lastTokenIsNodePropertyOnLine sc.tokens sc.line = true := by
  obtain ⟨prev,p,c,_,_,hp,_,hc,hcr⟩ := property_step_of_prefix path h0 hdp hpl
  obtain ⟨tok,ht,hpush⟩ := dispatchContent_tokens_push_prop hc.2.2 hcr
  have hph : tok ≠ .placeholder := by intro h; rw [h] at ht; cases ht
  have hl : sc.line = (adOf p).line := by
    have hpeek : (adOf p).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hp
    rcases hcr with rfl | rfl
    · exact (dispatchContent_anchor_line_nic hpeek hc.2.2).1
    · exact (dispatchContent_tag_line_nic hpeek hc.2.2).1
  rw [hpush]
  exact lastTokenIsNodePropertyOnLine_of_last (lastRealToken_push hph) ht hl.symm

private lemma last_block_indicator_at_open_level {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (htop : 0 ≤ sc.currentIndent)
    (hn : ¬ NodeLast sc) (hpr : ¬ PropLast sc) :
    ∃ tok, sc.tokens.back? = some tok ∧ (tok.val = .blockEntry ∨ tok.val = .key ∨ tok.val = .value) := by
  cases path with
  | seed =>
    exfalso
    unfold scanSeed at htop
    split at htop
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at htop
      repeat' split at htop
      all_goals simp [ScannerState.currentIndent,ScannerState.emit,ScannerState.mk'] at htop
    · simp [ScannerState.currentIndent,ScannerState.emit,ScannerState.mk'] at htop
  | @step prev sc path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hcs⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hq (base_of_prefix path)
      rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
      · have := L4YAML.Proofs.ColFloor.scanDocumentStart_currentIndent_neg hb
        omega
      · have := L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg he hb
        omega
    · exfalso
      rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact hn (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0)
    · rcases hi.char with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inl hv⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inr (.inl hv)⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inr (.inr hv)⟩
    · by_cases h : c = '&' ∨ c = '!'
      · exact (hpr (propLast_of_prop hcs.2.2 h)).elim
      · exact (hn (nodeLast_of_content hcs.2.2 (fun he => h (.inl he)) (fun he => h (.inr he)))).elim

private lemma left_preprocess_fresh {input : String} {sc p : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hle : (p.col : Int) ≤ p.currentIndent) :
    p.simpleKey.pos = p.currentPos := by
  have b := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
  have hline : p.simpleKey.pos.line = p.line := by
    apply Classical.byContradiction
    intro hne
    have h := L4YAML.Proofs.StaleCursorFloor.preprocess_preserves_StaleKeyCursorFloor hp b.scf hnf hposs hne
    omega
  have htop := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp b.lkt b.cf).1 hposs hline
  rcases htop with h | ⟨hfloor, _⟩
  · exact h
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨z, hz⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ ha _ _ hp
  have hc := cursorInv_of_prefix path
  have atSc := at_of_corr hc.1 ha hc.2
  have atP := at_of_corr (preprocess_cur hp hc.1) hz
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans hc.2)
  have hR := (kept_along path).preprocess atSc atP hp
  have hs := (hR.1 hposs).1
  unfold SlotOf at hs
  split at hs
  · exact hs.symm
  · have hpast := hs.2.2.1
    unfold Past at hpast
    change p.simpleKey.pos.line < p.line ∨
      p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col < p.col at hpast
    omega

/-- Appending any number of placeholder tokens retains the last real index. -/
private lemma prevRealIdx_append_ph (a : Array (Positioned YamlToken)) (xs : List (Positioned YamlToken))
    (h : ∀ x ∈ xs, x.val = .placeholder) :
    prevRealIdx? (a.toList ++ xs).toArray (a.toList ++ xs).toArray.size =
      prevRealIdx? a a.size := by
  have e : xs.reverse.reverse = xs := by simp
  rw [← e]
  generalize hz : xs.reverse = rs
  have hh : ∀ x ∈ rs, x.val = .placeholder := by
    rw [← hz]
    intro x hx
    exact h x (by simpa using hx)
  clear h e hz xs
  induction rs with
  | nil => simp
  | cons x rest ih =>
    have he : (a.toList ++ (x :: rest).reverse).toArray =
        (a.toList ++ rest.reverse).toArray.push x := by
      apply Array.ext'
      simp [List.reverse_cons,List.append_assoc]
    rw [he,prevRealIdx?_push_placeholder_top (hh x (by simp))]
    exact ih (fun y hy => hh y (by simp [hy]))

/-- The old two-property proposition entails an actual earlier real property
below its final token. -/
private lemma full_prev_property {s : ScannerState} (h : PropFull s) :
    ∃ j, prevRealIdx? s.tokens (s.tokens.size - 1) = some j ∧ s.tokens[j]!.val.isNodeProperty = true := by
  obtain ⟨ts,a,mid,b,ht,ha,hb,hm⟩ := h
  let base := ts.toArray.push a
  let pref := (base.toList ++ mid).toArray
  have he : s.tokens = pref.push b := by
    apply Array.ext'
    simp [pref,base,List.append_assoc,ht]
  have han : a.val ≠ .placeholder := by intro h; rw [h] at ha; cases ha
  have hr : prevRealIdx? pref pref.size = some ts.toArray.size := by
    change prevRealIdx? (base.toList ++ mid).toArray (base.toList ++ mid).toArray.size = _
    rw [prevRealIdx_append_ph base mid hm]
    simpa [base,Array.size_push] using (prevRealIdx?_push_top (ts := ts.toArray) han)
  have hidx := prevRealIdx?_lt hr
  refine ⟨ts.toArray.size,?_,?_⟩
  · rw [he,Array.size_push,Nat.add_sub_cancel,prevRealIdx?_push _ (Nat.le_refl _)]
    exact hr
  · rw [he,push_getElem!_below _ hidx]
    have hbase : ts.toArray.size < base.size := by simp [base]
    have hget : pref[ts.toArray.size]! = a := by
      rw [getElem!_pos pref _ hidx]
      have hsame : pref[ts.toArray.size] = base[ts.toArray.size] := by
        have hl : ts.toArray.size < base.toList.length := by simpa using hbase
        rw [List.getElem_toArray,List.getElem_append_left hl,Array.getElem_toList]
      rw [hsame]
      simp [base]
    rw [hget]; exact ha

private lemma fresh_of_possible_offset {sc p : ScannerState} {c : Char}
    (B : KeysBehindCursor sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hfalse : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hfalse
      exact hfalse
    have hkey : p.simpleKey = sc.simpleKey := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        (saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = sc.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have hlt := B.1 (by rwa [← hkey] : sc.simpleKey.possible = true)
    have hle := preprocess_offset_ge sc p c hp
    rw [← hkey] at hlt
    omega


private lemma preprocess_allowed_of_line_eq {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line) :
    p.simpleKeyAllowed = sc.simpleKeyAllowed := by
  obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line = w.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlw : w.line = sc.line := by
    rw [← hlu, ← hl, hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have haw : w.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at hw
    exact skipToContentLoop_allowed_of_line_eq _ hw hlw
  rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
  rcases hu with rfl | rfl
  · exact haw
  · show (unwindIndents w w.col).simpleKeyAllowed = sc.simpleKeyAllowed
    rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, haw]



/-- A real block end is the last real token after a pop, even after reservation. -/
private lemma realPrev_of_pop {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hne : p.indents ≠ s.indents) : RealPrev p := by
  obtain ⟨u,sk,hsk,hsave,hcases⟩ := preprocess_save_elim hp
  have his := skipToContent_preserves_indents s sk hsk
  obtain ⟨ts,t,ht,hv⟩ : ∃ (ts : Array (Positioned YamlToken)) (t : Positioned YamlToken),
      u.tokens = ts.push t ∧ t.val = .blockEnd := by
    rcases hcases with rfl | rfl
    · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents,his])).elim
    · rcases unwindIndents_eq_or_blockEnd sk (sk.col : Int) with h | h
      · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]; rw [h,his])).elim
      · exact h
  have hPrev : RealPrev u := by
    unfold RealPrev
    rw [ht]
    exact realPrev_push_real (by rw [hv]; decide) (by rw [hv]; rfl)
  unfold RealPrev at hPrev ⊢
  rw [hsave,closeStaleExplicitKey_tokens]
  rcases saveSimpleKey_tokens_shape u with hq | ⟨a,ha,hq⟩
  · rw [hq]; exact hPrev
  · rw [hq]; exact realPrev_push_placeholder ha (realPrev_push_placeholder ha hPrev)

/-- A successful property step at block depth leaves its last property's
line, its flags down, and no directives allowed. -/
private lemma property_flags_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hdp : s.directivesPresent = false) (hpl : PropLast s) :
    s.needIndentCheck = false ∧ s.simpleKeyAllowed = false ∧ s.allowDirectives = false := by
  obtain ⟨prev,q,c,path,h0,hq,_,hcs,hc⟩ := property_step_of_prefix path h0 hdp hpl
  have hnf : q.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hpk : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  obtain ⟨hn,hsk⟩ := dispatchContent_prop_flags hpk hcs.2.2 hc
  have ha : (adOf q).allowDirectives = false := allowDirectives_update_false q
  refine ⟨?_,hsk,(L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hcs.2.2).trans ha⟩
  rw [hn]
  unfold adOf; split <;> exact preprocess_nic_false_of_noflow prev q c hq hnf

/-- A content landing at the top level has a new fresh key. If the prior
token is a property, it was on an earlier line or was popped away. Thus
the left-arm residue is universally impossible. -/
private lemma content_left_residue_refuted {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ ContentStayResidue s p c := by
  have b := bundle_of_prefix B.2.2.1
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
  have hf := L4YAML.Proofs.ColFloor.preprocessFloor b.cf b.base p c hp hnf
  have heq : p.currentIndent = (p.col : Int) := by omega
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  intro h
  rcases h with hdir | ⟨hnr,hna⟩ | hon
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hallowed,_,_,_⟩ := B.2.2.2.2.1
    have hnil := levelsOf_eq_nil_iff.mp (hallowed hdir)
    have hsz : s.indents.size ≤ 1 := by
      have hh := congrArg List.length hnil
      simp at hh; omega
    have hsc := b.base.currentIndent_of_size_le_one hsz
    have hci := preprocess_currentIndent_le hp b.mono b.base
    omega
  · have hreal := lastReal_of_prefix B.2.2.1 hdp
    by_cases hpl : PropLast s
    · obtain ⟨hnic,hsk,_⟩ := property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl
      have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix B.2.2.1).1 B.2.1) hnf hp
      have hpos := left_preprocess_fresh B.2.2.1 B.2.1 hp hle
      have hflag := fresh_of_possible_offset b.kbc hp hposs (by rw [hpos]; rfl)
      have hline : s.line < p.line := by
        have hge := preprocess_line_ge hp
        by_cases hl : p.line = s.line
        · have h := preprocess_allowed_of_line_eq hp hl
          rw [hsk,hflag] at h
          cases h
        · omega
      by_cases hind : p.indents = s.indents
      · obtain ⟨k,hk,hkp⟩ := hpl.top hreal
        have hkpos : k = s.tokens.size-1 := by
          rw [lastTokenReal_prevRealIdx hreal] at hk
          exact (Option.some.inj hk).symm
        have hpropOnLine := property_last_on_line B.2.2.1 B.2.1 hdp hpl
        have hlineTok : s.tokens[k]!.pos.line = s.line := by
          unfold lastTokenIsNodePropertyOnLine at hpropOnLine
          rw [L4YAML.Proofs.PropsRunLineCoupling.lastRealToken_of_real hreal,← hkpos] at hpropOnLine
          simpa [hkp] using hpropOnLine
        rcases preprocess_tokens_of_indents_eq hp hind with h | ⟨q,hq,h⟩
        · apply hna
          unfold PropAbove
          rw [h]
          exact ⟨k,hk,hkp,by omega⟩
        · apply hna
          unfold PropAbove
          have hlt := prevRealIdx?_lt hk
          rw [h]
          refine ⟨k,by rw [prevRealIdx?_push_placeholder_top hq,prevRealIdx?_push_placeholder_top hq]; exact hk,?_,?_⟩
          · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt]
            exact hkp
          · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt,hlineTok]
            omega
      · exact hnr (realPrev_of_pop hp hind)
    · have hprev : RealPrev s := ⟨_,lastTokenReal_prevRealIdx hreal,
        nonprop_top_of_not_propLast hreal hpl _ (lastTokenReal_prevRealIdx hreal)⟩
      exact hnr (preprocess_realPrev hprev hp)
  · exact Bool.noConfusion ((landing_on_stack_of_floor_eq heq).symm.trans hon)

/-- The non-node park is right of its line start, or at the root sentinel.
The actual prior step is a property or indicator, except for a root marker. -/
private lemma nonnode_col_or_root {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hn : ¬ NodeLast s) : 0 < s.col ∨ s.currentIndent < 0 := by
  by_cases htop : s.currentIndent < 0
  · exact .inr htop
  · left
    have hdp : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hc.1
    by_cases hpl : PropLast s
    · have hflag := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hls⟩ := B.2.2.2.2.1
      by_cases he : s.col = 0
      · have := hls he
        rw [hflag] at this
        cases this
      · omega
    · obtain ⟨u,hu,hkind⟩ := last_block_indicator_at_open_level B.2.2.1 B.2.1 hdp (by omega) hn hpl
      have hwd : L4YAML.Proofs.StepFacts.indicator u.val = some 1 := by
        rcases hkind with h | h | h <;> rw [h] <;> rfl
      have h := (L4YAML.Proofs.StepFacts.behind_of_prefix B.2.2.1).1 u (by rw [hu]; simp) 1 (by rw [hwd]; simp)
      omega

/-- Carry the real top property and the second real property (if present)
through a preprocessing that kept the stack, past two reserved slots. -/
private lemma prop_top_kept {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hkeep : p.indents = s.indents) (hpl : PropLast s) :
    ∃ k, prevRealIdx? p.tokens p.tokens.size = some k ∧ p.tokens[k]! = s.tokens[s.tokens.size - 1]! ∧
      p.tokens[k]!.val.isNodeProperty = true ∧
      (PropFull s → ∃ j, prevRealIdx? p.tokens k = some j ∧ p.tokens[j]!.val.isNodeProperty = true) := by
  have hreal := lastReal_of_prefix path hdp
  obtain ⟨i,hi,hip⟩ := hpl.top hreal
  rw [lastTokenReal_prevRealIdx hreal] at hi
  obtain rfl := Option.some.inj hi
  let k := s.tokens.size - 1
  have hklt : k < s.tokens.size := by have := hreal.1; dsimp [k]; omega
  have hk : prevRealIdx? s.tokens s.tokens.size = some k := lastTokenReal_prevRealIdx hreal
  rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
  · rw [he]
    refine ⟨k,hk,rfl,hip,?_⟩
    exact full_prev_property
  · rw [he]
    refine ⟨k,by rw [prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha]; exact hk,?_,?_,?_⟩
    · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hklt]
    · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hklt]
      exact hip
    · intro hfull
      obtain ⟨j,hj,hjp⟩ := full_prev_property hfull
      have hjlt := prevRealIdx?_lt hj
      refine ⟨j,?_,?_⟩
      · rw [prevRealIdx?_push k (by rw [Array.size_push]; omega),prevRealIdx?_push k (by omega)]
        exact hj
      · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ (by dsimp [k] at hklt; omega)]
        exact hjp

/-- The exact full transport of item 929, read unbounded as PropExcess does. -/
lemma propExcess_transport {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hr : p.currentIndent < (p.col : Int))
    (hpr : c = '&' ∨ c = '!') (hfull : PropFull s) : PropExcess s p c := by
  have hpl : PropLast s := by
    obtain ⟨ts,a,mid,b,ht,ha,hb,hm⟩ := hfull
    have hback : s.tokens.back? = some b := by
      have he : s.tokens = (ts ++ a :: mid).toArray.push b := by
        apply Array.ext'
        simp [ht,List.append_assoc]
      rw [he,Array.back?_push]
    exact ⟨b,hback,hb⟩
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.2
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  obtain ⟨k,hk,_,hkp,hprev⟩ := prop_top_kept B.2.2.1 hdp hp hkeep hpl
  obtain ⟨j,hj,hjp⟩ := hprev hfull
  exact ⟨hdir,hpr,k,j,hk,hkp,hj,hjp⟩

/-- All content owed behind a non-node now reduces precisely to an ALIAS that
follows a property. Left, under-run, dangling, duplicate, full, and other
property arms have actual native payments or are impossible. -/
private lemma content_owed_only_alias {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hn : ¬ NodeLast s)
    (ho : ContentOwed ⟨input.toList,0⟩ s p c) : c = '*' ∧ PropLast s := by
  rcases ho with ⟨hr,hres,_,hdup,hopen,hfull,_⟩ | ⟨hle,hres⟩
  · have hf := floor_of_right hp (notBoundary_of_col0 hc.not_boundary) hr
    have hcol := nonnode_col_or_root B hp hc hn
    have hne := content_ne_comment hc.2.2
    rcases hres with hfin | hund | ⟨hchar,hpl,hrest⟩
    · obtain ⟨a,z,hcorr,_,_,_,hlast⟩ := hfin
      have hstay := hlast.resolve_left hn
      have hdp : s.directivesPresent = false := by
        rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
        exact hc.1
      have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hstay.1).2.2
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hls⟩ := B.2.2.2.2.1
      exact (hopen ⟨propOpen_of_stayProp B.1 B.2.1 hp hcorr hls hstay,hdir⟩).elim
    · exact (by have := hund.col hp hne hcol; omega)
    · by_cases hal : c = '*'
      · exact ⟨hal,hpl⟩
      · have hpr : c = '&' ∨ c = '!' := by
          rcases hchar with h | h | h
          · exact .inl h
          · exact .inr h
          · exact (hal h).elim
        have hdp : s.directivesPresent = false := by
          rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
          exact hc.1
        have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.2
        have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
        obtain ⟨k,hk,hget,hkp,hprev⟩ := prop_top_kept B.2.2.1 hdp hp hkeep hpl
        have hreal := lastReal_of_prefix B.2.2.1 hdp
        rcases hrest with hbad | hbad | hbad | hbad | hbad | hbad
        · exact (hal hbad).elim
        · exact (hfull (propExcess_transport B hp hc hr hpr hbad)).elim
        · obtain ⟨hca,u,hu,hua⟩ := hbad
          have he : s.tokens[s.tokens.size-1]! = u := by
            rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by have := hreal.1; omega)] at hu
            exact (getElem!_pos s.tokens _ (by have := hreal.1; omega)).trans (Option.some.inj hu)
          exact (hdup ⟨hdir,k,hk,.inl ⟨hca,by rw [hget,he]; exact hua⟩⟩).elim
        · obtain ⟨hct,u,hu,hut⟩ := hbad
          have he : s.tokens[s.tokens.size-1]! = u := by
            rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by have := hreal.1; omega)] at hu
            exact (getElem!_pos s.tokens _ (by have := hreal.1; omega)).trans (Option.some.inj hu)
          exact (hdup ⟨hdir,k,hk,.inr ⟨hct,by rw [hget,he]; exact hut⟩⟩).elim
        · omega
        · exact (by have := hbad.col hp hne hcol; omega)
  · exact (content_left_residue_refuted B hp hc hle hres).elim

/-- Item 931's bounded token reading is exact on a reachable right landing:
preprocessing kept the stack and appended either zero or exactly two
placeholders. The unbounded surrogate is deliberately not used. -/
private lemma propLast_right_bounded {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) :
    s.allowDirectives = false ∧
      ∃ a, lastRealTokenBefore? p.tokens p.tokens.size = some a ∧ a.val.isNodeProperty = true := by
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.2
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  have hreal := lastReal_of_prefix B.2.2.1 hdp
  obtain ⟨u,hu,hup⟩ := hpl
  have hrreal : lastRealToken? s.tokens = some u := by
    obtain ⟨ts,a,hts⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by
      intro h; rw [Array.eq_empty_of_size_eq_zero h] at hu; cases hu)
    rw [hts,Array.back?_push] at hu
    obtain rfl := Option.some.inj hu
    rw [hts]
    exact lastRealToken_push (by intro h; rw [h] at hup; cases hup)
  refine ⟨hdir,u,?_,hup⟩
  change lastRealToken? p.tokens = some u
  rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
  · rw [he]; exact hrreal
  · rw [he,lastRealToken_push_two_ph_of_real ha ha hreal]
    exact hrreal

/-- The exact bounded alias transport requested by item 931. -/
lemma alias_on_prop_transport {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hc : ContentStep p t '*') (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) : AliasOnProp s p '*' := by
  obtain ⟨hd,h⟩ := propLast_right_bounded B hp hc hr hpl
  exact ⟨hd,rfl,h⟩

/-- The existing SideContentRest is universally paid; no side is restated. -/
lemma sideContentRest (input : String) : SideContentRest input := by
  intro s t p c B hz hp hg hb hc hn ho
  obtain ⟨rfl,hpl⟩ := content_owed_only_alias B hp hc hn ho
  rcases ho with ⟨hr,_,_,_,_,_,hno⟩ | ⟨hle,hres⟩
  · exact hno (alias_on_prop_transport B hp hc hr hpl)
  · exact content_left_residue_refuted B hp hc hle hres

end L4YAML.Tests.Guards.Proofs.ContentRestPaid
