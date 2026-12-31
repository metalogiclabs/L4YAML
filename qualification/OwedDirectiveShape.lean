import OwedDirectiveCursor
import Tests.Guards.Proofs.PositionalStepAssembly
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.PrologReading
open L4YAML.Tests.Guards.OwedDirectiveCursor
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey
namespace L4YAML.Tests.Guards.OwedDirectiveShape

def QuietTail (s : ScannerState) : Prop :=
  ∃ L v M, vals s = L ++ v :: M ∧
    (v = .streamStart ∨ v = .documentEnd) ∧
    (∀ t ∈ M, t = .placeholder ∨ isDirTok (some t) = true)

lemma quiet_size {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (ha : s.allowDirectives = true) : s.indents.size ≤ 1 := by
  rcases (dirInv_of_prefix path).2.quiet ha with h | h
  · exact h
  · by_cases he : s.indents.size ≤ 1
    · exact he
    obtain ⟨sp,hc⟩ := corr_of_prefix path
    have hn := hc.currentIndent_nonneg (by omega)
    omega

lemma quiet_preprocess_tokens {s p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hb : s.indents.size ≤ 1) :
    ∃ E : List PT, p.tokens.toList = s.tokens.toList ++ E ∧ ∀ t ∈ E, t.val = .placeholder := by
  obtain ⟨u,skip,hsk,hsave,hcases⟩ := preprocess_save_elim hpre
  have htok := skipToContent_preserves_tokens s skip hsk
  have hind := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s skip hsk
  have hu : u.tokens = s.tokens := by
    rcases hcases with rfl | rfl
    · exact htok
    · have he : unwindIndents skip (skip.col : Int) = skip :=
        unwindIndents_of_size_le_one (by rwa [hind])
      change (unwindIndents skip (skip.col : Int)).tokens = s.tokens
      rw [he]; exact htok
  rw [hsave,closeStaleExplicitKey_tokens]
  unfold saveSimpleKey
  split
  · exact ⟨[],by simp [hu],by simp⟩
  · split
    · exact ⟨[⟨u.currentPos,.placeholder,u.currentPos⟩,⟨u.currentPos,.placeholder,u.currentPos⟩],
        by simp [hu,List.append_assoc],by simp⟩
    · exact ⟨[],by simp [hu],by simp⟩

lemma quiet_flow_zero {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (ha : s.allowDirectives = true) : s.flowLevel = 0 := by
  induction path with
  | seed => exact (scanSeed_depth0 input).1
  | @step s q hp hstep ih =>
    obtain ⟨p,c,hpre,harms⟩ := step_arms hstep
    have hap := preprocess_preserves_allowDirectives _ _ _ hpre
    have had : (adOf p).allowDirectives = false := by unfold adOf; split <;> simp_all
    rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
    · rcases structural_elim hstr with ⟨_,_,rfl⟩ | he | hd
      · exact absurd ha (by simp [scanDocumentStart])
      · have hnf := (L4YAML.Tests.Guards.OwedHere.docEnd_boundary hstep hpre he).2
        have hf : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hnf
        exact (scanDocumentEnd_preserves_flowLevel _ _ he).trans hf
      · have hsad := hap.symm.trans (scanDirective_allowDirectives hd)
        exact (scanDirective_preserves_flowLevel _ _ hd).trans
          ((L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hpre).trans (ih hsad))
    · rw [dispatchFlowIndicators_preserves_allowDirectives hflow,had] at ha; cases ha
    · rw [dispatchBlockIndicators_preserves_allowDirectives hblock,had] at ha; cases ha
    · rw [dispatchContent_preserves_allowDirectives _ _ _ hcontent,had] at ha; cases ha

lemma quiet_tail_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (ha : s.allowDirectives = true) : QuietTail s := by
  induction path with
  | seed =>
    obtain ⟨t,ht,hv,_⟩ := seed_tokens input
    exact ⟨[],.streamStart,[],by simp [vals,toks,ht,hv],.inl rfl,by simp⟩
  | @step s q hp hstep ih =>
    obtain ⟨p,c,hpre,harms⟩ := step_arms hstep
    have hap := preprocess_preserves_allowDirectives _ _ _ hpre
    have had : (adOf p).allowDirectives = false := by unfold adOf; split <;> simp_all
    rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
    · rcases structural_elim hstr with ⟨_,_,rfl⟩ | he | hd
      · exact absurd ha (by simp [scanDocumentStart])
      · obtain ⟨E,t,ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p q he
        exact ⟨toks p.tokens ++ E.map Positioned.val,.documentEnd,[],by simp [vals,toks,ht,hv],
          .inr rfl,by simp⟩
      · have hsad : s.allowDirectives = true := hap.symm.trans (scanDirective_allowDirectives hd)
        obtain ⟨L,v,M,ht,hv,hM⟩ := ih hsad
        obtain ⟨E,hE,hph⟩ := quiet_preprocess_tokens hpre (quiet_size hp hsad)
        have htP : vals p = vals s ++ E.map Positioned.val := by simp [vals,toks,hE]
        have htail : ∀ t ∈ E.map Positioned.val, t = .placeholder ∨ isDirTok (some t) = true := by
          intro t h; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact .inl (hph u hu)
        rcases (scanDirective_fields p q hd).1 with hnone | ⟨d,hd,hd'⟩
        · refine ⟨L,v,M ++ E.map Positioned.val,by rw [hnone,htP,ht]; simp [List.append_assoc],hv,?_⟩
          intro t h; rcases List.mem_append.mp h with h | h
          · exact hM t h
          · exact htail t h
        · refine ⟨L,v,M ++ E.map Positioned.val ++ [d],by rw [hd,htP,ht]; simp [List.append_assoc],hv,?_⟩
          intro t h; rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · exact hM t h
            · exact htail t h
          · have he : t = d := by simpa using h
            subst t
            exact .inr hd'
    · rw [dispatchFlowIndicators_preserves_allowDirectives hflow,had] at ha; cases ha
    · rw [dispatchBlockIndicators_preserves_allowDirectives hblock,had] at ha; cases ha
    · rw [dispatchContent_preserves_allowDirectives _ _ _ hcontent,had] at ha; cases ha

lemma quiet_tail_nonempty {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (hd : s.directivesPresent = true) {L M : List YamlToken} {v : YamlToken}
    (ht : vals s = L ++ v :: M) (hv : v = .streamStart ∨ v = .documentEnd) : M ≠ [] := by
  intro he
  subst M
  have h := dpReplay_of_prefix path
  unfold DpReplay at h
  rw [hd,ht,dpRun_snoc] at h
  rcases hv with rfl | rfl <;> cases h

def TailOk (R : List PT) : Prop := ∀ t ∈ R, t.val = .placeholder ∨ isDirective t.val = true

lemma tail_props_empty {R L : List PT} {v : PT}
    (hR : TailOk R) (hv : v.val = .streamStart ∨ v.val = .documentEnd) :
    (((R ++ v::L).takeWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter
      (·.val.isNodeProperty)) = [] := by
  induction R with
  | nil =>
    rcases hv with he | he <;> simp [he,YamlToken.isNodeProperty]
  | cons t R ih =>
    have hr := ih (fun t ht => hR t (by simp [ht]))
    rcases hR t (by simp) with he | he
    · simpa [he,YamlToken.isNodeProperty] using hr
    · cases h : t.val <;> simp_all [isDirective,YamlToken.isNodeProperty]

lemma filtered_tail_mark {R L : List PT} {v : PT}
    (hR : TailOk R) (hv : v.val = .streamStart ∨ v.val = .documentEnd) :
    (((R ++ v::L).filter (·.val != .placeholder)).dropWhile (isDirective ·.val)).head? = some v := by
  induction R with
  | nil => rcases hv with he | he <;> simp [he,isDirective]
  | cons t R ih =>
    have hr := ih (fun t ht => hR t (by simp [ht]))
    rcases hR t (by simp) with he | he
    · simpa [he] using hr
    · cases h : t.val <;> simp_all [isDirective]

lemma filtered_tail_head {R L : List PT} {v : PT}
    (hR : TailOk R) (hv : v.val = .streamStart ∨ v.val = .documentEnd) :
    ∃ t, ((R ++ v::L).filter (·.val != .placeholder)).head? = some t ∧
      (t = v ∨ isDirective t.val = true) := by
  induction R with
  | nil => exact ⟨v,by rcases hv with he | he <;> simp [he],.inl rfl⟩
  | cons t R ih =>
    rcases hR t (by simp) with he | he
    · obtain ⟨u,hu,huv⟩ := ih (fun x hx => hR x (by simp [hx]))
      exact ⟨u,by simpa [he] using hu,huv⟩
    · have hn : t.val ≠ .placeholder := by intro h; rw [h] at he; cases he
      exact ⟨t,by simp [hn],.inr he⟩

lemma park_directive_from_tail {s : ScannerState} {L R : List PT} {v : PT}
    (ht : s.tokens.toList.reverse = R ++ v::L) (hR : TailOk R)
    (hv : v.val = .streamStart ∨ v.val = .documentEnd) (hRn : R ≠ []) :
    propsOf s = [] ∧ parkOf s = .directive := by
  have hp : propsOf s = [] := by unfold propsOf; rw [ht]; exact tail_props_empty hR hv
  refine ⟨hp,?_⟩
  have hn : ∀ t ∈ R, t.val.isNodeProperty = false := by
    intro t ht
    rcases hR t ht with he | he
    · simp [he,YamlToken.isNodeProperty]
    · cases h : t.val <;> simp_all [isDirective,YamlToken.isNodeProperty]
  have hdrop : (R ++ v::L).dropWhile (·.val.isNodeProperty) = R ++ v::L := by
    cases R with
    | nil => contradiction
    | cons t R => simp [hn t (by simp)]
  have hmark := filtered_tail_mark (L:=L) hR hv
  obtain ⟨t,hhead,htd⟩ := filtered_tail_head (L:=L) hR hv
  unfold parkOf
  simp only [hp,ht,List.isEmpty_nil,Bool.not_true,Bool.and_false,Bool.or_false,hdrop,hhead,
    Option.map_some,Option.getD_some]
  rcases htd with rfl | hd
  · rcases R with _ | ⟨u,R⟩
    · contradiction
    · have hu : u.val = .placeholder := by
        rcases hR u (by simp) with he | he
        · exact he
        · have hne : u.val ≠ .placeholder := by intro h; rw [h] at he; cases he
          simp [hne] at hhead
          rw [hhead] at he
          rcases hv with hv | hv <;> rw [hv] at he <;> cases he
      rcases hv with he | he <;> simp [he,hu,isDirective]
  · simp only [hd,↓reduceIte,hmark,Option.map_some]
    rcases hv with he | he <;> simp [he]

lemma directive_park_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (hd : s.directivesPresent = true) : propsOf s = [] ∧ parkOf s = .directive := by
  have ha := (dirInv_of_prefix path).2.dpAD hd
  obtain ⟨L,v,M,ht,hv,hM⟩ := quiet_tail_of_prefix path ha
  have hMn := quiet_tail_nonempty path hd ht hv
  obtain ⟨L',r,ht',he,hr⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨t,R,rfl,htv,hR⟩ := List.map_eq_cons_iff.mp hr
  have hR' : TailOk R.reverse := by
    intro u hu
    have hm : u.val ∈ M := by rw [←hR]; exact List.mem_map_of_mem (List.mem_reverse.mp hu)
    rcases hM _ hm with h | h
    · exact .inl h
    · right; cases hv : u.val <;> simp_all [isDirTok,isDirective]
  have htn : t.val = .streamStart ∨ t.val = .documentEnd := by rwa [htv]
  have htr : s.tokens.toList.reverse = R.reverse ++ t::L'.reverse := by
    change s.tokens.toList = L' ++ t::R at ht'
    rw [ht',List.reverse_append,List.reverse_cons,List.append_assoc]
    rfl
  have hRN : R.reverse ≠ [] := by
    intro h
    have hn : R = [] := by simpa using h
    rw [hn] at hR; simp at hR; exact hMn hR
  exact park_directive_from_tail htr hR' htn hRN

/-- Item 885's entire directive-here leaf is now paid. The proof starts
from the real directive step, reconstructs the scanner park, then uses
the already-proved prolog reading to construct the full Owed cursor. -/
lemma here_directive : Leaf .here .directive := by
  intro i s q p c m path hO hstep hpre ha
  change Cursor i q
  have had : q.allowDirectives = true := by
    rw [(scanDirective_fields p q ha).2.2]
    exact scanDirective_allowDirectives ha
  have hdp := L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent ha
  obtain ⟨pp,cc,hpre',hk⟩ := step_up hstep had
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hchar : c = '%' := by
    rcases hk with ⟨_,he⟩ | ⟨he,_⟩
    · have h0 := L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_result_dp he
      rw [hdp] at h0; cases h0
    · exact he
  subst c
  have hqpath : ScanPrefix i q := .step path hstep
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨sq,hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p '%' hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre
  obtain ⟨sr,_,hcr,hbrk,_⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_trace p sq hcq hpk q ha
  obtain ⟨hprops,hpark⟩ := directive_park_of_prefix hqpath hdp
  have hl : levelsOf q = [] := L4YAML.Tests.Guards.OwedStepFacts.doc_levels hqpath (by simp [hprops]) (.inr (.inr (.inr hpark)))
  have hf := quiet_flow_zero hqpath had
  exact cursor_directive_of_shape m hqpath hcr hdp hpark hprops hl hf hbrk

/-- The remaining step obligations are the old open leaves minus
the newly proved actual directive-here leaf. -/
def stillOpen (f : Field) (a : Arm) : Bool :=
  payment f a == .open && !(f == .here && a == .directive)

lemma owedStepFree_from_remaining
    (L : ∀ f a, stillOpen f a = true → Leaf f a) : OwedStepFree := by
  apply owedStepFree_of_open
  intro f a ho
  cases f <;> cases a <;> first | exact here_directive | exact L _ _ (by simp [stillOpen,ho]) | contradiction

#guard (Field.all.flatMap fun f => Arm.all.filter fun a => stillOpen f a).length == 23
#guard (Arm.all.filter fun a => stillOpen .here a).length == 14
#guard (Arm.all.filter fun a => stillOpen .start a).length == 9
#print axioms owedStepFree_from_remaining
#print axioms here_directive
#print axioms directive_park_of_prefix
#print axioms quiet_tail_of_prefix
end L4YAML.Tests.Guards.OwedDirectiveShape
