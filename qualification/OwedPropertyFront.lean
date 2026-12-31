import OwedAliasProperty
import OwedDirectiveShape
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedAliasProperty
namespace L4YAML.Tests.Guards.OwedPropertyFront

def propDocIgnore (v : YamlToken) : Bool :=
  v == .placeholder || isDirTok (some v) || v.isNodeProperty

def propDocTop (L : List YamlToken) : Bool :=
  match (L.reverse.dropWhile propDocIgnore).head? with
  | some .streamStart | some .documentStart | some .documentEnd => true
  | _ => false

lemma propDocTop_snoc (L : List YamlToken) (t : YamlToken) :
    propDocTop (L ++ [t]) =
      if propDocIgnore t then propDocTop L
      else (t == .streamStart || t == .documentStart || t == .documentEnd) := by
  unfold propDocTop
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons]
  by_cases h : propDocIgnore t = true
  · simp [h]
  · simp [h]; cases t <;> rfl

lemma propDocTop_last {L : List YamlToken} {t : YamlToken} (h : propDocTop (L ++ [t]) = true)
    (ht : (propDocIgnore t || t == .streamStart || t == .documentStart || t == .documentEnd) = false) :
    False := by rw [propDocTop_snoc] at h; cases t <;> simp_all [propDocIgnore,isDirTok,YamlToken.isNodeProperty]

lemma propDocTop_app {L E : List YamlToken} (he : ∀ t ∈ E, t = .blockEnd)
    (h : propDocTop (L ++ E) = true) : E = [] := by
  rcases List.eq_nil_or_concat E with rfl | ⟨E',e,rfl⟩
  · rfl
  · obtain rfl := he e (by simp)
    rw [List.concat_eq_append,←List.append_assoc] at h
    exact (propDocTop_last h rfl).elim

lemma propDocTop_pre {s p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hp : propDocTop (vals p) = true) : propDocTop (vals s) = true := by
  obtain ⟨E,P,he,hE,hP⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
  have hs : propDocTop (vals s ++ E) = true := by
    rcases hP with rfl | rfl
    · simpa [he] using hp
    · rw [he,show vals s ++ E ++ [YamlToken.placeholder,.placeholder] =
        (vals s ++ E ++ [.placeholder]) ++ [.placeholder] by simp,propDocTop_snoc,propDocTop_snoc] at hp
      simpa [propDocIgnore] using hp
  obtain rfl := propDocTop_app hE hs
  simpa using hs

lemma levels_at_prop_doc {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : propDocTop (vals s) = true) : levelsOf s = [] := by
  induction path with
  | seed =>
    rw [levelsOf_eq_nil_iff]
    unfold scanSeed
    split <;> simp [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents,ScannerState.mk']
  | @step s t q hs ih =>
    have hB := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q
    obtain ⟨p,c,hpre,hk⟩ := step_kind hs
    have last : ∀ {l : List YamlToken} {v : YamlToken}, vals t = l ++ [v] →
        (propDocIgnore v || v == .streamStart || v == .documentStart || v == .documentEnd) = false → False :=
      fun hl hv => propDocTop_last (hl ▸ h) hv
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · have hp : propDocTop (vals p) = true := by
        rcases (scanDirective_fields p t hd).1 with h1 | ⟨d,h1,hd'⟩
        · rwa [h1] at h
        · rw [h1,propDocTop_snoc] at h; simp [propDocIgnore,hd'] at h; exact h
      have h0 := levelsOf_eq_nil_iff.mp (ih (propDocTop_pre hpre hp))
      rw [levelsOf_eq_nil_iff,L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd,
        preprocess_indents_of_size_le_one (by have := congrArg List.length h0; simp at this; omega) hpre]
      exact h0
    · exact levelsOf_marker hm (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono)
    · exfalso
      rcases L4YAML.Tests.Guards.OwedStepSplit.flow_elim hf with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ scanFlowSequenceEnd_vals _) rfl
      · obtain ⟨l,hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ scanFlowMappingEnd_vals _) rfl
      · obtain ⟨l,hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl; exact last hl rfl
    · exfalso
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .blockEntry) h1 rfl; exact last hl rfl
      · obtain ⟨l,hl⟩ := arm_last (a := .key) h1 rfl; exact last hl rfl
      · obtain ⟨l,hl⟩ := arm_last (a := .value) h1 rfl; exact last hl rfl
    · obtain ⟨v,hv,hn⟩ := dispatchContent_tokens_push_node hc
      have hvals : vals t = vals p ++ [v] := by
        rw [vals,hn,toks,Array.toList_push,List.map_append,List.map_singleton]
        split <;> rfl
      by_cases hprop : v.isNodeProperty = true
      · have hp : propDocTop (vals p) = true := by
          rw [hvals,propDocTop_snoc] at h
          simpa [propDocIgnore,hprop] using h
        have h0 := levelsOf_eq_nil_iff.mp (ih (propDocTop_pre hpre hp))
        have hpreI := preprocess_indents_of_size_le_one
            (by have := congrArg List.length h0; simp at this; omega) hpre
        have hI : t.indents = p.indents := by
          rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc]
          split <;> rfl
        rw [levelsOf_eq_nil_iff,hI,hpreI]; exact h0
      · exfalso
        exact last hvals (by cases v <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,propDocIgnore,isDirTok])

lemma drop_enlarge {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true)
    (L : List α) : (L.dropWhile p).dropWhile q = L.dropWhile q := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    by_cases hp : p x = true
    · simp [hp,h x hp,ih]
    · simp [hp]

lemma prop_doc_top_of_park {s : ScannerState} (hp : (propsOf s).isEmpty = false)
    (hk : parkOf s = .streamStart ∨ parkOf s = .documentStart) :
    propDocTop (vals s) = true := by
  let P : Positioned YamlToken → Bool := fun t => t.val.isNodeProperty || t.val == .placeholder
  let Q : Positioned YamlToken → Bool := fun t => propDocIgnore t.val
  let R := s.tokens.toList.reverse
  have hrew : propDocTop (vals s) = match ((R.dropWhile Q).head?.map (·.val)) with
      | some .streamStart | some .documentStart | some .documentEnd => true
      | _ => false := by
    simp only [propDocTop,vals,toks,←List.map_reverse,List.dropWhile_map,List.head?_map]
    rfl
  have hPQ : ∀ t, P t = true → Q t = true := by
    intro t h
    change (t.val.isNodeProperty || (t.val == .placeholder)) = true at h
    change (t.val == .placeholder || isDirTok (some t.val) || t.val.isNodeProperty) = true
    rcases Bool.or_eq_true_iff.mp h with h | h <;> simp [h]
  rw [hrew,←drop_enlarge P Q hPQ R]
  unfold parkOf at hk
  simp only [hp,Bool.not_false,Bool.and_true] at hk
  -- Split on the first non-property, non-placeholder token.
  rcases hR : R.dropWhile P with _ | ⟨t,r⟩
  · have hR' : s.tokens.toList.reverse.dropWhile (fun t => t.val.isNodeProperty || t.val == .placeholder) = [] := hR
    rw [hR'] at hk
    simp [hp] at hk
  · have hP : P t = false := head?_dropWhile_not P R t (by simp [hR])
    have hph : t.val ≠ .placeholder := by
      intro he; simp [P,he] at hP
    have hpr : t.val.isNodeProperty = false := by
      by_cases h : t.val.isNodeProperty = true
      · simp [P,h] at hP
      · simpa using h
    have hR' : s.tokens.toList.reverse.dropWhile (fun t => t.val.isNodeProperty || t.val == .placeholder) = t::r := hR
    rw [hR'] at hk
    simp [hph,hp] at hk
    cases ht : t.val <;> simp_all [isDirective,finished,Q,propDocIgnore,isDirTok,YamlToken.isNodeProperty] <;> (try split at hk <;> simp_all)

theorem alias_prop_front : AliasPropFront := by
  intro i s path hf hp
  have hdp : s.directivesPresent = false := by
    by_cases h : s.directivesPresent = true
    · have hh := (L4YAML.Tests.Guards.OwedDirectiveShape.directive_park_of_prefix path h).1
      simp [hh] at hp
    · simpa using h
  refine ⟨?_,?_⟩
  · change topWidth s < s.col
    exact property_park_strict_floor path hf hdp (props_nonempty_last path hdp hp)
  · intro hk
    exact levels_at_prop_doc path (prop_doc_top_of_park hp hk)

#print axioms levels_at_prop_doc
#print axioms alias_prop_front
end L4YAML.Tests.Guards.OwedPropertyFront
