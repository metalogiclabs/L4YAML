import InheritedRunComplete
import IndicatorCounterexample
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.CloseKeyRoute
open L4YAML.Tests.Guards.FutureKeyOrigin
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.IndicatorCounterexample (next next_eq prep pre_of gatesB content_of_ok)
namespace L4YAML.Tests.Guards.CrossLineParentPropertyCorrected
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A small version of the YAML suite 9KAX parent/key property distinction.
The parent tag on line 0 is not part of the key run on line 1. -/
def input : String := "!\n&a ! :"
def s0 := scanSeed input
def s1 := next s0
def s2 := next s1
def s3 := next s2
def p1 := prep s0
def p2 := prep s1
def p3 := prep s2
lemma h01 : scanNextToken s0 = .ok (some s1) := next_eq (by native_decide)
lemma h12 : scanNextToken s1 = .ok (some s2) := next_eq (by native_decide)
lemma h23 : scanNextToken s2 = .ok (some s3) := next_eq (by native_decide)
lemma reach1 : ScanPrefix input s1 := (ScanPrefix.seed : ScanPrefix input s0).step h01
lemma reach2 : ScanPrefix input s2 := reach1.step h12
lemma reach3 : ScanPrefix input s3 := reach2.step h23
lemma hpre1 : scanNextToken_preprocess s0 = .ok (some (p1,'!')) := pre_of (by native_decide)
lemma hpre2 : scanNextToken_preprocess s1 = .ok (some (p2,'&')) := pre_of (by native_decide)
lemma hpre3 : scanNextToken_preprocess s2 = .ok (some (p3,'!')) := pre_of (by native_decide)
lemma content1 : ContentStep p1 s1 '!' := by
  exact ⟨by native_decide,fun _ => by native_decide,content_of_ok hpre1 (by native_decide) (by native_decide) (by native_decide) h01⟩
lemma content2 : ContentStep p2 s2 '&' := by
  exact ⟨by native_decide,fun _ => by native_decide,content_of_ok hpre2 (by native_decide) (by native_decide) (by native_decide) h12⟩
lemma content3 : ContentStep p3 s3 '!' := by
  exact ⟨by native_decide,fun _ => by native_decide,content_of_ok hpre3 (by native_decide) (by native_decide) (by native_decide) h23⟩

/-- The old global-reading assertion is true of the first property of the
current key, but the scanner's actual current-line full-run gate is false. -/
lemma full_global_cross_line : PropFull s2 := by
  have hpl := propLast_of_prop content1.2.2 (.inr rfl)
  have hi := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 content2.not_boundary) hpre2).resolve_right (by native_decide)
  exact propFull_of_prop hpl hpre2 hi (by split <;> rfl) content2.2.2 (.inl rfl)

lemma line_scoped_full_false : propertyRunFull s2 = false := by first | rfl | native_decide
lemma accepted : (L4YAML.TokenParser.parseYaml input).isOk = true := by first | rfl | native_decide
lemma inherited_after_second : InheritedColon s3 := (inheritedColonB_iff _).mp (by native_decide)
lemma corrected_run_not_owed : ¬ PropRunOwed s2 p3 '!' :=
  L4YAML.Tests.Guards.InheritedRunComplete.inherited_property_more_not_owed
    reach2 (by native_decide) hpre3 content3 (.inr rfl)
    (by native_decide) (by native_decide) (by native_decide)
#print axioms corrected_run_not_owed

/-- The native first property IS clear for the later actual key colon,
despite the global last-two-property reading after it. -/
lemma first_actual_clear : PropStepClear input s2 := by
  have hs2 : s2.indents = p2.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents content2.2.2]
    split <;> rfl
  have hp3 := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 content3.not_boundary) hpre3).resolve_right (by native_decide)
  have hs3 : s3.indents = p3.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents content3.2.2]
    split <;> rfl
  exact future_fresh_property_clear reach1 h12 (by native_decide) hpre2 content2 (.inl rfl)
    reach3 (by native_decide) inherited_after_second (by native_decide) (hs3.trans (hp3.trans hs2))
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)

/-- The global property count cannot be used as a same-key fullness test. -/
lemma global_full_not_line_full :
    ¬ ∀ s, ScanPrefix input s → PropFull s → propertyRunFull s = true := by
  intro h
  have hf := h s2 reach2 full_global_cross_line
  rw [line_scoped_full_false] at hf
  cases hf

#print axioms first_actual_clear
#print axioms global_full_not_line_full

abbrev v0 : SurfPos := ⟨['!','\n','&','a',' ','!',' ',':'],0⟩
abbrev v1 : SurfPos := ⟨['\n','&','a',' ','!',' ',':'],1⟩
abbrev v2 : SurfPos := ⟨['&','a',' ','!',' ',':'],0⟩
abbrev v3 : SurfPos := ⟨['a',' ','!',' ',':'],1⟩
abbrev v4 : SurfPos := ⟨[' ','!',' ',':'],2⟩
abbrev v5 : SurfPos := ⟨['!',' ',':'],3⟩
abbrev v6 : SurfPos := ⟨[' ',':'],4⟩
abbrev v7 : SurfPos := ⟨[':'],5⟩
abbrev v8 : SurfPos := ⟨[],6⟩

private lemma parent_tag : TCNsTagProperty v0 v1 [.useTag "!"] := by
  refine ⟨SCNsTagProperty.nonSpecific _ 0 ?_,by decide⟩
  intro z hz
  cases hz
  rename_i h
  unfold isTagCharProp at h
  exact (by decide : ¬ isTagCharProp '\n') h

private lemma key_anchor : TCNsAnchorProperty v2 v4 [.defineAnchor "a"] := by
  refine ⟨SCNsAnchorProperty.mk _ 0 _ (GPlus.mk _ v4 _ (GChar.mk 'a' _ 1 (by unfold isNsAnchorChar; decide)) (.nil _)) ?_,by decide⟩
  intro z hz
  cases hz
  rename_i h
  exact (by unfold isNsAnchorChar; decide : ¬ isNsAnchorChar ' ') h

private lemma key_tag : TCNsTagProperty v5 v6 [.useTag "!"] := by
  refine ⟨SCNsTagProperty.nonSpecific _ 3 ?_,by decide⟩
  intro z hz
  cases hz
  rename_i h
  exact (by unfold isTagCharProp; decide : ¬ isTagCharProp ' ') h

private lemma sep45 : SSeparateInLine v4 v5 :=
  .whites _ _ (.mk _ _ _ (.space _ _) (.nil _))
private lemma sep67 : SSeparateInLine v6 v7 :=
  .whites _ _ (.mk _ _ _ (.space _ _) (.nil _))

lemma key_grammar : TImplicitKey v2 v7 [.defineAnchor "a",.useTag "!"] := by
  exact .jsonKey _ _ _ _ (.propsEmpty 0 .blockKey _ _ _
    (TCNsProperties.anchorFirst v2 v4 v6 [.defineAnchor "a"] [.useTag "!"] key_anchor
      (.some _ _ _ (.mk v4 v5 v6 [] [.useTag "!"] ⟨sep45,rfl⟩ key_tag)))) (.some _ _ sep67)

lemma full_trace_witness : TraceOf input [.useTag "!",.defineAnchor "a",.useTag "!"] := by
  refine ⟨6,?_⟩
  change TLYamlStream v0 v8 [.useTag "!",.defineAnchor "a",.useTag "!"]
  refine .single v0 v0 v8 v8 [.useTag "!",.defineAnchor "a",.useTag "!"] [] (.comments _ _ (.nil _)) (.some _ _ _ (.bare _ _ _ (.mk _ _ _ ?_ ?_))) (.nil _)
  · exact .blockMap 0 .blockIn 0 v0 v1 v2 v8 [.useTag "!"] [.defineAnchor "a",.useTag "!"]
      (.some _ _ _ (.mk v0 v0 v1 [] [.useTag "!"] ⟨.inline 0 _ _ (.startOfLine _),rfl⟩
        (TCNsProperties.tagFirst v0 v1 v1 [.useTag "!"] [] parent_tag (.none _))))
      (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 1))) (.nil _))
      (.single 0 v2 v2 v8 _ (.zero _) (.implicitKeyEmpty 0 v2 v7 v8 v8 _ key_grammar
        (.mk _ _) (.withComment _ _ _ (.noSep _ _ (.eof 6)) (.nil _))))
  · have h1 : v0.chars.count '-' = 0 := by decide
    have h2 : v0.chars.count '.' = 0 := by decide
    intro pre post h _ _ hf
    rw [h] at h1 h2
    cases hf <;> simp [List.count_append,List.count_cons] at h1 h2

#print axioms full_trace_witness

def expectedTraceB : Bool := match scan input with
  | .ok tokens => decide (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens =
      [.useTag "!",.defineAnchor "a",.useTag "!"])
  | .error _ => false

lemma actual_trace (tokens : Array (Positioned YamlToken)) (hs : scan input = .ok tokens) :
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) := by
  have h : expectedTraceB = true := by native_decide
  unfold expectedTraceB at h
  rw [hs] at h
  simp only [decide_eq_true_eq] at h
  exact h ▸ full_trace_witness

#print axioms actual_trace
end L4YAML.Tests.Guards.CrossLineParentPropertyCorrected
