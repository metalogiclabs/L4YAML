import GrammarTagLexical
import L4YAML.Proofs.Production.Acceptance.Properties
import GrammarStreamClosure
open L4YAML.Proofs.ScalarCoupling
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.StructureProduction
namespace L4YAML.Tests.Guards.StreamTag

lemma maximum_char {q : SurfPos} {P : Char → Prop} (h : GNot (GChar P) q) :
    ∀ c, q.chars.head?=some c → ¬P c := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp
  | cons c cs =>
    intro d hd
    cases hd
    exact gnot_head h

lemma word_split {q r : SurfPos} (h : GStar (GChar isTagCharProp) q r)
    (hm : GNot (GChar isTagCharProp) r) (ht : TagStop r) :
    ∃ a, GStar (GChar isWordCharProp) q a ∧
      (∀ c, a.chars.head? = some c → ¬ isWordCharProp c ∧ c ≠ '!') ∧ GStar (GChar isTagCharProp) a r := by
  induction h with
  | nil q =>
    refine ⟨_,.nil _,?_,.nil _⟩
    intro c hc
    refine ⟨fun hh => maximum_char hm c hc (word_tag hh),?_⟩
    unfold TagStop at ht
    cases he : q.chars with
    | nil => rw [he] at hc; cases hc
    | cons d cs => rw [he] at hc ht; cases hc; exact ht.1
  | cons _ _ _ hx hs ih =>
    cases hx with
    | mk c rest col hh =>
      by_cases hw : isWordCharProp c
      · obtain ⟨_,h1,h2,h3⟩ := ih hm ht
        exact ⟨_,.cons _ _ _ (.mk _ _ _ hw) h1,h2,h3⟩
      · refine ⟨_,.nil _,?_,.cons _ _ _ (.mk _ _ _ hh) hs⟩
        intro d hd; cases hd; exact ⟨hw,fun h => by subst c; exact not_tag_bang hh⟩

lemma accepted {q r : SurfPos} (h : SCNsTagProperty q r) (ht : TagStop r) : TagOk q r := by
  cases h with
  | verbatim => exact .verbatim _ _ _ _ _ ‹GLit '<' _ _› ‹GPlus (GChar isUriCharProp) _ _› ‹GLit '>' _ _› ‹UriEscapes _ _›
  | secondary => rename_i hs hm he; exact .secondary _ _ _ hs (maximum_char hm) he
  | named => rename_i hw hb hs hm he; exact .named _ _ _ _ _ hw hb hs (maximum_char hm) he
  | nonSpecific rest col hm =>
    obtain ⟨_,h1,h2,h3⟩ := word_split (.nil _) hm ht
    refine .primary _ _ _ _ h1 h2 h3 (maximum_char hm) ?_ ⟨[],rfl,rfl⟩
    cases rest <;> simp [TagStop] at ht ⊢; exact ht.2
  | primary rest col _ hg hm he =>
    obtain ⟨_,h1,h2,h3⟩ := word_split (GPlus_toGStar hg) hm ht
    refine .primary _ _ _ _ h1 h2 h3 (maximum_char hm) ?_ he
    intro hl; cases rest <;> cases hl; exact not_tag_lt (gplus_head hg)

theorem good {s : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr s q)
    (h : SCNsTagProperty q r) (ht : TagStop r) :
    (∃ t, scanTag s=.ok t) ∧ propertyScanEscapesOk (scanTag s)=true := by
  have ok := accepted h ht
  obtain ⟨t, _, _, he, _, _⟩ := scanTag_accepts s hc ok
  exact ⟨⟨t, he⟩, GrammarTagLexical.native_tag_escapes_ok s hc ok⟩

#print axioms good
end L4YAML.Tests.Guards.StreamTag
