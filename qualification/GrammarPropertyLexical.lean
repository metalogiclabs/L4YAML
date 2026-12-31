import L4YAML.Proofs.Production.Acceptance.Properties
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
namespace L4YAML.Tests.Guards.GrammarPropertyLexical

lemma gnot_max {P : Char → Prop} {q : SurfPos} (h : GNot (GChar P) q) :
    ∀ c, q.chars.head?=some c → ¬P c := by
  intro c hc hp
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => cases hc
  | cons d rest =>
    simp at hc; subst d
    exact h _ (GChar.mk _ _ _ hp)

lemma native_anchor_ok {p : ScannerState} {q r : SurfPos}
    (hq : ScannerSurfCorr p q) (h : SCNsAnchorProperty q r) :
    ∃ t, scanAnchorOrAlias p true=.ok t := by
  cases h with
  | mk rest col f hname hmax =>
    obtain ⟨t,name,hr,_,_⟩ := scanAnchorOrAlias_accepts p true hq
      (GLit.mk (ch:='&') rest col) hname (gnot_max hmax) (by decide) (by decide)
    exact ⟨t,hr⟩

lemma native_alias_ok {p : ScannerState} {q r : SurfPos}
    (hq : ScannerSurfCorr p q) (h : SCNsAliasNode q r) :
    ∃ t, scanAnchorOrAlias p false=.ok t := by
  cases h with
  | mk rest col f hname hmax =>
    obtain ⟨t,name,hr,_,_⟩ := scanAnchorOrAlias_accepts p false hq
      (GLit.mk (ch:='*') rest col) hname (gnot_max hmax) (by decide) (by decide)
    exact ⟨t,hr⟩

lemma plus_head_not {P : Char → Prop} {q r : SurfPos} {c : Char}
    (h : GPlus (GChar P) q r) (hn : ¬P c) : q.chars.head?≠some c := by
  intro he
  cases h with
  | mk _ _ h1 _ =>
    cases h1
    simp at he; subst c
    exact hn (by assumption)

lemma native_tag_ok {p : ScannerState} {q r : SurfPos}
    (hq : ScannerSurfCorr p q) (h : SCNsTagProperty q r) (hs : TagStop r) :
    ∃ t, scanTag p=.ok t := by
  have no_open : ∀ rest col, ScannerSurfCorr p ⟨'!'::rest,col⟩ →
      rest.head?≠some '<' → ∃ t, scanTag p=.ok t := by
    intro rest col hcorr hn
    have ha := advance_corr hcorr (by decide : '!'≠'\n') (by decide : '!'≠'\r')
    have hpeek : p.advance.peek?≠some '<' := by rw [peek_eq_head_of_corr ha]; exact hn
    unfold scanTag
    simp only []
    split
    · contradiction
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  cases h with
  | verbatim rest col s1 s2 f hl huri hr hesc =>
    obtain ⟨t,handle,suf,hscan,_,_⟩ := scanTag_accepts p hq (.verbatim _ _ _ _ _ hl huri hr hesc)
    exact ⟨t,hscan⟩
  | secondary rest col f hrun hmax hesc =>
    exact no_open _ _ hq (by simp)
  | named rest col s1 s2 f hhandle hl hrun hmax hesc =>
    exact no_open _ _ hq (plus_head_not hhandle (by decide))
  | nonSpecific rest col hmax =>
    apply no_open _ _ hq
    cases rest with
    | nil => simp
    | cons c cs => simpa [TagStop] using hs.2
  | primary rest col f hrun hmax hesc =>
    exact no_open _ _ hq (plus_head_not hrun (by decide))

#print axioms native_anchor_ok
#print axioms native_alias_ok
#print axioms native_tag_ok
end L4YAML.Tests.Guards.GrammarPropertyLexical
