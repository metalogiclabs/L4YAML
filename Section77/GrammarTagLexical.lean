import GrammarPropertyLexical
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarPropertyLexical
open L4YAML.Proofs.StructureProduction
namespace L4YAML.Tests.Guards.GrammarTagLexical

/-- Split the exact original tag run at its maximal word prefix, matching
    the native named/primary tag dispatch. No reconstruction from emitted
    string text or assumed maximal native landing is used. -/
lemma split_word {q r : SurfPos} (h : GStar (GChar isTagCharProp) q r) :
    ∃ a, GStar (GChar isWordCharProp) q a ∧ GStar (GChar isTagCharProp) a r ∧
      (a=r ∨ ∃ c, a.chars.head?=some c ∧ ¬isWordCharProp c ∧ isTagCharProp c) := by
  induction h with
  | nil => exact ⟨_,.nil _,.nil _,.inl rfl⟩
  | cons q a r h1 ht ih =>
    cases h1 with
    | mk c rest col hc =>
      by_cases hw : isWordCharProp c
      · obtain ⟨a,hp,hs,hh⟩ := ih
        exact ⟨a,.cons _ _ _ (.mk _ _ _ hw) hp,hs,hh⟩
      · exact ⟨_,.nil _,.cons _ _ _ (.mk _ _ _ hc) ht,.inr ⟨c,rfl,hw,hc⟩⟩

lemma tag_stop_head {r : SurfPos} (h : TagStop r) : ∀ c, r.chars.head?=some c → c≠'!' ∧ c≠'<' := by
  intro c hc
  cases r with | mk cs col =>
    cases cs with
    | nil => cases hc
    | cons d ds => simp at hc; subst d; exact h

theorem original_tag_ok {q r : SurfPos} (h : SCNsTagProperty q r) (hs : TagStop r) : TagOk q r := by
  cases h with
  | verbatim rest col s1 s2 f hl huri hr hesc =>
    exact .verbatim _ _ _ _ _ hl huri hr hesc
  | secondary rest col f hrun hmax hesc =>
    exact .secondary _ _ _ hrun (gnot_max hmax) hesc
  | named rest col s1 s2 f hhandle hl hrun hmax hesc =>
    exact .named _ _ _ _ _ hhandle hl hrun (gnot_max hmax) hesc
  | nonSpecific rest col hmax =>
    refine .primary _ _ _ _ (.nil _) ?_ (.nil _) (gnot_max hmax) ?_ ?_
    · intro c hc
      exact ⟨fun hw => gnot_max hmax c hc (word_tag hw),(tag_stop_head hs c hc).1⟩
    · intro hc; exact (tag_stop_head hs '<' hc).2 rfl
    · exact ⟨[],by simp,by decide⟩
  | primary rest col f hrun hmax hesc =>
    obtain ⟨a,hw,ht,ha⟩ := split_word (GPlus_toGStar hrun)
    refine .primary _ _ a _ hw ?_ ht (gnot_max hmax) (plus_head_not hrun (by decide)) hesc
    intro c hc
    rcases ha with rfl|⟨d,hd,hn,ht⟩
    · exact ⟨fun hw => gnot_max hmax c hc (word_tag hw),(tag_stop_head hs c hc).1⟩
    · have he := Option.some.inj (hc.symm.trans hd)
      subst c
      exact ⟨hn,ht.2.1⟩


lemma suffix_escape_run {sc t : ScannerState} {q r : SurfPos} {acc out : String} {fuel : Nat}
    (hq : ScannerSurfCorr sc q) (hr : ScannerSurfCorr t r)
    (heq : collectTagSuffixLoop sc acc fuel=(out,t))
    (he : UriEscapes (acc.toList++q.chars) r.chars) : uriEscapesOk out.toList=true := by
  obtain ⟨z,L,hcorr,hspan,hout⟩ := collectTagSuffixLoop_run fuel sc q acc hq
  rw [heq] at hcorr hout
  simp only at hcorr hout
  obtain rfl := ScannerSurfCorr_unique hcorr hr
  obtain ⟨run,hrun,hok⟩ := he
  have heq' : acc.toList++L=run := List.append_cancel_right (by
    calc
      (acc.toList++L)++z.chars = acc.toList++(L++z.chars) := List.append_assoc _ _ _
      _ = acc.toList++q.chars := by rw [←hspan]
      _ = run++z.chars := hrun)
  rw [hout,heq']; exact hok

lemma shorthand_run {sc t : ScannerState} {q r : SurfPos} {acc out : String} {fuel : Nat}
    (hq : ScannerSurfCorr sc q) (hr : ScannerSurfCorr t r)
    (heq : collectTagSuffixLoop sc acc fuel=(out,t))
    (he : ShorthandSuffix (acc.toList++q.chars) r.chars) : (!out.toList.isEmpty && uriEscapesOk out.toList)=true := by
  obtain ⟨z,L,hcorr,hspan,hout⟩ := collectTagSuffixLoop_run fuel sc q acc hq
  rw [heq] at hcorr hout
  simp only at hcorr hout
  obtain rfl := ScannerSurfCorr_unique hcorr hr
  obtain ⟨run,hrun,hok⟩ := he
  have heq' : acc.toList++L=run := List.append_cancel_right (by
    calc
      (acc.toList++L)++z.chars = acc.toList++(L++z.chars) := List.append_assoc _ _ _
      _ = acc.toList++q.chars := by rw [←hspan]
      _ = run++z.chars := hrun)
  rw [hout,heq']; exact hok

lemma verbatim_escape_run {sc t : ScannerState} {q a r : SurfPos} {out : String} {fuel : Nat}
    (hq : ScannerSurfCorr sc q) (hr : ScannerSurfCorr t r)
    (heq : collectVerbatimTagLoop sc "" fuel=(out,true,t))
    (hl : GLit '>' a r) (he : UriEscapes q.chars a.chars) : uriEscapesOk out.toList=true := by
  obtain ⟨z,L,hcorr,hout,hspan⟩ := collectVerbatimTagLoop_run fuel sc q "" hq
  rw [heq] at hcorr hout hspan
  simp only at hcorr hout hspan
  obtain rfl := ScannerSurfCorr_unique hcorr hr
  have ha : a.chars='>'::z.chars := by cases hl; rfl
  obtain ⟨run,hrun,hok⟩ := he
  have heq' : L=run := List.append_cancel_right (by
    calc
      L++a.chars = L++'>'::z.chars := by rw [ha]
      _ = q.chars := (hspan trivial).symm
      _ = run++a.chars := hrun)
  simpa [hout,heq'] using hok

/-- Exact character provenance for the emitted suffix in all four tag forms.
    The native URI check reads precisely the source grammar's escape run. -/
theorem native_tag_escapes_ok (sc : ScannerState) {sp sp' : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hder : TagOk sp sp') :
    propertyScanEscapesOk (scanTag sc)=true := by
  cases hder with
  | verbatim rest col s₁ s₂ s' hlt huri hgt hesc =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    cases hlt with
    | mk rest₂ _ =>
      have hpk₁ := (peek_of_corr hadv₁).1
      have hadv₂ := advance_corr hadv₁ (by decide) (by decide)
      have hfuel := fuel_of_corr hadv₂
      have hlt := GPlus_length_lt huri
      obtain ⟨sc', uri', heq, hcorr', hk, hlen⟩ :=
        collectVerbatimTagLoop_accepts (GPlus_toGStar huri) hgt sc.advance.advance ""
          (sc.currentPos.offset + sc.advance.inputEnd - sc.advance.advance.offset) hadv₂
          (by have := (keeps_advance sc).2.1; have := (keeps_advance sc.advance).2.1; omega)
      have hne : uri'.isEmpty = false := by
        dsimp only at hlen hlt
        simp only [String.length_empty, Nat.zero_add] at hlen
        cases hn : uri'.isEmpty
        · rfl
        · have : uri'.length = 0 := by simpa [String.isEmpty_iff] using hn
          omega
      have he := verbatim_escape_run hadv₂ hcorr' heq hgt hesc
      simp [scanTag,hpk₁,scanVerbatimTag,heq,hne,Functor.map,Except.map,propertyScanEscapesOk,tagPayloadOk,ScannerState.emitAt,he,show "!!".length = 2 by decide,show "!".length = 1 by decide,show ∀ n : Nat, 1 < 1 + n + 1 by omega]
  | secondary srest col s' hsuf hmax hesc =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hpk₁ := (peek_of_corr hadv₁).1
    have hadv₂ := advance_corr hadv₁ (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₂
    obtain ⟨sc', suf', heq, hcorr', hk⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax sc.advance.advance ""
        (sc.currentPos.offset + sc.advance.inputEnd - sc.advance.advance.offset) hadv₂
        (by have := (keeps_advance sc).2.1; have := (keeps_advance sc.advance).2.1
            dsimp only at hfuel ⊢; omega)
    have he := shorthand_run hadv₂ hcorr' heq (by simpa using hesc)
    simp [scanTag,hpk₁,scanSecondaryTag,heq,propertyScanEscapesOk,tagPayloadOk,ScannerState.emitAt,he,show "!!".length = 2 by decide,show "!".length = 1 by decide,show ∀ n : Nat, 1 < 1 + n + 1 by omega]
  | named rest col s₁ s₂ s' hhand hbang hsuf hmax hesc =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₁
    obtain ⟨sc₁, chars', heq₁, hcorr₁, hk₁⟩ :=
      collectTagHandleLoop_accepts_bang (GPlus_toGStar hhand) hbang sc.advance ""
        (sc.inputEnd - sc.advance.offset) hadv₁ (by have := (keeps_advance sc).2.1; omega)
    have hfuel₂ := fuel_of_corr hcorr₁
    have hie₁ : sc₁.inputEnd = sc.inputEnd := by
      have h1 := hk₁.2.1; have h2 := (keeps_advance sc).2.1; omega
    obtain ⟨sc₂, suf', heq₂, hcorr₂, hk₂⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax sc₁ "" (sc.inputEnd - sc₁.offset) hcorr₁ (by omega)
    have hpk₁ : ∃ c, sc.advance.peek? = some c ∧ c ≠ '<' ∧ c ≠ '!' := by
      cases hhand with
      | mk _ _ hstep _ =>
        cases hstep with
        | mk c _ _ hc => exact ⟨c, (peek_of_corr hadv₁).1, wordChar_ne_lt_bang hc⟩
    obtain ⟨c, hpk₁, hne₁, hne₂⟩ := hpk₁
    have he := shorthand_run hcorr₁ hcorr₂ heq₂ (by simpa using hesc)
    simp [scanTag,hpk₁,hne₁,hne₂,scanNamedTag,heq₁,heq₂,propertyScanEscapesOk,tagPayloadOk,ScannerState.emitAt,he,show "!!".length = 2 by decide,show "!".length = 1 by decide,show ∀ n : Nat, 1 < 1 + n + 1 by omega]
  | primary rest col s₁ s' hhand hmax hsuf hmax₂ hlt hesc =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₁
    obtain ⟨sc₁, chars', heq₁, hcorr₁, hk₁⟩ :=
      collectTagHandleLoop_accepts_open hhand hmax sc.advance ""
        (sc.inputEnd - sc.advance.offset) hadv₁ (by have := (keeps_advance sc).2.1; omega)
    have hfuel₂ := fuel_of_corr hcorr₁
    have hie₁ : sc₁.inputEnd = sc.inputEnd := by
      have h1 := hk₁.2.1; have h2 := (keeps_advance sc).2.1; omega
    obtain ⟨sc₂, suf', heq₂, hcorr₂, hk₂⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax₂ sc₁ chars' (sc.inputEnd - sc₁.offset) hcorr₁ (by omega)
    obtain ⟨z,W,hcorrW,hcharsW,hspanW⟩ := collectTagHandleLoop_run
      (sc.inputEnd-sc.advance.offset) sc.advance _ "" hadv₁
    rw [heq₁] at hcorrW hcharsW hspanW
    simp only at hcorrW hcharsW hspanW
    obtain rfl := ScannerSurfCorr_unique hcorrW hcorr₁
    have hspan := hspanW trivial
    have he := suffix_escape_run hcorr₁ hcorr₂ heq₂ (by simpa [hcharsW,←hspan] using hesc)
    cases rest with
    | nil =>
      have hpk₁ := peek_none_of_corr hadv₁
      simp [scanTag,hpk₁,scanNamedTag,heq₁,heq₂,propertyScanEscapesOk,tagPayloadOk,ScannerState.emitAt,he,show "!!".length = 2 by decide,show "!".length = 1 by decide,show ∀ n : Nat, 1 < 1 + n + 1 by omega]
    | cons c tl =>
      have hpk₁ := (peek_of_corr hadv₁).1
      have hne₁ : c≠'<' := by intro e; subst e; exact hlt rfl
      have hne₂ : c≠'!' := by
        cases hhand with
        | nil _ => exact (hmax c rfl).2
        | cons _ _ _ hstep _ => cases hstep with | mk _ _ _ hc => exact (wordChar_ne_lt_bang hc).2
      simp [scanTag,hpk₁,hne₁,hne₂,scanNamedTag,heq₁,heq₂,propertyScanEscapesOk,tagPayloadOk,ScannerState.emitAt,he,show "!!".length = 2 by decide,show "!".length = 1 by decide,show ∀ n : Nat, 1 < 1 + n + 1 by omega]

theorem original_tag_escapes {p : ScannerState} {q r : SurfPos}
    (hq : ScannerSurfCorr p q) (h : SCNsTagProperty q r) (hs : TagStop r) :
    propertyScanEscapesOk (scanTag p)=true := native_tag_escapes_ok p hq (original_tag_ok h hs)

#print axioms original_tag_escapes
#print axioms original_tag_ok
end L4YAML.Tests.Guards.GrammarTagLexical
