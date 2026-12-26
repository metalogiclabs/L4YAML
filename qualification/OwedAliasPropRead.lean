import OwedAliasPropHead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StepFacts
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasPropHead
namespace L4YAML.Tests.Guards.OwedAliasPropRead

theorem alias_prop_read : AliasPropRead := by
  intro i s s' path hstep hf hp hC hq hF hFacts
  obtain ⟨hf',hp',hpk',ha,hExplicit,hL,hok',hcol'⟩ := hFacts
  have hE : ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width :=
    fun l _ => hExplicit l.width
  have hK : ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col :=
    fun _ _ _ _ _ _ => ⟨hok',hcol'⟩
  have hcp := star_cp hq
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  -- behind the step: a finished node's head
  have head' : ∀ {x e}, (Done ((charBefore i s'.offset).any fun c => c == ' ' || c == '\t') (surf i s') x e ∨
      (keyOk s' = true ∧ ColonVal s'.simpleKey.pos.col (surf i s') x e)) → OwedStatement.Head i s' (surf i s') x e := by
    intro x e h
    simp only [OwedStatement.Head, hf', ↓reduceIte, BlockHead, hp', hpk']
    rcases h with h | h
    · exact .left _ _ _ h
    · exact .right _ _ _ h
  -- the alias as a node of the park's production, or as the first key of a mapping it opens
  have landed : ∀ {m e}, Land (surf i s) m e → ∃ e', OwedStatement.Head i s' (surf i s') m e' := by
    rintro m e (⟨n, m₀, hn, hc⟩ | ⟨u, k₁, k₂, hk, -, hcv⟩)
    · obtain rfl := alias_det (alias_of_node hn hq) ha
      refine ⟨[], head' (.inl ⟨rfl, .inr (.inl hc), ?_⟩)⟩
      rcases comments_stop hc with h | h | ⟨h, h'⟩
      · by_cases hm : m = surf i s'
        · exact .inr (.inr (hm ▸ h))
        · exact .inl hm
      · by_cases hm : m = surf i s'
        · exact .inr (.inl (hm ▸ h))
        · exact .inl hm
      · exact .inr (.inr h')
    · obtain ⟨q', hq', ho⟩ := alias_of_key hk hq
      obtain rfl := alias_det hq' ha
      cases hcv; rename_i u₁ x₁ x₂ hl hrest
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      exact ⟨_, head' (.inr ⟨hok, by
        rw [hcol]
        exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ hrest⟩)⟩
  -- read by the park's production at the top level's column or right of it: the cut keeps every level
  have land : Land (surf i s) m e₁ → topWidth s ≤ (skipSep (surf i s)).col → Cursor i s' := fun hl hw => by
    obtain ⟨e'', hh⟩ := landed hl
    have hkeep : levelsOf s' = levelsOf s := hL.trans (cut_top _ hw)
    refine ⟨fin, _, TSeq.mk _ _ _ _ _ hh (TSeq.mk _ _ _ e₃ _ ?_ hR), hfin⟩
    rw [hkeep, tails_congr_on _ (hkeep ▸ hE)]; exact hTl
  -- the alias as the next key of an open mapping, where the park's production reads nothing and ends at a
  -- line start: the mapping's level stands at the alias's column, and the cut stops at it or above it
  have tail : skipSep m = skipSep (surf i s) → (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = []) → Cursor i s' := by
    intro hsk hst
    have hcm : Hd CP (skipSep m) := hsk ▸ hcp
    rcases tails_key (levelsOf s) hTl hcm with ⟨rfl, -⟩ |
      ⟨pre, l, post, m₁, m₂, k₁, k₂, k₃, hls, hseq, hind, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost⟩
    · have h1 := rest_land hR hcm
      rw [skipSep_stop (s := fin) (by simp [SepStop, hfin])] at h1
      obtain ⟨_, _, _, h2, -⟩ := hcm
      rw [h1, h2] at hfin; cases hfin
    · rw [hsk] at hind hk
      have hw : l.width = (skipSep (surf i s)).col := by
        rcases hst with h | h | h
        · have := sindent_col hind; omega
        · have h0 := skipSep_stop (s := m) (by simp [SepStop, h])
          rw [hsk] at h0
          rw [h0, h] at hq; cases hq
        · simp [h] at hls
      obtain ⟨pre', hcut⟩ := cut_keep (k := (skipSep (surf i s)).col) (l := l) (post := post) (by omega) pre
      have hls' : levelsOf s' = pre' ++ l :: post := by rw [hL, hls, hcut]
      obtain ⟨q', hq', ho⟩ := alias_of_key hk hq
      obtain rfl := alias_det hq' ha
      cases hcv; rename_i u₁ y₁ y₂ hl hval
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      have hkv : ColonVal s'.simpleKey.pos.col (surf i s') m₂ ([] ++ (y₂ ++ k₂)) := by
        rw [hcol, ← hw]; exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ (.mk _ _ _ _ _ hval hmt)
      have hpost' : Tails i s' post m₂ b k₃ := by
        rw [tails_congr_on post fun x hx => hE x (by rw [hls']; simp [hx])]; exact hpost
      have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
        rw [hls']; exact tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) hpost')
      exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head' (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head,hf,↓reduceIte] at hH
  rcases prop_head_land path hp hF hq hH with ⟨hl,hw⟩ | ⟨hs,hst⟩
  · exact land hl hw
  · exact tail hs hst

#print axioms alias_prop_read
end L4YAML.Tests.Guards.OwedAliasPropRead
