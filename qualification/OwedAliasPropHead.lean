import OwedAliasTwo
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedPropertyFront
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.StreamAccum
namespace L4YAML.Tests.Guards.OwedAliasPropHead

def noInlineStar (a : SurfPos) : Prop :=
  (a.chars.dropWhile fun c => c == ' ' || c == '\t').head? ≠ some '*'

lemma indent_star_inline {m : Nat} {a b : SurfPos}
    (hi : SIndent m a b) (h : b.chars.head? = some '*') : ¬ noInlineStar a := by
  intro hn
  apply hn
  have hd : a.chars.dropWhile (fun c => c == ' ' || c == '\t') =
      b.chars.dropWhile (fun c => c == ' ' || c == '\t') := by
    clear h hn
    induction hi with
    | zero => rfl
    | succ n rest col s' hp ih => simpa using ih
  rw [hd]
  obtain ⟨cs,col⟩ := b
  cases cs with
  | nil => cases h
  | cons x r =>
    obtain rfl : x = '*' := by simpa using h
    rfl

lemma indented_prop_land {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}
    (hcol : n < a.col) (hinline : noInlineStar a)
    (h : TBlockIndented n c a b e)
    (hs : (skipSep a).chars.head? = some '*') :
    (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ n ≤ (skipSep a).col) := by
  have hq := star_cp hs
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i hl _
    cases hl
    rw [sindent_skip hi, skipSep_stop (by simp [SepStop])] at hq
    obtain ⟨_, _, _, heq, hcp⟩ := hq
    cases heq; exact absurd rfl hcp.2.2.2.1
  | compactMap _ _ m _ s₁ _ _ hi hs' =>
    cases hs'; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    exact ((indent_star_inline hi (hs₁ ▸ hs)) hinline).elim
  | node _ _ _ _ _ hn =>
    rcases node_col (by omega) hn hq with hc | hw
    · exact .inl hc
    · rcases node_land (by omega) hn hq with hc | hl
      · exact .inl hc
      · exact .inr ⟨hl,by omega⟩
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

lemma prop_doc_top_all_markers {s : ScannerState} (hp : (propsOf s).isEmpty = false)
    (hk : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd) :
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

lemma prop_node_land {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event}
    (hp : (propsOf s).isEmpty = false) (h : Node i s a b e)
    (path : ScanPrefix i s)
    (hcol : topWidth s < a.col) (hinline : noInlineStar a)
    (hs : (skipSep a).chars.head? = some '*') :
    (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) ∨ (skipSep b = skipSep a ∧ levelsOf s = []) := by
  have hq := star_cp hs
  have fromC : ∀ {a b e}, (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) →
      (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) ∨ (skipSep b = skipSep a ∧ levelsOf s = []) :=
    fun h => h.imp_right Or.inl
  have bare : ∀ {a b e}, TLBareDocument a b e → Hd CP (skipSep a) → levelsOf s = [] →
      (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) := by
    intro a b e h hq hl
    rcases bare_land h hq with hc | hland
    · exact .inl hc
    · exact .inr ⟨hland,by simp [topWidth,hl]⟩
  cases hpk : parkOf s <;> simp only [Node,hpk,hp,↓reduceIte] at h
  · exact fromC (bare h hq (levels_at_prop_doc path (prop_doc_top_all_markers hp (.inl hpk))))
  · rcases body_cases h with hb | hc
    · exact fromC (bare hb hq (levels_at_prop_doc path (prop_doc_top_all_markers hp (.inr (.inl hpk)))))
    · exact fromC (.inl hc)
  · cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc,rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    obtain ⟨hc',rfl⟩ := hc'
    have hs' : skipSep a₂ = skipSep a := ((sslComments_skip hc).trans (gstar_slComment_skip hc')).symm
    rcases optAny_land hdoc (hs' ▸ hq) with ⟨h1,rfl⟩ | hl
    · exact .inr (.inr ⟨h1.trans hs',levels_at_prop_doc path (prop_doc_top_all_markers hp (.inr (.inr hpk)))⟩)
    · exact .inr (.inl ⟨hl.of_skip hs',by simp [topWidth,levels_at_prop_doc path (prop_doc_top_all_markers hp (.inr (.inr hpk)))]⟩)
  · cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc,rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hd h
    cases h; rename_i a₃ e₃ e₄ he _
    have hs' : skipSep a₁ = skipSep a := by
      rcases hc with hc | hc
      · exact (gstar_slComment_skip hc).symm
      · exact (sslComments_skip hc).symm
    have hd' := dirs_head hd (by cases he.1; exact ⟨_, _, _, rfl, rfl⟩)
    rw [← pct_dash_stop hd', hs'] at hd'
    exact (hq.clash hd' fun _ _ p q => by
      rcases q with q | q
      · exact p.2.2.2.2.2.1 q
      · exact p.2.2.2.1 q).elim
  · split at h
    · exact fromC (indented_prop_land hcol hinline h hs)
    · cases h with
      | left _ _ _ hn =>
        rcases node_col (by omega) hn hq with hc | hw
        · exact .inl hc
        · rcases node_land (by omega) hn hq with hc | hl
          · exact .inl hc
          · exact .inr (.inl ⟨hl,by omega⟩)
      | right _ _ _ hc => exact .inl hc
  · exact fromC (indented_prop_land hcol hinline h hs)
  · exact fromC (indented_prop_land hcol hinline h hs)
  · exact h.elim
  · exact h.elim

lemma inline_star {a b : SurfPos} (h : SSeparateInLine a b)
    (hs : b.chars.head? = some '*') : ¬ noInlineStar a := by
  intro hn
  apply hn
  have hd : a.chars.dropWhile (fun c => c == ' ' || c == '\t') =
      b.chars.dropWhile (fun c => c == ' ' || c == '\t') := by
    clear hn hs
    cases h with
    | startOfLine => rfl
    | whites _ _ hw =>
      cases hw; rename_i h1 h2
      have hstar : ∀ {x y : SurfPos}, GStar SSWhite x y →
          x.chars.dropWhile (fun c => c == ' ' || c == '\t') =
          y.chars.dropWhile (fun c => c == ' ' || c == '\t') := by
        intro x y hz
        induction hz with
        | nil => rfl
        | cons _ _ _ h1 _ ih => cases h1 <;> simpa using ih
      have hr := hstar h2
      cases h1 <;> simpa using hr
  rw [hd]
  obtain ⟨cs,col⟩ := b
  cases cs with
  | nil => cases hs
  | cons x r => obtain rfl : x = '*' := by simpa using hs
                rfl

lemma prop_coll_land {i : String} {s : ScannerState} {a a₁ b : SurfPos} {e : List Event} {m : Nat}
    (hc : SSLComments a a₁)
    (hs : (skipSep a).chars.head? = some '*')
    (hN : topWidth s ≤ (if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else topWidth s + 1))
    (h : TBlockSeqEntries ((if parkOf s = .value ∨ parkOf s = .key then
            (if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else topWidth s + 1)-1
          else (if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else topWidth s + 1)) + m) a₁ b e ∨
      TBlockMapEntries ((if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else topWidth s + 1)+m) a₁ b e) :
    Land a b e ∧ topWidth s ≤ (skipSep a).col := by
  have hsk := (sslComments_skip hc).symm
  have hq := star_cp hs
  rcases h with hseq | hmap
  · obtain ⟨x,hi,hd⟩ := seqEntries_first hseq
    have hstop : SepStop x := by obtain ⟨ch,r,col,rfl,h⟩ := hd; obtain rfl := h.1; simp [SepStop]
    have hskip : skipSep a₁ = x := by rw [sindent_skip hi,skipSep_stop hstop]
    rw [hskip] at hsk
    exact (hq.clash (hsk ▸ hd) fun _ _ p q => p.2.2.2.1 q.1).elim
  · obtain ⟨x,m',ev',hi,he⟩ := mapEntries_first hmap
    have hskip : skipSep a₁ = x := by rw [sindent_skip hi,skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hskip] at hsk
    have hcol0 : a₁.col = 0 := by
      rcases comments_stop hc with h | h | ⟨he,h⟩
      · exact h
      · have : (skipSep a₁).chars.head? = some '*' := (sslComments_skip hc) ▸ hs
        rw [skipSep_stop (by simp [SepStop,h]),h] at this
        cases this
      · rwa [he]
    have hcol := sindent_col hi
    rw [hcol0,Nat.zero_add] at hcol
    obtain ⟨u,k₁,k₂,hk,heq,hv⟩ := entries_key hi hmap (hsk.symm ▸ hq)
    refine ⟨.inr ?_,by rw [←hsk,hcol]; omega⟩
    rw [←hsk]
    exact ⟨u,k₁,k₂,hk,heq,by rw [hcol]; exact hv⟩

lemma prop_head_land {i : String} {s : ScannerState} {b : SurfPos} {e : List Event}
    (path : ScanPrefix i s) (hp : (propsOf s).isEmpty = false)
    (hF : PropFront i s) (hs : (skipSep (surf i s)).chars.head? = some '*')
    (h : BlockHead i s (surf i s) b e) :
    (Land (surf i s) b e ∧ topWidth s ≤ (skipSep (surf i s)).col) ∨
      (skipSep b = skipSep (surf i s) ∧ (b.col = 0 ∨ b.chars = [] ∨ levelsOf s = [])) := by
  have hcp := star_cp hs
  simp only [BlockHead,hp,↓reduceIte] at h
  obtain ⟨hinline,h⟩ := h
  have hcol := hF.1
  have com : ∀ {b}, SSLComments (surf i s) b →
      skipSep b = skipSep (surf i s) ∧ (b.col = 0 ∨ b.chars = [] ∨ levelsOf s = []) := by
    intro b h
    refine ⟨(sslComments_skip h).symm,?_⟩
    rcases comments_stop h with h | h | ⟨he,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (he ▸ h)
  cases h with
  | left _ _ _ hd => exact .inr ⟨(done_skip hd).1,(done_stop hd).imp id Or.inl⟩
  | right _ _ _ h =>
    cases h with
    | left _ _ _ hc =>
      obtain ⟨a₁,a₂,hsep,htab,hnode,hcom⟩ := hc
      have he := sep_det hsep (node_sepStop hnode)
      have htw : topWidth s ≤ a₁.col := by
        by_cases hm : (levelsOf s).isEmpty = true
        · simp [List.isEmpty_iff.mp hm,topWidth]
        · have hge := sep_ge hsep (by simp [hm]; omega)
          simp [hm] at hge; omega
      exact .inl ⟨.inl ⟨_,a₂,he ▸ hnode,hcom⟩,he ▸ htw⟩
    | right _ _ _ h =>
      cases h with
      | left _ _ _ hc =>
        obtain ⟨a₁,m,hcom,hentries⟩ := hc
        have hN : topWidth s ≤ (if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else topWidth s + 1) := by
          split
          · rename_i hpk
            simp [topWidth,hF.2 hpk]
          · omega
        exact .inl (prop_coll_land (i:=i) hcom hs hN hentries)
      | right _ _ _ h =>
        cases h with
        | left _ _ _ hn =>
          rcases prop_node_land hp hn path hcol hinline hs with hc | hl | hnil
          · exact .inr (com hc.1)
          · exact .inl hl
          · exact .inr ⟨hnil.1,.inr (.inr hnil.2)⟩
        | right _ _ _ h =>
          cases h with
          | left _ _ _ hk =>
            cases hk.2; rename_i hsep htail
            cases htail; rename_i hnode _
            have hstar := hs
            rw [sepInLine_skip hsep.1,skipSep_stop (node_sepStop hnode)] at hstar
            exact ((inline_star hsep.1 hstar) hinline).elim
          | right _ _ _ hc => exact (colonVal_clash hc hcp).elim

#print axioms prop_head_land
#print axioms indented_prop_land
#print axioms prop_node_land
#print axioms prop_coll_land
end L4YAML.Tests.Guards.OwedAliasPropHead
