import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
open L4YAML.CharPredicates
open L4YAML L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf

namespace ImplicitKeyAudit

private lemma safe : isNsPlainSafe .blockKey 'a' := by
  change isNsChar 'a'
  unfold isNsChar isLineBreakProp isLineFeedProp isCarriageReturnProp isWhiteSpaceProp
    isSpaceProp isTabProp isPrintableProp
  decide +kernel

private lemma tailRun (n col : Nat) :
    GStar (SNbNsPlainInLineEntry .blockKey)
      ⟨List.replicate n 'a' ++ [':'], col⟩ ⟨[':'], col + n⟩ := by
  induction n generalizing col with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, show col + (n+1) = col+1+n by omega]
    exact .cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ _ _ _ safe (by decide) (by decide))) (ih _)

def source (n : Nat) := 'a' :: (List.replicate n 'a' ++ [':'])

lemma exactSpan (n : Nat) :
    ImplicitKeySpan ⟨source n, 0⟩ ⟨[':'], 1+n⟩ ↔ n < 1024 := by
  simp [ImplicitKeySpan, source]
  omega

lemma key (n : Nat) (h : n < 1024) : TImplicitKey ⟨source n, 0⟩ ⟨[':'], 1+n⟩ [] := by
  exact .yamlKey _ _ _ (SNsPlainOneLine.mk _ _ _ _
    (.nonIndicator _ _ _ _ safe (by unfold isIndicatorProp; decide)) (tailRun n 1)) (.none _) ((exactSpan n).mpr h)

private lemma noMarker (n : Nat) : SForbiddenFree ⟨source n, 0⟩ ⟨[], 1+n+1⟩ := by
  intro pre post h _ _ bad
  have mem : ∀ c ∈ post, c = 'a' ∨ c = ':' := by
    intro c hc
    have hm : c ∈ source n := by
      change source n = pre ++ post at h
      rw [h]
      exact List.mem_append_right _ hc
    simp [source, List.mem_replicate] at hm
    grind
  cases bad with
  | directivesEnd => exact absurd (mem '-' (by simp)) (by decide)
  | documentEnd => exact absurd (mem '.' (by simp)) (by decide)

lemma wholeStream (n : Nat) (h : n < 1024) : TraceOf (String.ofList (source n)) [] := by
  unfold TraceOf
  rw [String.toList_ofList]
  refine ⟨1+n+1, .single _ _ _ _ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ ?_ (noMarker n)))) (.nil _)⟩
  exact .blockMap _ _ 0 _ _ _ _ [] [] (.none _) (.startOfLine _ _ (.nil _))
    (.single _ _ _ _ _ (.zero _) (.implicitKeyEmpty _ _ _ _ _ _ (key n h) (.mk _ _)
      (.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _))))

/-- Covers both constructors, including the alternative JSON-key derivation. -/
lemma necessary {s t : SurfPos} {ev} (h : TImplicitKey s t ev) : ImplicitKeySpan s t := by
  cases h <;> assumption

lemma exactBoundary (n : Nat) :
    (∃ ev, TImplicitKey ⟨source n, 0⟩ ⟨[':'], 1+n⟩ ev) ↔ n < 1024 := by
  constructor
  · rintro ⟨ev, h⟩
    exact (exactSpan n).mp (necessary h)
  · exact fun h => ⟨[], key n h⟩

private lemma lastColon {r : List Char} (n : Nat)
    (h : ':' :: r <:+ List.replicate n 'a' ++ [':']) : r = [] := by
  induction n with
  | zero => simpa [List.suffix_cons_iff] using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.suffix_cons_iff] at h
    exact ih (h.resolve_left (by simp))

private lemma mapBound {n k : Nat} {m : SurfPos} {ev}
    (h : TBlockMapEntry k ⟨source n, 0⟩ m ev) : n < 1024 := by
  rcases entry_cases h with bad | ⟨u, e, hk, hc⟩
  · simp +decide [Hd, IndP, source] at bad <;> grind
  obtain ⟨r, col, rfl, -⟩ := colonAt_shape hc
  have hs : ':' :: r <:+ source n := tImplicitKey_suffix hk
  have hr := lastColon n ((List.suffix_cons_iff.mp hs).resolve_left (by simp))
  subst r
  exact (exactSpan n).mp (necessary hk : ImplicitKeySpan ⟨source n, 0⟩ ⟨[':'], col⟩)

/-- An unbounded plain scalar could stop at the colon but cannot take it as content. -/
private lemma noFlow {n : Nat} {m t : SurfPos} {ev}
    (hn : TFlowNode 0 .flowOut ⟨source n, 0⟩ m ev) (hc : SSLComments m t) : False := by
  have hs : m.chars <:+ source n := tFlowNode_suffix hn
  have hh := comments_sepHead' hc (flowNode_col hn)
  have hem : m.chars = [] := by
    cases h : m.chars with
    | nil => rfl
    | cons ch r =>
      rw [h] at hs
      have hm := hs.mem (a := ch) (by simp)
      simp [source, List.mem_replicate] at hm
      simp [SepHead, h] at hh
      grind
  have stop : BStopAt 0 (skipSep t) := by
    rw [← sslComments_skip hc]
    exact Or.inl (by simp [skipSep, hem, skip])
  have plain : SNsPlain 0 .blockKey ⟨source n, 0⟩ ⟨[':'], 1+n⟩ :=
    SNsPlainOneLine.mk _ _ _ _ (.nonIndicator _ _ _ _ safe
      (by unfold isIndicatorProp; decide)) (tailRun n 1)
  have other : TFlowNode 0 .flowOut ⟨source n, 0⟩ ⟨[':'], 1+n⟩ [] :=
    .content _ _ _ _ _ (.plain _ _ _ _ (plainK .key plain))
  have eq := (flowNode_det_end (Nat.zero_le _) other hn
    (Or.inr ⟨_, .none _, rfl⟩) (Or.inl ⟨_, hc, stop⟩)).1
  rw [← eq] at hem
  contradiction

lemma streamBound {n : Nat} {ev} (h : TraceOf (String.ofList (source n)) ev) : n < 1024 := by
  unfold TraceOf at h
  rw [String.toList_ofList] at h
  obtain ⟨col, stream⟩ := h
  obtain ⟨a, pref, cont⟩ := stream_chain stream
  have head := chain_head docDet (cont (.nil false _)) rfl
  have start : skipSep a = ⟨source n, 0⟩ := by
    cases pref with
    | comments _ _ g => rw [← gstar_slComment_skip g]; simp +decide [source, skipSep, skip]
  rw [start] at head
  cases head with
  | done h _ => simp [source] at h
  | suffix _ _ _ h _ _ => have bad := (suffix_hd h).2; simp +decide [Hd, source] at bad
  | explicit _ _ _ h _ _ => have bad := (explicit_hd h).2; simp +decide [Hd, source] at bad
  | directive _ _ _ h _ _ => have bad := dirDoc_hd h; simp +decide [Hd, source] at bad
  | bare s m e _ he hd ht _ nf _ =>
    cases hd with
    | mk _ _ _ node _ =>
      have shape := node_shape (Nat.zero_le _) node
      unfold NodeShape at shape
      rw [he] at shape
      rcases shape with ⟨hc, -⟩ | ⟨-, _, hn, hc⟩ | body | ⟨-, _, _, _, hp, -⟩
      · apply False.elim
        apply nf
        rw [← he, sslComments_skip hc]
        exact chain_follow ht rfl rfl
      · exact (noFlow hn hc).elim
      · rcases body with ⟨-, sc, -⟩ | ⟨_, _, -, -, i, seq⟩ | ⟨_, _, -, -, i, map⟩
        · have bad := scl_head sc
          simp +decide [Hd, BarP, source] at bad
        · have bad := seq_head_at i seq
          simp +decide [Hd, IndP, source] at bad <;> grind
        · obtain ⟨_, _, entry⟩ := map_entry_at i map
          exact mapBound entry
      · have bad := props_hd hp
        simp +decide [Hd, PropP, source] at bad

theorem wholeLanguage (n : Nat) :
    ((∃ ev, TraceOf (String.ofList (source n)) ev) ∧
      TraceWellFormed (String.ofList (source n))) ↔ n < 1024 := by
  constructor
  · rintro ⟨⟨_, h⟩, -⟩
    exact streamBound h
  · intro h
    refine ⟨⟨[], wholeStream n h⟩, ?_⟩
    intro e he
    rw [traceOf_det he (wholeStream n h)]
    exact True.intro

#print axioms wholeLanguage
#print axioms streamBound
end ImplicitKeyAudit
