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

lemma key (n : Nat) : TImplicitKey ⟨source n, 0⟩ ⟨[':'], 1+n⟩ [] := by
  exact .yamlKey _ _ _ (SNsPlainOneLine.mk _ _ _ _
    (.nonIndicator _ _ _ _ safe (by unfold isIndicatorProp; decide)) (tailRun n 1)) (.none _)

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

lemma wholeStream (n : Nat) : TraceOf (String.ofList (source n)) [] := by
  unfold TraceOf
  rw [String.toList_ofList]
  refine ⟨1+n+1, .single _ _ _ _ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ ?_ (noMarker n)))) (.nil _)⟩
  exact .blockMap _ _ 0 _ _ _ _ [] [] (.none _) (.startOfLine _ _ (.nil _))
    (.single _ _ _ _ _ (.zero _) (.implicitKeyEmpty _ _ _ _ _ _ (key n) (.mk _ _)
      (.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _))))

lemma firstExcess (n : Nat) : 1024 < (source n).length - 1 ↔ 1024 ≤ n := by
  simp [source]
  omega

/-- Both conjuncts of the language recognized in §7.7 hold. No scanner premise. -/
lemma acceptedByGrammar (n : Nat) :
    (∃ ev, TraceOf (String.ofList (source n)) ev) ∧
    TraceWellFormed (String.ofList (source n)) := by
  refine ⟨⟨[], wholeStream n⟩, ?_⟩
  intro ev h
  rw [traceOf_det h (wholeStream n)]
  exact True.intro

/-- The input is a nonempty run of a's and one colon. -/
lemma shortestInFamily :
    (source 1024).length = 1026 ∧
    (∀ n, 1024 < (source n).length - 1 → (source 1024).length ≤ (source n).length) := by
  simp only [source, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
  constructor
  · trivial
  · intro n h; omega

#print axioms acceptedByGrammar
#print axioms shortestInFamily
#print axioms wholeStream
#print axioms firstExcess
end ImplicitKeyAudit
