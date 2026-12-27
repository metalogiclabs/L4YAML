import L4YAML.Proofs.Serialization.TraceOf.Document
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

#print axioms exactBoundary
#print axioms wholeStream
end ImplicitKeyAudit
