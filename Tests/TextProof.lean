import L4YAML.Proofs.Serialization.TraceOf.Document
open L4YAML L4YAML.CharPredicates L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
namespace TextAudit

theorem scannerCharacter (c : Char) : isNbCharBool c = true ↔ isCommentTextChar c := by
  simp [isCommentTextChar, isNbChar, isNbCharBool, isPrintable_iff, ← isLineBreak_iff, and_assoc]

private theorem readBody {s t : SurfPos} (h : GStar SCommentChar s t) :
    ∀ c ∈ s.chars, c ∈ t.chars ∨ isNbChar c := by
  induction h with
  | nil => exact fun c hc => Or.inl hc
  | cons _ _ _ step _ ih =>
    cases step with
    | mk ch rest col ok =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact Or.inr ok
      · exact ih c h

private theorem writeBody (cs : List Char) (col : Nat) (ok : ∀ c ∈ cs, isNbChar c) :
    GStar SCommentChar ⟨cs,col⟩ ⟨[],col + cs.length⟩ := by
  induction cs generalizing col with
  | nil => exact .nil _
  | cons c cs ih =>
    rw [List.length_cons, show col + (cs.length+1) = col + 1 + cs.length by omega]
    exact .cons _ _ _ (.mk _ _ _ (ok c (by simp))) (ih _ fun d h => ok d (by simp [h]))

theorem commentExactly (cs : List Char) (col : Nat) :
    (∃ k, SCNbCommentText ⟨'#' :: cs, col⟩ ⟨[],k⟩) ↔ cs.all isNbCharBool = true := by
  simp only [List.all_eq_true, scannerCharacter]
  constructor
  · rintro ⟨k,h⟩ c mem
    cases h with
    | mk _ _ _ run => exact (readBody run c mem).resolve_left (by simp)
  · intro ok
    exact ⟨_, .mk _ _ _ (writeBody cs _ ok)⟩

theorem validCommentStream (cs : List Char) (ok : cs.all isNbCharBool = true) :
    TraceOf (String.ofList ('#' :: cs)) [] := by
  obtain ⟨k,h⟩ := (commentExactly cs 0).mpr ok
  unfold TraceOf
  rw [String.toList_ofList]
  exact ⟨k, .single _ _ _ _ [] [] (.comments _ _ (.cons _ _ _
    (.mk _ _ _ _ (.startOfLine _) (.some _ _ h) (.eof _)) (.nil _))) (.none _) (.nil _)⟩

theorem forbidden : ¬ isCommentTextChar '\x01' ∧ ¬ isCommentTextChar '\uFEFF' := by
  rw [← scannerCharacter, ← scannerCharacter]
  decide +kernel

/-- A local tag prefix starts with !. A global one starts with a tag
    character. Percent triplets are checked separately on the entire run. -/
theorem tagStart (cs : List Char) :
    (cs.head?.any fun c => c == '!' || isTagCharBool c) = true ↔
      ∃ c rest, cs = c :: rest ∧ isUriCharProp c ∧ ¬ isFlowIndicatorProp c := by
  cases cs with
  | nil => simp
  | cons c rest =>
    simp only [List.head?_cons, Option.any_some, Bool.or_eq_true, beq_iff_eq, isTagChar_iff,
      isTagCharProp, List.cons.injEq]
    constructor
    · rintro (rfl | ⟨hu, -, hf⟩)
      · exact ⟨_, _, ⟨rfl,rfl⟩, Or.inr (by simp), by unfold isFlowIndicatorProp; decide⟩
      · exact ⟨_, _, ⟨rfl,rfl⟩, hu, hf⟩
    · rintro ⟨_, _, ⟨rfl,rfl⟩, hu, hf⟩
      by_cases h : c = '!'
      · exact Or.inl h
      · exact Or.inr ⟨hu, h, hf⟩

#print axioms scannerCharacter
#print axioms commentExactly
#print axioms validCommentStream
#print axioms forbidden
#print axioms tagStart
end TextAudit
