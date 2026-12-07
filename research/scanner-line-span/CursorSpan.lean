module
public import L4YAML.Proofs.Coupling.CouplingBridge
public import L4YAML.Proofs.Foundation.SurfaceSpan
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan

/-- Character consumption of an actual scanner operation. Equal endpoint
lines imply that its consumed source characters contain no line break.
The quantified prefix is an input/offset projection, not a stored history. -/
def Motion (a b : ScannerState) : Prop :=
  a.input = b.input ∧ a.inputEnd = b.inputEnd ∧ a.line ≤ b.line ∧
  ∀ pre rest, a.input.toList = pre ++ rest → listByteSize pre = a.offset →
    a.inputEnd = a.input.utf8ByteSize →
    ∃ used tail, rest = used ++ tail ∧
      b.offset = listByteSize (pre ++ used) ∧
      (a.line = b.line → ∀ c ∈ used, ¬ isLineBreakProp c)

lemma Motion.of_coordinates {a b : ScannerState}
    (input : a.input = b.input) (ending : a.inputEnd = b.inputEnd)
    (offset : a.offset = b.offset) (line : a.line = b.line) : Motion a b := by
  refine ⟨input,ending,by omega,?_⟩
  intro pre rest split atOffset _
  exact ⟨[],rest,rfl,by simpa using offset.symm.trans atOffset.symm,by simp⟩

lemma Motion.refl (a : ScannerState) : Motion a a := .of_coordinates rfl rfl rfl rfl

lemma Motion.trans {a b c : ScannerState} (ab : Motion a b) (bc : Motion b c) : Motion a c := by
  refine ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,Nat.le_trans ab.2.2.1 bc.2.2.1,?_⟩
  intro pre rest split atOffset endAt
  obtain ⟨used,tail,splitAB,atB,noBreakAB⟩ := ab.2.2.2 pre rest split atOffset endAt
  have splitB : b.input.toList = (pre ++ used) ++ tail := by
    rw [← ab.1,split,splitAB,List.append_assoc]
  obtain ⟨more,last,splitBC,atC,noBreakBC⟩ := bc.2.2.2 (pre ++ used) tail splitB atB.symm
    (by rw [← ab.2.1,← ab.1]; exact endAt)
  refine ⟨used ++ more,last,by rw [splitAB,splitBC,List.append_assoc],?_,?_⟩
  · simpa only [List.append_assoc] using atC
  · intro equal ch mem
    have equalAB : a.line = b.line := by have := ab.2.2.1; have := bc.2.2.1; omega
    have equalBC : b.line = c.line := by have := ab.2.2.1; have := bc.2.2.1; omega
    exact (List.mem_append.mp mem).elim (noBreakAB equalAB ch) (noBreakBC equalBC ch)

private lemma rest_nonempty {s : ScannerState} {pre rest : List Char}
    (split : s.input.toList = pre ++ rest) (atOffset : listByteSize pre = s.offset)
    (endAt : s.inputEnd = s.input.utf8ByteSize) (more : s.offset < s.inputEnd) : rest ≠ [] := by
  intro empty
  have size := congrArg listByteSize split
  rw [listByteSize_append,empty] at size
  have total := (utf8ByteSize_eq_listByteSize s.input).symm
  simp only [listByteSize,Nat.add_zero] at size
  omega

lemma Motion.advance (s : ScannerState) : Motion s s.advance := by
  refine ⟨(advance_input s).symm,(advance_inputEnd s).symm,?_,?_⟩
  · unfold ScannerState.advance
    split
    · dsimp only []
      split
      · simp
      · split <;> simp
    · simp
  · intro pre rest split atOffset endAt
    by_cases more : s.offset < s.inputEnd
    · obtain ⟨ch,tail,rfl⟩ := List.exists_cons_of_ne_nil (rest_nonempty split atOffset endAt more)
      have read : String.Pos.Raw.get s.input ⟨s.offset⟩ = ch := by
        rw [← atOffset]
        change String.Pos.Raw.utf8GetAux s.input.toList 0 ⟨listByteSize pre⟩ = ch
        rw [split]
        simpa using utf8GetAux_at_boundary pre ch tail 0
      refine ⟨[ch],tail,rfl,?_,?_⟩
      · rw [advance_offset_eq s more]
        rw [next_byteIdx,read,listByteSize_append]
        simp [listByteSize,atOffset]
      · intro equal c member
        have same : c = ch := by simpa using member
        subst c
        unfold ScannerState.advance at equal
        rw [ite_eq_left more,read] at equal
        dsimp only [] at equal
        split at equal
        · simp at equal
        · split at equal
          · simp at equal
          · rename_i notLF notCR
            simpa only [isLineBreakProp,isLineFeedProp,isCarriageReturnProp,not_or] using
              And.intro (by simpa using notLF) (by simpa using notCR)
    · have same : s.advance = s := by simp [ScannerState.advance,more]
      simpa only [same] using (Motion.refl s).2.2.2 pre rest split atOffset endAt

lemma Motion.retarget {a b c : ScannerState} (ab : Motion a b)
    (input : b.input = c.input) (ending : b.inputEnd = c.inputEnd)
    (offset : b.offset = c.offset) (monotone : a.line ≤ c.line)
    (equal : a.line = c.line → a.line = b.line) : Motion a c := by
  refine ⟨ab.1.trans input,ab.2.1.trans ending,monotone,?_⟩
  intro pre rest split atOffset endAt
  obtain ⟨used,tail,split,atB,noBreak⟩ := ab.2.2.2 pre rest split atOffset endAt
  exact ⟨used,tail,split,offset.symm.trans atB,fun h => noBreak (equal h)⟩

lemma Motion.same_target {a b c : ScannerState} (ab : Motion a b)
    (input : b.input = c.input) (ending : b.inputEnd = c.inputEnd)
    (offset : b.offset = c.offset) (line : b.line = c.line) : Motion a c :=
  ab.retarget input ending offset (by rw [← line]; exact ab.2.2.1) (fun h => h.trans line.symm)

lemma Motion.consumeNewline (s : ScannerState) : Motion s (consumeNewline s) := by
  unfold L4YAML.Scanner.consumeNewline
  split
  · exact (Motion.advance s).same_target rfl rfl rfl rfl
  · rename_i peekCR
    have more : s.offset < s.inputEnd := by
      unfold ScannerState.peek? at peekCR
      split at peekCR
      · assumption
      · cases peekCR
    have read : String.Pos.Raw.get s.input ⟨s.offset⟩ = '\r' := by
      simpa only [ScannerState.peek?,ite_eq_left more,Option.some.injEq] using peekCR
    have grew : s.advance.line = s.line+1 := by simp [ScannerState.advance,more,read]
    dsimp only []
    split
    · rename_i peekLF
      have moreLF : s.advance.offset < s.advance.inputEnd := by
        unfold ScannerState.peek? at peekLF
        split at peekLF
        · assumption
        · cases peekLF
      apply ((Motion.advance s).trans (Motion.advance s.advance)).retarget
      · exact advance_input s.advance
      · exact advance_inputEnd s.advance
      · exact advance_offset_eq s.advance moreLF
      · dsimp only []; omega
      · dsimp only []; omega
    · exact (Motion.advance s).same_target rfl rfl rfl rfl
  · exact Motion.refl s

lemma chars_from_prefix (input : String) (pre rest : List Char)
    (split : input.toList = pre ++ rest) : CharsFromOffset input (listByteSize pre) rest := by
  induction rest generalizing pre with
  | nil =>
    apply CharsFromOffset.at_end
    rw [utf8ByteSize_eq_listByteSize,split,listByteSize_append]
    simp [listByteSize]
  | cons c rest ih =>
    have read : String.Pos.Raw.get input ⟨listByteSize pre⟩ = c := by
      rw [get_eq_utf8GetAux,split]
      simpa using utf8GetAux_at_boundary pre c rest 0
    apply CharsFromOffset.cons
    · rw [utf8ByteSize_eq_listByteSize,split,listByteSize_append]
      simp only [listByteSize]
      have := Char.utf8Size_pos c
      omega
    · exact read
    · rw [next_byteIdx,read]
      have offset : listByteSize pre+c.utf8Size = listByteSize (pre++[c]) := by
        simp [listByteSize_append,listByteSize]
      rw [offset]
      exact ih (pre++[c]) (by simpa only [List.append_assoc,List.singleton_append] using split)

/-- The direct consumer of source motion: equal scanner lines now refute
    the grammar conversion's actual source-span residue. -/
lemma Motion.noBreak {a b : ScannerState} {s e : SurfPos}
    (motion : Motion a b) (first : ScannerSurfCorr a s) (last : ScannerSurfCorr b e)
    (line : a.line = b.line) : ¬ BreakBetween s e := by
  obtain ⟨pre,split,atOffset⟩ := first.input_prefix
  obtain ⟨used,tail,usedSplit,endOffset,noBreak⟩ := motion.2.2.2 pre s.chars split atOffset first.end_eq
  have lastSplit : b.input.toList = (pre++used)++tail := by
    rw [← motion.1,split,usedSplit,List.append_assoc]
  have endpoint := chars_from_prefix b.input (pre++used) tail lastSplit
  rw [← endOffset] at endpoint
  have same := CharsFromOffset_unique endpoint last.chars_from
  rintro ⟨crossed,span,ch,member,breakHere⟩
  change s.chars = crossed++e.chars at span
  rw [← same] at span
  have both : used++e.chars = crossed++e.chars := by
    rw [← same]
    exact usedSplit.symm.trans span
  have equal := List.append_cancel_right both
  subst crossed
  exact noBreak line ch member breakHere

end L4YAML.Proofs.CursorSpan
end
