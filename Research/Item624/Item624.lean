module
public import L4YAML.Proofs.Scanner.DirectiveRuns
@[expose] public section

set_option autoImplicit false
namespace L4YAML.Proofs.Item624
open L4YAML.Scanner PreprocessIndentStable

/-- S2. The most recent entry marker stops the walk. -/
theorem stop_at_last (ts : Array (Positioned YamlToken)) (t : Positioned YamlToken) (c : Int)
    (hv : t.val = .key ∨ t.val = .value) (hc : (t.pos.col : Int) ≤ c) :
    sameIndentSequenceOpen (ts.push t) c = false := by
  rcases hv with hv | hv <;>
    simp [sameIndentSequenceOpen, Array.size_push, sameIndentSequenceOpenLoop, hv, hc]

/-- S3. Tokens after the saved key may be at any column. -/
theorem stop_at_key (ts : Array (Positioned YamlToken)) (j : Nat) (c : Int)
    (hj : j < ts.size) (hk : ts[j].val = .key) (hc : (ts[j].pos.col : Int) ≤ c)
    (ht : ∀ i (h : i < ts.size), j < i → ts[i].val ≠ .blockEntry) :
    sameIndentSequenceOpen ts c = false := by
  have aux : ∀ n, j + 1 + n ≤ ts.size → sameIndentSequenceOpenLoop ts c (j + 1 + n) = false := by
    intro n
    induction n with
    | zero => intro; simp [sameIndentSequenceOpenLoop, getElem!_pos ts j hj, hk, hc]
    | succ n ih =>
      intro hn
      have hb : j + 1 + n < ts.size := by omega
      rw [Nat.add_succ, sameIndentSequenceOpenLoop, getElem!_pos ts (j + 1 + n) hb]
      simp [ht _ hb (by omega), ih (by omega)]
  simpa [sameIndentSequenceOpen, Nat.add_sub_of_le hj] using aux (ts.size - (j+1)) (by omega)

private lemma dispatchBlock_colon_scanValue {s s' : ScannerState}
    (h : scanNextToken_dispatchBlockIndicators s ':' = .ok (some s')) :
    scanValue s = .ok s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
             show ((':' : Char) == '-') = false from by decide, Bool.false_and,
             show ((':' : Char) == '?') = false from by decide,
             show ((':' : Char) == ':') = true from by decide, Bool.true_and,
             Bool.false_eq_true, ite_false] at h
  split at h
  · split at h
    case h_1 => cases h
    case h_2 s1 hv =>
      have h2 := Except.ok.inj h
      injection h2 with h2
      subst h2
      exact hv
  · cases h

private lemma dispatchBlock_question_scanKey {s s' : ScannerState}
    (h : scanNextToken_dispatchBlockIndicators s '?' = .ok (some s')) :
    scanKey s = .ok s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
             show (('?' : Char) == '-') = false from by decide, Bool.false_and,
             show (('?' : Char) == '?') = true from by decide, Bool.true_and,
             show (('?' : Char) == ':') = false from by decide,
             Bool.false_eq_true, ite_false] at h
  split at h
  · split at h
    case h_1 => cases h
    case h_2 s1 hk =>
      have h2 := Except.ok.inj h
      injection h2 with h2
      subst h2
      exact hk
  · cases h

private lemma scanValue_indents_eq {s s' : ScannerState} (h : scanValue s = .ok s') :
    s'.indents = (scanValuePrepare (scanValueClearKey s)).indents := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  simp [L4YAML.Proofs.ScannerLoopInvariant.advance_indents,
    L4YAML.Proofs.PreprocessIndentStable.emit_indents]

/-- S1. The dispatch changes the stack by at most one mapping level. -/
theorem indicator_stack {s t : ScannerState} {c : Char}
    (hd : scanNextToken_dispatchBlockIndicators s c = .ok (some t))
    (hc : c = ':' ∨ c = '?') (hf : s.inFlow = false) :
    (∃ col, t.indents = s.indents.push { column := col, isSequence := false }) ∨
      t.indents = s.indents := by
  rcases hc with rfl | rfl
  · rw [scanValue_indents_eq (dispatchBlock_colon_scanValue hd)]
    have hi := (scanValueClearKey_fields s).2.1
    unfold scanValuePrepare
    split
    · split
      · split
        · exact Or.inl ⟨(scanValueClearKey s).simpleKey.pos.col, by simp [hi]⟩
        · exact Or.inr hi
      · exact Or.inr hi
    · split
      · exact Or.inr hi
      · split
        · unfold pushMappingIndent
          split
          · exact Or.inl ⟨(scanValueClearKey s).col, by simp [ScannerState.emit, hi]⟩
          · exact Or.inr hi
        · exact Or.inr hi
  · rw [scanKey_indents hf (dispatchBlock_question_scanKey hd)]
    unfold pushMappingIndent
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl

private lemma push_getElem!_below {ts : Array (Positioned YamlToken)}
    {p : Positioned YamlToken} : ∀ j, j < ts.size → (ts.push p)[j]! = ts[j]! := by
  intro j hj
  rw [getElem!_pos (ts.push p) j (by simp only [Array.size_push]; omega),
      getElem!_pos ts j hj, Array.getElem_push_lt]
private lemma push_getElem!_top {ts : Array (Positioned YamlToken)}
    {p : Positioned YamlToken} : (ts.push p)[ts.size]! = p := by
  rw [getElem!_pos (ts.push p) ts.size (by simp only [Array.size_push]; omega)]
  simp
private lemma setIfInBounds_getElem!_ne {ts : Array (Positioned YamlToken)} {i j : Nat}
    {v : Positioned YamlToken} (h : i ≠ j) : (ts.setIfInBounds i v)[j]! = ts[j]! := by
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right h]

/-- …and AT `i`, in bounds, it reads back the written token. -/
private lemma setIfInBounds_getElem!_self {ts : Array (Positioned YamlToken)} {i : Nat}
    {v : Positioned YamlToken} (h : i < ts.size) : (ts.setIfInBounds i v)[i]! = v := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      ite_eq_left rfl, ite_eq_left h]
  rfl

private lemma scanValue_tokens (s s' : ScannerState) (h : scanValue s = .ok s') :
    s'.tokens = ((scanValuePrepare (scanValueClearKey s)).emit .value).tokens := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens]))

private lemma pushed_value_ne {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {j : Nat}
    (he : j = ts.size) (ht : p.val = .value) : (ts.push p)[j]!.val ≠ .blockEntry := by
  rw [he, push_getElem!_top, ht]
  decide

/-- The key is written at the second reserved slot. Later tokens are
    unchanged except for the appended value marker. -/
theorem saved_slot {s t : ScannerState} (hv : scanValue s = .ok t)
    (hf : s.inFlow = false) (hp : s.simpleKey.possible = true)
    (hl : s.simpleKey.pos.line = s.line) (hb : s.simpleKey.pos.offset ≠ s.offset)
    (hr : s.simpleKey.tokenIndex + 2 ≤ s.tokens.size)
    (hc : YamlToken.blockEntry ∉ (DirectiveRuns.toks s.tokens).drop (s.simpleKey.tokenIndex + 2)) :
    ∃ hj : s.simpleKey.tokenIndex + 1 < t.tokens.size,
      t.tokens[s.simpleKey.tokenIndex + 1].val = .key ∧
      t.tokens[s.simpleKey.tokenIndex + 1].pos.col = s.simpleKey.pos.col ∧
      ∀ i (h : i < t.tokens.size), s.simpleKey.tokenIndex + 1 < i → t.tokens[i].val ≠ .blockEntry := by
  have hi : s.simpleKey.tokenIndex + 1 < s.tokens.size := by omega
  have hk := (scanValueClearKey_keyrun hl).resolve_right (fun h => hb h.2)
  have hfl := (scanValueClearKey_fields s).2.2.1
  have he : (scanValueClearKey s).tokens = s.tokens := by
    unfold scanValueClearKey
    repeat' split
    all_goals rfl
  have transport : ∀ us : Array (Positioned YamlToken), us.size = s.tokens.size + 1 →
      us[s.simpleKey.tokenIndex + 1]!.val = .key →
      us[s.simpleKey.tokenIndex + 1]!.pos.col = s.simpleKey.pos.col →
      (∀ j, s.simpleKey.tokenIndex + 1 < j → j < us.size →
        us[j]!.val ≠ .blockEntry ∨ (j < s.tokens.size ∧ us[j]! = s.tokens[j]!)) →
      ∃ hj : s.simpleKey.tokenIndex + 1 < us.size,
        us[s.simpleKey.tokenIndex + 1].val = .key ∧
        us[s.simpleKey.tokenIndex + 1].pos.col = s.simpleKey.pos.col ∧
        ∀ i (h : i < us.size), s.simpleKey.tokenIndex + 1 < i → us[i].val ≠ .blockEntry := by
    intro us hs hv' hp' ht
    have hj : s.simpleKey.tokenIndex + 1 < us.size := by omega
    rw [getElem!_pos us (s.simpleKey.tokenIndex + 1) hj] at hv' hp'
    refine ⟨hj, hv', hp', ?_⟩
    intro i h hgt
    rw [← getElem!_pos us i h]
    rcases ht i hgt h with ok | ⟨hlt, eq⟩
    · exact ok
    rw [eq, getElem!_pos s.tokens i hlt]
    intro e
    apply hc
    refine List.mem_iff_getElem.mpr ⟨i - (s.simpleKey.tokenIndex + 2), by simp [DirectiveRuns.toks]; omega, ?_⟩
    rw [List.getElem_drop]
    simpa [DirectiveRuns.toks, Nat.add_sub_of_le (show s.simpleKey.tokenIndex + 2 ≤ i by omega)] using e
  rw [scanValue_tokens _ _ hv, ScannerState.emit]
  unfold scanValuePrepare
  simp only [hk, hp, hfl, hf, Bool.not_false, ↓reduceIte]
  split
  all_goals
    rw [he]
    refine transport _ ?_ ?_ ?_ ?_
    · simp
    · rw [push_getElem!_below _ (by simpa using hi), setIfInBounds_getElem!_self (by simpa using hi)]
    · rw [push_getElem!_below _ (by simpa using hi), setIfInBounds_getElem!_self (by simpa using hi)]
    · intro j hj hj'
      simp only [Array.size_push, Array.size_setIfInBounds] at hj'
      by_cases hlt : j < s.tokens.size
      · right
        refine ⟨hlt, ?_⟩
        rw [push_getElem!_below _ (by simpa using hlt), setIfInBounds_getElem!_ne (by omega)]
        try rw [setIfInBounds_getElem!_ne (by omega)]
      · left
        exact pushed_value_ne (by simp only [Array.size_setIfInBounds]; omega) rfl

end L4YAML.Proofs.Item624
