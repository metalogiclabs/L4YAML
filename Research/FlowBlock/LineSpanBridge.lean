module
public import Research.FlowBlock.FlowCloseProducer
public import L4YAML.CapstoneAttr
public meta import L4YAML.CapstoneAttr
public meta import Research.FlowBlock.FlowCloseProducer
public section

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.FlowKeyLift
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace FlowLineResearch

-- A positive, compositional character witness; no line field added to SurfPos.
def CleanSpan (a b : SurfPos) : Prop :=
  ∃ pre, Span a b pre ∧ ∀ ch ∈ pre, ¬ isLineBreakProp ch

lemma CleanSpan.trans {a b c : SurfPos} (h : CleanSpan a b) (k : CleanSpan b c) :
    CleanSpan a c := by
  obtain ⟨p, hp, hn⟩ := h
  obtain ⟨q, hq, hm⟩ := k
  refine ⟨p ++ q, ?_, ?_⟩
  · simp only [Span] at hp hq ⊢
    rw [hp, hq, List.append_assoc]
  · intro ch hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hn ch hc
    · exact hm ch hc

lemma CleanSpan.noBreak {a b : SurfPos} (h : CleanSpan a b) :
    ¬ BreakBetween a b := by
  rintro ⟨q, hq, ch, hc, hb⟩
  obtain ⟨p, hp, hn⟩ := h
  have he : p = q := List.append_cancel_right (hp.symm.trans hq)
  exact hn ch (by rw [he]; exact hc) hb

lemma CleanSpan.nonEOF {a b : SurfPos} (h : CleanSpan a b) (hne : ¬ atEnd b) :
    ¬ atEnd a := by
  obtain ⟨p, hp, _⟩ := h
  intro ha
  unfold atEnd at ha hne
  unfold Span at hp
  rw [ha] at hp
  exact hne (List.append_eq_nil.mp hp.symm).2

lemma advance_mono (s : ScannerState) : s.line ≤ s.advance.line := by
  unfold ScannerState.advance
  split
  · dsimp only []
    split
    · omega
    · split <;> omega
  · omega

-- This is the primitive that links raw byte-offset movement to the *same*
-- character suffix. UTF-8 codepoints are not counted as bytes.
lemma advance_clean {s : ScannerState} {a b : SurfPos}
    (ca : ScannerSurfCorr s a) (cb : ScannerSurfCorr s.advance b)
    (hl : s.advance.line = s.line) : CleanSpan a b := by
  have ha := ca.chars_from
  match hs : a.chars, ha with
  | [], CharsFromOffset.at_end _ hp =>
    have hm : ¬ s.offset < s.inputEnd := by rw [ca.end_eq]; omega
    have he : s.advance = s := by simp [ScannerState.advance, hm]
    have hcb := cb.chars_from
    rw [he] at hcb
    have hchars := CharsFromOffset_unique ca.chars_from hcb
    exact ⟨[], by simpa [Span] using hchars, by simp⟩
  | ch :: rest, CharsFromOffset.cons _ hp _ _ hc hr =>
    have hm : s.offset < s.inputEnd := by rw [ca.end_eq]; exact hp
    have hn : ch ≠ '\n' := by
      intro hh
      simp [ScannerState.advance, hm, hc, hh] at hl
    have hcr : ch ≠ '\r' := by
      intro hh
      simp [ScannerState.advance, hm, hc, hh] at hl
    have hb := cb.chars_from
    rw [advance_input, advance_offset_eq s hm] at hb
    have he : b.chars = rest := CharsFromOffset_unique hb hr
    refine ⟨[ch], ?_, ?_⟩
    · simp [Span, hs, he]
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp, hn, hcr]

-- This relation records primitive *actual scanner* moves. It does not assume
-- absence of breaks; newline is a constructor (including CRLF).
inductive CursorWalk : ScannerState → SurfPos → ScannerState → SurfPos → Prop where
  | stay {s t : ScannerState} {a b : SurfPos}
      (ca : ScannerSurfCorr s a) (cb : ScannerSurfCorr t b)
      (hi : s.input = t.input) (ho : s.offset = t.offset) (hl : s.line = t.line) :
      CursorWalk s a t b
  | advance {s : ScannerState} {a b : SurfPos}
      (ca : ScannerSurfCorr s a) (cb : ScannerSurfCorr s.advance b) :
      CursorWalk s a s.advance b
  | newline {s : ScannerState} {a b : SurfPos} {ch : Char}
      (ca : ScannerSurfCorr s a) (cb : ScannerSurfCorr (consumeNewline s) b)
      (hp : s.peek? = some ch) (hb : isLineBreakBool ch = true) :
      CursorWalk s a (consumeNewline s) b
  | trans {s t u : ScannerState} {a b c : SurfPos}
      (h : CursorWalk s a t b) (k : CursorWalk t b u c) :
      CursorWalk s a u c

lemma CursorWalk.line_mono {s t : ScannerState} {a b : SurfPos}
    (h : CursorWalk s a t b) : s.line ≤ t.line := by
  induction h with
  | stay _ _ _ _ hl => omega
  | advance => exact advance_mono _
  | newline _ _ hp hb =>
    rw [L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ _ _ hp hb]
    omega
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

lemma CursorWalk.sameLine_clean {s t : ScannerState} {a b : SurfPos}
    (h : CursorWalk s a t b) (hl : t.line = s.line) : CleanSpan a b := by
  induction h with
  | stay ca cb hi ho _ =>
    have hc := cb.chars_from
    rw [← hi, ← ho] at hc
    exact ⟨[], by simpa [Span] using CharsFromOffset_unique ca.chars_from hc, by simp⟩
  | advance ca cb => exact advance_clean ca cb hl
  | newline _ _ hp hb =>
    have hsucc := L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ _ _ hp hb
    omega
  | trans h k ih1 ih2 =>
    have h1 := h.line_mono
    have h2 := k.line_mono
    exact (ih1 (by omega)).trans (ih2 (by omega))

-- Key origin is deliberately a separate premise, to be transported from
-- the original reservation. The consumer pays the actual accepted scanValue
-- check, not a hand-written line equality assumption.
lemma acceptedColon_excludesResidue {origin closed colon out : ScannerState}
    {base stop atColon : SurfPos}
    (walk : CursorWalk origin base closed stop)
    (tail : CursorWalk closed stop colon atColon)
    (saved : colon.simpleKey.pos.line = origin.line)
    (possible : colon.simpleKey.possible = true)
    (block : colon.inFlow = false)
    (clear : scanValueClearKey colon = colon)
    (accepted : scanValue colon = .ok out)
    (nonEOF : ¬ atEnd atColon) : ¬ SepResidue base stop := by
  have hv := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok accepted
  rw [clear] at hv
  have hl := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hv block possible
  have h1 := walk.line_mono
  have h2 := tail.line_mono
  have hclean := walk.sameLine_clean (by omega)
  have htail := tail.sameLine_clean (by omega)
  exact fun h => h.elim hclean.noBreak (htail.nonEOF nonEOF)

lemma keyAtAcceptedColon {origin closed colon out : ScannerState}
    {base stop atColon : SurfPos} {n : Nat} {ev : List Event}
    (walk : CursorWalk origin base closed stop)
    (tail : CursorWalk closed stop colon atColon)
    (saved : colon.simpleKey.pos.line = origin.line)
    (possible : colon.simpleKey.possible = true)
    (block : colon.inFlow = false)
    (clear : scanValueClearKey colon = colon)
    (accepted : scanValue colon = .ok out)
    (nonEOF : ¬ atEnd atColon)
    (content : TFlowContent n .flowOut base stop ev)
    (sep : GOpt SSeparateInLine stop atColon) :
    TImplicitKey base atColon ev := by
  have hn := acceptedColon_excludesResidue walk tail saved possible block clear accepted nonEOF
  have hk := (FlowTraceKeyResearch.trace_flowContent_toKey content
    (tc := .blockKey) (Or.inl ⟨rfl, rfl⟩)).resolve_right hn
  exact .jsonKey _ _ _ _ (.content _ _ _ _ _ hk) sep

#print axioms CursorWalk.sameLine_clean
#print axioms acceptedColon_excludesResidue
#print axioms keyAtAcceptedColon
end FlowLineResearch

open Lean Elab Command in
run_cmd do
  let names := [``FlowLineResearch.keyAtAcceptedColon,
    ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_fold_step_expose_key]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext, ``Classical.choice, ``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"FlowLine axiom replay passed: {checked.toList.length} nonstandard claims"
