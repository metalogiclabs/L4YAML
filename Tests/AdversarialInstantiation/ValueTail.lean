module
public import L4YAML.Proofs.Production.StreamAccum

namespace L4YAML.Proofs.StreamAccum.ValueTail
public section
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.IndentStackCover L4YAML.Surface
open L4YAML L4YAML.Scanner L4YAML.Proofs.EntryBoundaryLayout

private lemma push_neutral (ts : Array (Positioned YamlToken)) (p : Positioned YamlToken) (k : Int)
    (hb : p.val ≠ .blockEntry) (hk : p.val ≠ .key) (hv : p.val ≠ .value) :
    sameIndentSequenceOpen (ts.push p) k = sameIndentSequenceOpen ts k := by
  have aux : ∀ i, i ≤ ts.size →
      sameIndentSequenceOpenLoop (ts.push p) k i = sameIndentSequenceOpenLoop ts k i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      simp only [sameIndentSequenceOpenLoop, push_getElem!_below (ts := ts) (p := p) i (by omega),
        ih (by omega)]
  unfold sameIndentSequenceOpen
  rw [Array.size_push, sameIndentSequenceOpenLoop, push_getElem!_top, aux _ (Nat.le_refl _)]
  simp [hb, hk, hv]

private lemma unwind_neutral (col k : Int) (s : ScannerState) (n : Nat) :
    sameIndentSequenceOpen (unwindIndentsLoop s col n).tokens k = sameIndentSequenceOpen s.tokens k := by
  induction n generalizing s with
  | zero => simp [unwindIndentsLoop]
  | succ n ih =>
    unfold unwindIndentsLoop
    split
    · rw [ih]
      exact push_neutral _ {pos := s.currentPos, val := .blockEnd} _ (by simp) (by simp) (by simp)
    · rfl

/-- Content never opens a sequence at a closed column. Unwinding can remove levels,
and the block ends, reserved slots and node token leave the token query unchanged. -/
lemma content {sc s_prep s' : ScannerState} {c : Char} {k : Int}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchContent
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok s')
    (h : openAt sc k = false) : openAt s' k = false := by
  unfold openAt at *
  rw [Bool.or_eq_false_iff] at h ⊢
  generalize he : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s at h_dispatch
  constructor
  · obtain ⟨t, ht, eq⟩ := dispatchContent_tokens_push_node h_dispatch
    have hn : t ≠ .blockEntry ∧ t ≠ .key ∧ t ≠ .value := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at ht
    rw [eq, push_neutral _ _ _ hn.1 hn.2.1 hn.2.2,
      show s.tokens = s_prep.tokens by rw [← he]; split <;> rfl]
    obtain ⟨u, skip, sk, save, hu⟩ := preprocess_save_elim h_pre
    have hskip := ScannerCorrectness.skipToContent_preserves_tokens sc skip sk
    have hu' : sameIndentSequenceOpen u.tokens k = false := by
      rcases hu with rfl | rfl
      · rw [hskip]; exact h.1
      · exact (unwind_neutral _ _ _ _).trans (by rw [hskip]; exact h.1)
    rw [save, closeStaleExplicitKey_tokens]
    rcases saveSimpleKey_tokens_shape u with eq | ⟨p, ph, eq⟩
    · rwa [eq]
    · have hn := fun ts => push_neutral ts p k (by simp [ph]) (by simp [ph]) (by simp [ph])
      rw [eq, hn, hn, hu']
  · rw [IndentStackBase.dispatchContent_preserves_indents h_dispatch,
      show s.indents = s_prep.indents by rw [← he]; split <;> rfl]
    rw [Array.any_eq_false]
    intro i hi
    obtain ⟨j, hj, eq⟩ := Array.mem_iff_getElem.mp
      (preprocess_indents_subset h_pre _ (Array.getElem_mem hi))
    rw [← eq]
    exact Array.any_eq_false.mp h.2 j hj

/-- Lowering the floor by one exposes exactly one possible uncovered mapping.
A nonempty list already bounds the old floor by the width of its head. -/
lemma cover_iff {sc s_prep s' : ScannerState} {c : Char} {n lo : Nat} {ks : List FrameLevel}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchContent
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok s')
    (width : ∀ fr ∈ ks, fr.width ≤ n)
    (floor : Floor lo (n + 1) ks) (cover : Covered lo ks sc) :
    (∃ l, Floor l n ks ∧ Covered l ks s') ↔
      (ks = [] → ∀ e ∈ s'.indents, e.isSequence = false → e.column ≠ (n : Int)) := by
  have kept : Covered lo ks s' := by
    apply cover.of_subset
    rw [IndentStackBase.dispatchContent_preserves_indents h_dispatch]
    have sub := preprocess_indents_subset h_pre
    split <;> exact sub
  constructor
  · rintro ⟨l, fl, cov⟩ rfl e he hm eq
    have := cov e he hm (by have := fl.1; omega)
    cases this
  · intro missing
    by_cases le : lo ≤ n
    · exact ⟨lo, ⟨le, floor.2⟩, kept⟩
    have empty : ks = [] := by
      cases ks with
      | nil => rfl
      | cons a as =>
        have := Nat.le_trans (floor.2 a (by simp)) (width a (by simp))
        contradiction
    refine ⟨n, ⟨Nat.le_refl _, fun fr hf => Nat.le_trans (show n ≤ lo by omega) (floor.2 fr hf)⟩, ?_⟩
    intro e he hm ge
    have hn := missing empty e he hm
    have := floor.1
    exact kept e he hm (by omega)

/-- The guarded value-line conclusion, using the input guard at the park's own index. -/
lemma guarded_content {sc s_prep s' : ScannerState} {c : Char} {n : Nat}
    {sp_start sp_scan : SurfPos}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchContent
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok s')
    (h_noSeq : openAt sc n = false)
    (closeFV : ∀ nv ∈ RegisterWitness.markedCols sc, ∃ ks : List FrameLevel,
      (∀ fr ∈ ks, fr.width ≤ n) ∧
      ∀ sp_m, SBlockNode (n + 1) .blockIn sp_scan sp_m →
        KeyFrames (ExplValueLine sp_start nv) ks sp_m) :
    ∀ nv ∈ RegisterWitness.markedCols s', ∃ ks : List FrameLevel,
      (∀ fr ∈ ks, fr.width ≤ n) ∧
      ∀ sp_m, SBlockNode (n + 1) .blockIn sp_scan sp_m →
        KeyFrames (ExplValueLine sp_start nv) ks sp_m ∧
        (openAt s' n = true → ∀ sp_end, SCompactSeqTail n sp_m sp_end →
          KeyFrames (ExplValueLine sp_start nv) ks sp_end) := by
  intro nv hm
  obtain ⟨ks, width, close⟩ := closeFV nv (marks_step_content h_pre h_dispatch nv hm)
  refine ⟨ks, width, fun sp_m node => ⟨close sp_m node, ?_⟩⟩
  intro hg
  rw [content h_pre h_dispatch h_noSeq] at hg
  cases hg
end
end L4YAML.Proofs.StreamAccum.ValueTail
