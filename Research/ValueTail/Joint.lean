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
#print axioms L4YAML.Proofs.StreamAccum.ValueTail.content
#print axioms L4YAML.Proofs.StreamAccum.ValueTail.cover_iff
#print axioms L4YAML.Proofs.StreamAccum.ValueTail.guarded_content
public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open StreamAccum RegisterWitness IndentStackCover
/- The property following an explicit question retains the mapping at
   column 0. The actual map park supplies its value-line frames with
   ks = []. Both the park and its successor fail the lower floor. -/
namespace QuestionCover
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def seed := (ScannerState.mk' "? &p a\n: v").emit .streamStart
def step (s : ScannerState) := (scanNextToken s).toOption.join.getD s
def q := step seed
def prop := step q
abbrev start : SurfPos := ⟨['?', ' ', '&', 'p', ' ', 'a', '\n', ':', ' ', 'v'], 0⟩
abbrev afterQ : SurfPos := ⟨[' ', '&', 'p', ' ', 'a', '\n', ':', ' ', 'v'], 1⟩

lemma ok (s : ScannerState) (h : (scanNextToken s).toOption.join.isSome = true) :
    scanNextToken s = .ok (some (step s)) := by
  unfold step
  cases he : scanNextToken s with
  | error => rw [he] at h; cases h
  | ok v => rw [he] at h; cases v <;> first | rfl | cases h

lemma reached : scanNextToken seed = .ok (some q) ∧ scanNextToken q = .ok (some prop) ∧
    markedCols q = [0] ∧ markedCols prop = [0] ∧ ValueTail.openAt prop 0 = false ∧
    prop.tokens.back?.map (·.val.isNodeProperty) = some true := by
  exact ⟨ok _ (by decide +kernel), ok _ (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma blocked (s : ScannerState) (hi : s.indents.toList.all (fun e => e.column < 1) = true)
    (hit : s.indents.any (fun e => !e.isSequence && e.column == 0) = true) :
    Covered 1 [] s ∧ ¬ ∃ lo, Floor lo 0 [] ∧ Covered lo [] s := by
  constructor
  · intro e he _ hle
    have := List.all_eq_true.mp hi e (by simpa using he)
    simp at this; omega
  · rintro ⟨lo, fl, cov⟩
    obtain ⟨e, he, ht⟩ := Array.any_eq_true'.mp hit
    simp at ht
    exact List.not_mem_nil (cov e he ht.1 (by have := fl.1; omega))

lemma floors : (Covered 1 [] q ∧ ¬ ∃ lo, Floor lo 0 [] ∧ Covered lo [] q) ∧
    (Covered 1 [] prop ∧ ¬ ∃ lo, Floor lo 0 [] ∧ Covered lo [] prop) :=
  ⟨blocked _ (by decide +kernel) (by decide +kernel),
   blocked _ (by decide +kernel) (by decide +kernel)⟩

lemma root (v) (e : SBlockMapEntry 0 start v) (w) (t : SCompactMapTail 0 v w) :
    SLYamlStream start w :=
  (rootMapRouteF (sp_land := start) rfl (.single _ _ _ _ (.nil _) (.none _) (.nil _))
    (.zero _) v e w t).close

lemma slot (m) (h : SBlockIndented 0 .blockOut afterQ m) : SLYamlStream start m :=
  root m (.explicitEmpty 0 _ _ _ (.mk _ 0) h) m (.nil _ _)

lemma own (m) (h : SBlockNode 1 .blockIn afterQ m) :
    KeyFrames (ExplValueLine start 0) [] m :=
  .bottom m (fun _ _ hi hl w hw => ResumeFrames.one
    (root w (.explicit 0 _ _ _ _ _ _ (.mk _ 0)
      (.node _ _ _ _ (NodeProduction.SBlockNode_blockIn_to_blockOut h)) hi hl hw)))

lemma frames (p : SurfPos) (h : SSLComments afterQ p) :
    KeyFrames (ExplValueLine start 0) [] p :=
  .bottom _ (fun _ _ hi hl w hw => ResumeFrames.one
    (root w (.explicit 0 _ _ _ _ _ _ (.mk _ 0) (.empty _ _ _ _ h) hi hl hw)))

lemma stack : Covered 0 [FrameLevel.map 0] q := by
  intro e he _ ge
  have h : q.indents.toList.all (fun l => l.column ≤ 0) = true := by decide +kernel
  have := List.all_eq_true.mp h e (by simpa using he)
  simp at this
  simp [show e.column = 0 by omega]

lemma park : PendingNode q false start start afterQ := by
  refine PendingNode.pendingMapValue start start afterQ 0
    (fun m h => slot m (.node _ _ _ _ h)) ?_ ?_ ?_ ?_ (.inr ⟨rfl, slot⟩)
    (.inl ⟨start, .mk _ 0, root, .inl ?_⟩)
    (.inl ⟨?_, rfl, slot⟩) ?_ (by decide) (.inl (by decide))
    (.inl ⟨markedCols q, MarkedColsIn.self _, ?_⟩)
    (.inl ⟨[], by simp, .inl ⟨0, by simp [Floor], stack⟩, ?_⟩)
    (.inl ⟨[FrameLevel.map 0], .inl ⟨0, by simp [Floor], stack⟩, ?_⟩)
    (.inl ?_) (.inl ?_)
    ?_ (.inr trivial) (.inl ⟨start, [], .mk _ 0, ?_, by simp⟩) ⟨4, ?_, ?_⟩ ?_ ?_
  · unfold PreprocessIndentStable.IndentFloor; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold FlowAdjacency.LastTokenReal; decide +kernel
  · intro nv hm hn; simp [reached.2.2.1] at hm; contradiction
  · decide +kernel
  · decide +kernel
  · intro nv hm m hn
    simp [reached.2.2.1] at hm
    subst nv
    exact (own m hn).close
  · exact fun m hn => ResumeFrames.one (root m (.explicitEmpty 0 _ _ _ (.mk _ 0) (.node _ _ _ _ hn)))
  · exact fun m hs => ResumeFrames.one (root m (.explicitEmpty 0 _ _ _ (.mk _ 0) (.empty _ _ _ _ hs)))
  · intro nv hm
    simp [reached.2.2.1] at hm
    subst nv
    exact ⟨[], by simp, .inl ⟨1, by simp [Floor], floors.1.1⟩, own⟩
  · intro nv hm
    simp [reached.2.2.1] at hm
    subst nv
    exact ⟨[], .inl ⟨1, by simp [Floor], floors.1.1⟩, frames⟩
  · decide +kernel
  · rw [← reached.2.2.1]; exact MarkedColsIn.self _
  · decide +kernel
  · decide +kernel
  · intro _; unfold NextIsSep; rw [show q.peek? = some ' ' by decide +kernel]; rfl
  · decide +kernel

#print axioms reached
#print axioms floors
#print axioms park
end QuestionCover

namespace QuestionCover
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
def prep := ((scanNextToken_preprocess q).toOption.join.getD (q, '&')).1

def adjusted := if prep.allowDirectives then
  { prep with allowDirectives := false, documentEverStarted := true } else prep

lemma none_of_flag {α ε} {r : Except ε (Option α)}
    (h : (r.toOption.map Option.isNone).getD false = true) : r = .ok none := by
  cases r with
  | error => cases h
  | ok x => cases x <;> first | rfl | cases h

lemma anchor : scanNextToken_preprocess q = .ok (some (prep, '&')) ∧
    scanNextToken_dispatchContent (if prep.allowDirectives then
      { prep with allowDirectives := false, documentEverStarted := true } else prep) '&' = .ok prop := by
  have hp : scanNextToken_preprocess q = .ok (some (prep, '&')) := by
    have hc : ((scanNextToken_preprocess q).toOption.join.map Prod.snd) = some '&' := by decide +kernel
    unfold prep
    cases he : scanNextToken_preprocess q with
    | error => rw [he] at hc; cases hc
    | ok pair =>
      rw [he] at hc
      rcases pair with _ | ⟨s, c⟩
      · cases hc
      · change some c = some ('&' : Char) at hc; rw [Option.some.inj hc]; rfl
  have hs : scanNextToken_dispatchStructural prep '&' = .ok none := none_of_flag (by decide +kernel)
  have hf : scanNextToken_dispatchFlowIndicators adjusted '&' = .ok none := none_of_flag (by decide +kernel)
  have hb : scanNextToken_dispatchBlockIndicators adjusted '&' = .ok none := none_of_flag (by decide +kernel)
  refine ⟨hp, ?_⟩
  have h := reached.2.1
  unfold scanNextToken at h
  rw [hp] at h
  unfold adjusted at hf hb
  simp only [bind, Except.bind, pure, Except.pure, hs, hf, hb] at h
  repeat split at h <;> (try (simp at h; done))
  simp only [Except.ok.injEq, Option.some.injEq] at h
  rw [← h]
  assumption

lemma exceptional : PendingNode q false start start afterQ ∧
    ValueTail.openAt q 0 = false ∧ ValueTail.openAt prop 0 = false ∧
    Covered 1 [] q ∧ Covered 1 [] prop ∧
    ¬ ∃ lo, Floor lo 0 [] ∧ Covered lo [] prop := by
  have closed : ValueTail.openAt q 0 = false := by decide +kernel
  refine ⟨park, closed, ?_, floors.1.1, floors.2.1, floors.2.2⟩
  cases hg : ValueTail.openAt prop 0 with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true (closed.symm.trans
      (ValueTail.content_back anchor.1 anchor.2 hg)))
#print axioms anchor
#print axioms exceptional
end QuestionCover

namespace QuestionCover

/-- The right-hand condition of cover_iff fails at a real content dispatch
    from the informative map park. The production guard remains closed. -/
lemma obstruction : PendingNode q false start start afterQ ∧
    ValueTail.openAt prop 0 = false ∧ Covered 1 [] prop ∧
    ∃ e ∈ prop.indents, e.isSequence = false ∧ e.column = 0 := by
  refine ⟨park, exceptional.2.2.1, floors.2.1, ?_⟩
  have lower := ValueTail.cover_iff (n := 0) anchor.1 anchor.2
    (by simp) (by simp [Floor]) floors.1.1
  apply Classical.byContradiction
  intro absent
  exact floors.2.2 (lower.mpr fun _ e he hm h0 => absent ⟨e, he, hm, h0⟩)
#print axioms obstruction
end QuestionCover
end
