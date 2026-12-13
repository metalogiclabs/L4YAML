import L4YAML.Proofs.Production.StreamAccum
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
