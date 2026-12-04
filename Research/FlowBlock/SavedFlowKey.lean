/- Before-proof prediction: with the existing FlowSync invariant, a real step
inside flow preserves the complete outer saved key, through arbitrary nesting
and including the base close. Without stack synchrony a depth-1 close of a
2-key stack refutes the bottom-key projection. This is an isolated experiment;
it changes neither production nor the branch currently being qualified. -/
module
public import Research.FlowBlock.Producer
public import L4YAML.Proofs.Scanner.FlowSync
public meta import Research.FlowBlock.ProofPacket
public meta import L4YAML.Scanner.Scanner
public section
namespace FlowBlockResearch.SavedFlowKey
open L4YAML L4YAML.Scanner L4YAML.Proofs
open L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.FlowIndentStable L4YAML.Proofs.ScannerContracts
open L4YAML.Proofs.ScannerFlowCollection L4YAML.Proofs.ScannerFlowStack

@[expose] def baseKey (s : ScannerState) : SimpleKeyState :=
  if s.flowLevel = 0 then s.simpleKey else s.simpleKeyStack[0]?.getD {}

lemma inert {s out : ScannerState} (inside : 0 < s.flowLevel)
    (fl : out.flowLevel = s.flowLevel) (stack : out.simpleKeyStack = s.simpleKeyStack) :
    baseKey out = baseKey s := by
  simp [baseKey,fl,stack,Nat.ne_of_gt inside]

lemma push {s out : ScannerState} (inside : 0 < s.flowLevel) (sync : FlowSync s)
    (fl : out.flowLevel = s.flowLevel+1)
    (stack : out.simpleKeyStack = s.simpleKeyStack.push s.simpleKey) :
    baseKey out = baseKey s := by
  have hs : 0 < s.simpleKeyStack.size := by obtain ⟨a,b⟩ := sync; omega
  unfold baseKey
  rw [ite_eq_right (by omega : out.flowLevel ≠ 0),ite_eq_right (Nat.ne_of_gt inside),stack,
    Array.getElem?_push,ite_eq_right (by omega : (0 : Nat) ≠ s.simpleKeyStack.size)]

lemma pop {s out : ScannerState} (inside : 0 < s.flowLevel) (sync : FlowSync s)
    (fl : out.flowLevel = s.flowLevel-1)
    (stack : out.simpleKeyStack = s.simpleKeyStack.pop)
    (key : out.simpleKey = s.simpleKeyStack.back?.getD {}) :
    baseKey out = baseKey s := by
  have hs : s.simpleKeyStack.size = s.flowLevel := by obtain ⟨a,b⟩ := sync; omega
  by_cases h1 : s.flowLevel = 1
  · simp [baseKey,fl,key,h1,Array.back?_eq_getElem?,hs]
  · have h2 : 1 < s.flowLevel := by omega
    unfold baseKey
    rw [ite_eq_right (by omega : out.flowLevel ≠ 0),ite_eq_right (Nat.ne_of_gt inside),stack,
      Array.getElem?_pop,ite_eq_left (by omega : 0 < s.simpleKeyStack.size-1)]

lemma seqOpen (s : ScannerState) (inside : 0 < s.flowLevel) (sync : FlowSync s) :
    baseKey (scanFlowSequenceStart s) = baseKey s :=
  push inside sync (scanFlowSequenceStart_flowLevel s) (scanFlowSequenceStart_stack_pushed s)
lemma mapOpen (s : ScannerState) (inside : 0 < s.flowLevel) (sync : FlowSync s) :
    baseKey (scanFlowMappingStart s) = baseKey s :=
  push inside sync (scanFlowMappingStart_flowLevel s) (scanFlowMappingStart_stack_pushed s)
lemma seqClose (s : ScannerState) (inside : 0 < s.flowLevel) (sync : FlowSync s) :
    baseKey (scanFlowSequenceEnd s) = baseKey s :=
  pop inside sync (scanFlowSequenceEnd_flowLevel_pos s inside)
    (scanFlowSequenceEnd_stack_popped s) (scanFlowSequenceEnd_simpleKey_restored s)
lemma mapClose (s : ScannerState) (inside : 0 < s.flowLevel) (sync : FlowSync s) :
    baseKey (scanFlowMappingEnd s) = baseKey s :=
  pop inside sync (scanFlowMappingEnd_flowLevel_pos s inside)
    (scanFlowMappingEnd_stack_popped s) (scanFlowMappingEnd_simpleKey_restored s)

lemma dispatchFlow (s : ScannerState) (c : Char) (out : ScannerState)
    (inside : 0 < s.flowLevel) (sync : FlowSync s)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some out)) :
    baseKey out = baseKey s := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
    exact seqOpen s inside sync
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
            exact seqClose s inside sync
    · split at h
      · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
        exact mapOpen s inside sync
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
                exact mapClose s inside sync
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
                exact inert inside (L4YAML.Proofs.ScannerFlowCollection.scanFlowEntry_preserves_flowLevel s _ h_entry)
                  (scanFlowEntry_preserves_simpleKeyStack s _ h_entry)
          · simp at h

/-- Actual production preservation, not an abstract push/pop simulation. -/
lemma actualStep (s out : ScannerState) (inside : 0 < s.flowLevel) (sync : FlowSync s)
    (h : scanNextToken s = .ok (some out)) : baseKey out = baseKey s := by
  unfold scanNextToken at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have sy2 := FlowSync_preprocess s s2 c h_pre sync
  have fl2 := preprocess_preserves_flowLevel s s2 c h_pre
  have in2 : 0 < s2.flowLevel := by omega
  have eq2 : baseKey s2 = baseKey s :=
    inert inside fl2 (preprocess_preserves_simpleKeyStack s s2 c h_pre)
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
    exact (inert in2 (dispatchStructural_preserves_flowLevel s2 c _ (by assumption))
      (dispatchStructural_preserves_simpleKeyStack s2 c _ (by assumption))).trans eq2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    let s3 := if s2.allowDirectives = true then
      {s2 with allowDirectives := false,documentEverStarted := true} else s2
    have sy3 : FlowSync s3 := by unfold s3; split <;> exact sy2
    have in3 : 0 < s3.flowLevel := by unfold s3; split <;> exact in2
    have eq3 : baseKey s3 = baseKey s := by
      have he : baseKey s3 = baseKey s2 := by unfold s3; split <;> rfl
      exact he.trans eq2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
      exact (dispatchFlow _ c _ in3 sy3 (by assumption)).trans eq3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
        exact (inert in3 (dispatchBlockIndicators_preserves_flowLevel s3 c _ (by assumption))
          (dispatchBlockIndicators_preserves_simpleKeyStack s3 c _ (by assumption))).trans eq3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq,Option.some.injEq] at h; subst h
        exact (inert in3 (dispatchContent_preserves_flowLevel s3 c _ (by assumption))
          (dispatchContent_preserves_simpleKeyStack s3 c _ (by assumption))).trans eq3

@[expose] def bad : ScannerState :=
  { (ScannerState.mk' "x") with
    flowLevel := 1
    flowStack := #[true]
    simpleKeyStack := #[{pos := {offset := 0,line := 0,col := 3}}, {pos := {offset := 0,line := 0,col := 7}}] }
lemma noSync_counterexample : baseKey (scanFlowSequenceEnd bad) ≠ baseKey bad := by native_decide
#print axioms actualStep
end FlowBlockResearch.SavedFlowKey
