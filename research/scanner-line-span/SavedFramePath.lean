import FlowPathSpan
import KeySnapshot
import Lean
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf
set_option autoImplicit false
namespace L4YAML.Proofs.SavedFramePath
def FrameStep (key : SimpleKeyState) (s : ScannerState) : Prop :=
  (0 < s.flowLevel → s.simpleKeyStack[0]? = some key) ∧
  (s.flowLevel = 0 → s.simpleKey = key)

lemma preserved {s t : ScannerState} {key : SimpleKeyState}
    (positive : 0 < s.flowLevel) (frame : s.simpleKeyStack[0]? = some key)
    (level : t.flowLevel = s.flowLevel) (stack : t.simpleKeyStack = s.simpleKeyStack) :
    FrameStep key t := by
  constructor
  · intro _; rw [stack]; exact frame
  · intro zero; omega

lemma open_frame {s t : ScannerState} {key : SimpleKeyState}
    (positive : 0 < s.flowLevel) (frame : s.simpleKeyStack[0]? = some key)
    (sync : s.simpleKeyStack.size = s.flowLevel)
    (level : t.flowLevel = s.flowLevel + 1)
    (stack : t.simpleKeyStack = s.simpleKeyStack.push s.simpleKey) : FrameStep key t := by
  constructor
  · intro _; rw [stack, Array.getElem?_push, ite_eq_right (by omega)]; exact frame
  · intro zero; omega

lemma close_frame {s t : ScannerState} {key : SimpleKeyState}
    (positive : 0 < s.flowLevel) (frame : s.simpleKeyStack[0]? = some key)
    (sync : s.simpleKeyStack.size = s.flowLevel)
    (level : t.flowLevel = s.flowLevel - 1)
    (stack : t.simpleKeyStack = s.simpleKeyStack.pop)
    (restored : t.simpleKey = s.simpleKeyStack.back?.getD {}) : FrameStep key t := by
  constructor
  · intro pos
    rw [stack, Array.getElem?_pop, ite_eq_left (by omega)]
    exact frame
  · intro zero
    have one : s.simpleKeyStack.size = 1 := by omega
    rw [restored]
    simpa [Array.back?, one] using congrArg (fun x => x.getD ({} : SimpleKeyState)) frame

lemma flow_dispatch {s t : ScannerState} {ch : Char} {key : SimpleKeyState}
    (positive : 0 < s.flowLevel) (frame : s.simpleKeyStack[0]? = some key)
    (sync : s.simpleKeyStack.size = s.flowLevel)
    (run : scanNextToken_dispatchFlowIndicators s ch = .ok (some t)) : FrameStep key t := by
  unfold scanNextToken_dispatchFlowIndicators at run
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind] at run
  repeat' first | split at run | dsimp only [] at run
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact open_frame positive frame sync
        (by simp [scanFlowSequenceStart, advance_preserves_flowLevel, emit_preserves_flowLevel])
        (scanFlowSequenceStart_stack_pushed s)
    | exact open_frame positive frame sync
        (by simp [scanFlowMappingStart, advance_preserves_flowLevel, emit_preserves_flowLevel])
        (scanFlowMappingStart_stack_pushed s)
    | exact close_frame positive frame sync
        (by simp [scanFlowSequenceEnd, advance_preserves_flowLevel, emit_preserves_flowLevel]; omega)
        (scanFlowSequenceEnd_stack_popped s) (scanFlowSequenceEnd_simpleKey_restored s)
    | exact close_frame positive frame sync
        (by simp [scanFlowMappingEnd, advance_preserves_flowLevel, emit_preserves_flowLevel]; omega)
        (scanFlowMappingEnd_stack_popped s) (scanFlowMappingEnd_simpleKey_restored s)
    | (rename_i step; exact preserved positive frame
        (scanFlowEntry_preserves_flowLevel s _ step) (scanFlowEntry_preserves_simpleKeyStack s _ step))
    | (simp_all; done)
open L4YAML.Proofs.ScannerAllowDirectives

lemma next_frame {s next : ScannerState} {key : SimpleKeyState}
    (positive : 0 < s.flowLevel) (frame : s.simpleKeyStack[0]? = some key)
    (sync : L4YAML.Proofs.FlowSync.FlowSync s) (noDirectives : s.allowDirectives = false)
    (run : scanNextToken s = .ok (some next)) : FrameStep key next ∧ next.allowDirectives = false := by
  have flow : s.inFlow = true := by unfold ScannerState.inFlow; simp; omega
  unfold scanNextToken at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  split at run
  · cases run
  · split at run
    · cases run
    · rename_i prep ch preprocessed
      have levelPrep := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s prep ch preprocessed
      have positivePrep : 0 < prep.flowLevel := by omega
      have framePrep : prep.simpleKeyStack[0]? = some key := by
        rw [preprocess_preserves_simpleKeyStack s prep ch preprocessed]; exact frame
      have syncPrep : prep.simpleKeyStack.size = prep.flowLevel := by
        rw [preprocess_preserves_simpleKeyStack s prep ch preprocessed, levelPrep]
        exact sync.2.trans sync.1.symm
      have flowPrep : prep.inFlow = true := by
        unfold ScannerState.inFlow at flow ⊢
        rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s prep ch preprocessed]
        exact flow
      have allowPrep : prep.allowDirectives = false :=
        (preprocess_preserves_allowDirectives s prep ch preprocessed).trans noDirectives
      split at run
      · cases run
      · rename_i unit1 check1
        cases unit1
        split at run
        · cases run
        · rename_i unit2 check2
          cases unit2
          generalize structural : scanNextToken_dispatchStructural prep ch = answer at run
          split at run
          · cases run
          · split at run
            · rename_i structuralOut
              exact (dispatchStructural_inFlow_no_success prep structuralOut ch flowPrep allowPrep structural).elim
            · split at run
              · cases run
              · split at run
                · cases run
                · split at run
                  · cases run
                  · split at run
                    · rename_i flowOut dispatched
                      cases run
                      have dispatched' := dispatched
                      simp only [allowPrep,Bool.false_eq_true] at dispatched'
                      exact ⟨flow_dispatch positivePrep framePrep syncPrep dispatched',
                        (dispatchFlowIndicators_preserves_allowDirectives dispatched').trans allowPrep⟩
                    · split at run
                      · cases run
                      · split at run
                        · rename_i blockOut dispatched
                          cases run
                          have dispatched' := dispatched
                          simp only [allowPrep,Bool.false_eq_true] at dispatched'
                          exact ⟨preserved positivePrep framePrep
                          (dispatchBlockIndicators_preserves_flowLevel _ _ _ dispatched')
                          (dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ dispatched'),
                            (dispatchBlockIndicators_preserves_allowDirectives dispatched').trans allowPrep⟩
                        · split at run
                          · cases run
                          · split at run
                            · cases run
                            · rename_i contentOut dispatched
                              cases run
                              have dispatched' := dispatched
                              simp only [allowPrep,Bool.false_eq_true] at dispatched'
                              exact ⟨preserved positivePrep framePrep
                                (dispatchContent_preserves_flowLevel _ _ _ dispatched')
                                (dispatchContent_preserves_simpleKeyStack _ _ _ dispatched'),
                                (dispatchContent_preserves_allowDirectives _ _ _ dispatched').trans allowPrep⟩


lemma close_path_identity {s t : ScannerState} {key : SimpleKeyState}
    (path : FlowClosePath s t) (positive : 0 < s.flowLevel)
    (frame : s.simpleKeyStack[0]? = some key)
    (sync : L4YAML.Proofs.FlowSync.FlowSync s) (noDirectives : s.allowDirectives = false) :
    t.simpleKey = key := by
  induction path with
  | close step zero => exact (next_frame positive frame sync noDirectives step).1.2 zero
  | step step pos rest ih =>
    have next := next_frame positive frame sync noDirectives step
    exact ih pos (next.1.1 pos)
      (L4YAML.Proofs.FlowSync.FlowSync_scanNextToken _ _ sync step) next.2

/-- The actual preprocessing boundary is an exhaustive role split, not
    unconditional preservation. A fresh key is an empty key at the colon. -/
lemma post_close_key_cases {closed prep : ScannerState} {ch : Char} {key : SimpleKeyState}
    (restored : closed.simpleKey = key)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,ch))) :
    prep.simpleKey = key ∨
      (prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos) := by
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape walk with fresh | same
  · exact Or.inr fresh
  · exact Or.inl (same.trans restored)

/-- A genuinely earlier key cannot be a fresh empty-key reservation. -/
lemma post_close_nonempty_identity {closed prep : ScannerState} {ch : Char} {key : SimpleKeyState}
    (restored : closed.simpleKey = key)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,ch)))
    (nonempty : prep.simpleKey.pos.offset < prep.offset) : prep.simpleKey = key := by
  rcases post_close_key_cases restored walk with same | fresh
  · exact same
  · have eq : prep.simpleKey.pos.offset = prep.offset := congrArg YamlPos.offset fresh.2
    omega

lemma opening_frame {s t : ScannerState} {ch : Char}
    (zero : s.flowLevel = 0) (sync : L4YAML.Proofs.FlowSync.FlowSync s)
    (run : scanNextToken_dispatchFlowIndicators s ch = .ok (some t)) :
    t.simpleKeyStack[0]? = some s.simpleKey := by
  have empty : s.simpleKeyStack.size = 0 := sync.2.trans (sync.1.symm.trans zero)
  unfold scanNextToken_dispatchFlowIndicators at run
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals first
    | (cases run; rw [scanFlowSequenceStart_stack_pushed, Array.getElem?_push]; simp [empty])
    | (cases run; rw [scanFlowMappingStart_stack_pushed, Array.getElem?_push]; simp [empty])
    | (simp_all)

lemma original_key_after_path {atOpen opened closed prep : ScannerState} {ch : Char}
    (zero : atOpen.flowLevel = 0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch = .ok (some opened))
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened)
    (positive : 0 < opened.flowLevel) (noDirectives : opened.allowDirectives = false)
    (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (nonempty : prep.simpleKey.pos.offset < prep.offset) :
    prep.simpleKey = atOpen.simpleKey :=
  post_close_nonempty_identity
    (close_path_identity path positive (opening_frame zero sync dispatch) openedSync noDirectives)
    walk nonempty

end L4YAML.Proofs.SavedFramePath

namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-- Consume the universal frame/path producer, not an assumed original line
    at the colon. The earlier-key role remains an explicit boundary. -/
lemma FlowMotion.implicit_key_of_original_frame {start base ending colon value : SurfPos}
    {prior : List Event} {atOpen opened closed prep after : ScannerState} {ch : Char}
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch = .ok (some opened))
    (motion : FlowMotion start base prior opened) (positive : 1 ≤ opened.flowLevel)
    (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (first : ScannerSurfCorr atOpen base) (last : ScannerSurfCorr closed ending)
    (prepared : ScannerSurfCorr prep colon) (colonStep : scanValue prep = .ok after)
    (block : prep.inFlow = false) (possible : (scanValueClearKey prep).simpleKey.possible = true)
    (zero : atOpen.flowLevel = 0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened)
    (freshLine : atOpen.simpleKey.pos.line = atOpen.line)
    (nonempty : prep.simpleKey.pos.offset < prep.offset)
    (inline : GOpt SSeparateInLine ending colon) (delimiter : GLit ':' colon value) :
    ∃ events, TImplicitKey base colon events ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (prior ++ events,[]) := by
  have identity := L4YAML.Proofs.SavedFramePath.original_key_after_path zero sync dispatch openedSync
    positive motion.noDirectives path walk nonempty
  have line : (scanValueClearKey prep).simpleKey.pos.line = atOpen.line := by
    rw [L4YAML.Proofs.KeySnapshot.surviving_clear_identity prep possible, identity, freshLine]
  exact motion.implicit_key_of_runtime_role dispatch positive path walk first last prepared colonStep
    block possible line inline delimiter
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`L4YAML.Proofs.SavedFramePath).isPrefixOf name && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound]).contains do
        throwError "Nonstandard saved-frame dependency: {name}: {axioms}"
      count := count + 1
      Lean.logInfo m!"Standard-only profile: {name}"
  unless count == 18 do throwError "Expected eighteen path declarations including generated helpers; got {count}"
  Lean.logInfo "Saved-frame universal path PASS: 18 standard-only declarations including generated helpers."
  let root := `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowMotion.implicit_key_of_original_frame
  let axioms ← Lean.collectAxioms root
  let mut replayed : Nat := 0
  for claim in axioms do
    unless (#[``propext, ``Classical.choice, ``Quot.sound]).contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do
        throwError "Original-frame consumer replay failed: {claim}"
      replayed := replayed + 1
  Lean.logInfo m!"Original-key consumer PASS: raw={axioms.size}; closed Boolean replay={replayed}/{replayed}. Fresh-empty-key routing and universal R2/B/BF remain OPEN."
