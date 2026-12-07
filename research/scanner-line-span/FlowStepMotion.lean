module
public import IndicatorMotion
public import PlainMotion
public import PropertyMotion
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerAllowDirectives

lemma dispatchContent_motion_inFlow {s next : ScannerState} {ch : Char}
    (flow : s.inFlow = true) (run : scanNextToken_dispatchContent s ch = .ok next) : Motion s next := by
  unfold scanNextToken_dispatchContent at run
  generalize tagged : scanTag s = tagResult at run
  generalize plain : scanPlainScalar s = plainResult at run
  simp only [flow,ite_eq_left] at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals first
    | (have moved := scanAnchorOrAlias_motion (s := s) true (by assumption)
       cases run; exact moved.same_target rfl rfl rfl rfl)
    | (have moved := scanAnchorOrAlias_motion (s := s) false (by assumption)
       cases run; exact moved)
    | (cases run <;> exact scanTag_motion tagged)
    | (have moved := scanDoubleQuoted_motion (s := s) (by assumption)
       cases run; exact moved.same_target rfl rfl rfl rfl)
    | (have moved := scanSingleQuoted_motion (s := s) (by assumption)
       cases run; exact moved.same_target rfl rfl rfl rfl)
    | (cases run <;> exact scanPlainScalar_motion plain)

lemma dispatchBlock_motion_inFlow {s next : ScannerState} {ch : Char}
    (flow : s.inFlow = true) (run : scanNextToken_dispatchBlockIndicators s ch = .ok (some next)) : Motion s next := by
  unfold scanNextToken_dispatchBlockIndicators at run
  simp only [flow,Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  split at run
  · split at run
    · cases run
    · rename_i result key
      simp only [Except.ok.injEq,Option.some.injEq] at run
      subst next
      exact scanKey_motion key
  · split at run
    · split at run
      · cases run
      · rename_i result value
        simp only [Except.ok.injEq,Option.some.injEq] at run
        subst next
        exact scanValue_motion value
    · cases run

lemma scanNextToken_runtime_motion_inFlow {s next : ScannerState}
    (flow : s.inFlow = true) (noDirectives : s.allowDirectives = false)
    (run : scanNextToken s = .ok (some next)) : Motion s next ∧ next.allowDirectives = false := by
  unfold scanNextToken at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  split at run
  · cases run
  · split at run
    · cases run
    · rename_i prep ch preprocessed
      have initial := preprocess_motion preprocessed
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
                      exact ⟨initial.trans (dispatchFlow_motion dispatched'),
                        (dispatchFlowIndicators_preserves_allowDirectives dispatched').trans allowPrep⟩
                    · split at run
                      · cases run
                      · split at run
                        · rename_i blockOut dispatched
                          cases run
                          have dispatched' := dispatched
                          simp only [allowPrep,Bool.false_eq_true] at dispatched'
                          exact ⟨initial.trans (dispatchBlock_motion_inFlow flowPrep dispatched'),
                            (dispatchBlockIndicators_preserves_allowDirectives dispatched').trans allowPrep⟩
                        · split at run
                          · cases run
                          · split at run
                            · cases run
                            · rename_i contentOut dispatched
                              cases run
                              have dispatched' := dispatched
                              simp only [allowPrep,Bool.false_eq_true] at dispatched'
                              exact ⟨initial.trans (dispatchContent_motion_inFlow flowPrep dispatched'),
                                (dispatchContent_preserves_allowDirectives _ _ _ dispatched').trans allowPrep⟩

lemma scanNextToken_motion_inFlow {s next : ScannerState}
    (flow : s.inFlow = true) (noDirectives : s.allowDirectives = false)
    (run : scanNextToken s = .ok (some next)) : Motion s next :=
  (scanNextToken_runtime_motion_inFlow flow noDirectives run).1

end L4YAML.Proofs.CursorSpan
end
