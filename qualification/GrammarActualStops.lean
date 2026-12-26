import L4YAML.Proofs.Serialization.TraceOf.LeafBridge
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
import L4YAML.Proofs.Production.ScalarProduction
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.GrammarActualStops

/-- The actual single-quote collector only returns at an unescaped closing
quote; it cannot leave an immediately adjacent quote unspent. -/
lemma single_loop_not_quote (fuel : Nat) (s : ScannerState) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    (out : String) (t : ScannerState)
    (h : collectSingleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd = .ok (out,t)) :
    t.peek? ≠ some '\'' := by
  induction fuel generalizing s content with
  | zero => simp [collectSingleQuotedLoop] at h
  | succ fuel ih =>
    unfold collectSingleQuotedLoop at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · exact ih _ _ h
      · rename_i hnot
        cases h
        exact hnot
    · simp only [bind,Except.bind,pure,Except.pure] at h
      repeat' split at h
      all_goals first | contradiction | exact ih _ _ h | cases h

lemma single_scan_not_quote {s t : ScannerState} (h : scanSingleQuoted s = .ok t) :
    t.peek? ≠ some '\'' := by
  unfold scanSingleQuoted at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h
  · rename_i pair hp
    obtain ⟨body,tail⟩ := pair
    have hq := single_loop_not_quote _ _ _ _ _ _ _ _ _ hp
    simp only at h
    repeat' split at h
    all_goals cases h
    all_goals exact hq

lemma notQuote_of_native {t : ScannerState} {r : SurfPos}
    (hc : ScannerSurfCorr t r) (hn : t.peek? ≠ some '\'') : NotQuote r := by
  intro rest col he
  subst r
  exact hn ((peek_eq_head_of_corr hc).trans rfl)

lemma tagStop_of_property_follower {t : ScannerState} {r : SurfPos}
    (hc : ScannerSurfCorr t r) (h : propertyScanFollowerOk (.ok t) = true) : TagStop r := by
  unfold propertyScanFollowerOk at h
  simp only [Bool.or_eq_true] at h
  obtain ⟨cs,col⟩ := r
  cases cs with
  | nil => trivial
  | cons x rest =>
    have hp : t.peek? = some x := (peek_eq_head_of_corr hc).trans rfl
    refine ⟨?_,?_⟩ <;> intro he <;> subst x
    all_goals rcases h with h | h
    all_goals simp [propertyFollowerOk,verbatimKeyColonOk,hp,isWhiteSpaceBool,isLineBreakBool,
      isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at h

#print axioms single_scan_not_quote
#print axioms tagStop_of_property_follower
end L4YAML.Tests.Guards.GrammarActualStops
