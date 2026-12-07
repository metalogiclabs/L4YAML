import EmptyFramesExecuted
import CommonActualColon
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace EmptyFramesColonReturn
open EmptyFramesExecuted (input start seed dash stage prepared preparedPair)
open RebuiltNestedFixture (result_default_eq)
def rounds (nested : Bool) : Nat := if nested then 2 else 1
lemma stepsFound (n b : Bool) : ∀ k : Fin (3+2*rounds n),
    (scanNextToken (stage n b k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma preparationsFound (n b : Bool) : ∀ j : Fin (rounds n),
    (scanNextToken_preprocess (stage n b (3+2*j.val))).toOption.join.isSome ∧
    (scanNextToken_preprocess (stage n b (4+2*j.val))).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma step (n b : Bool) (k : Nat) (bound : k < 3+2*rounds n) :
    scanNextToken (stage n b k) = .ok (some (stage n b (k+1))) :=
  result_default_eq _ (stepsFound n b ⟨k,bound⟩) (seed n b)
lemma bundleAt (n b : Bool) (k : Nat) (bound : k ≤ 3+2*rounds n) : ScanBundle (stage n b k) := by
  induction k with
  | zero => exact EmptyFramesExecuted.dashBundle n b
  | succ k ih => exact (ih (by omega)).step (step n b k (by omega))
def leaf (j : Nat) : Char := if j = 0 then 'd' else 'e'
/-- Only physical observations of the already controlled depth2 empty inputs.
No original owner,grammar,after-row,after-layout or consumed-mark premise. -/
lemma observations (n b : Bool) : ∀ j : Fin (rounds n), let k := 3+2*j.val
    (preparedPair n b k).2 = ':' ∧ (prepared n b k).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b k).allowDirectives then {prepared n b k with allowDirectives := false,documentEverStarted := true} else prepared n b k)
      ':').toOption = some (some (stage n b (k+1))) ∧
    (stage n b k).peek? = some (if j.val = 0 then ' ' else '\n') ∧ (stage n b k).needIndentCheck = false ∧ LastTokenReal (stage n b k).tokens ∧
    (stage n b k).line < (prepared n b k).line ∧ (stage n b k).col ≠ 0 ∧
    (prepared n b k).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (prepared n b k) ∧
    (preparedPair n b (k+1)).2 = leaf j.val ∧ (prepared n b (k+1)).inFlow = false ∧
    ((if (prepared n b (k+1)).allowDirectives then {prepared n b (k+1) with allowDirectives := false,documentEverStarted := true} else prepared n b (k+1)).col = 0 →
      atDocumentBoundary (if (prepared n b (k+1)).allowDirectives then {prepared n b (k+1) with allowDirectives := false,documentEverStarted := true} else prepared n b (k+1)) = false) ∧
    (scanNextToken_dispatchContent
      (if (prepared n b (k+1)).allowDirectives then {prepared n b (k+1) with allowDirectives := false,documentEverStarted := true} else prepared n b (k+1))
      (leaf j.val)).toOption = some (stage n b (k+2)) ∧ (stage n b (k+1)).col ≤ (prepared n b (k+1)).col := by
  unfold LastTokenReal
  cases n <;> cases b <;> native_decide
lemma turn (n b : Bool) (j : Fin (rounds n))
    (current : CompletedOwnerFamily (start n b) [] (stage n b (3+2*j.val))) :
    CompletedValueTraceOrigins (start n b) [] (stage n b (5+2*j.val)) := by
  obtain ⟨colonChar,colonBlock,colonRaw,peek,nic,real,later,nonzero,marked,
    leafChar,leafBlock,notDoc,leafRaw,right⟩ := observations n b j
  have colonWalk := result_default_eq (scanNextToken_preprocess (stage n b (3+2*j.val)))
    (preparationsFound n b j).1 (seed n b,'?')
  change scanNextToken_preprocess (stage n b (3+2*j.val)) = .ok (some (prepared n b (3+2*j.val),(preparedPair n b (3+2*j.val)).2)) at colonWalk
  rw [colonChar] at colonWalk
  have one : 3+2*j.val+1 = 4+2*j.val := by omega
  have two : 3+2*j.val+2 = 5+2*j.val := by omega
  rw [one] at colonRaw leafChar leafBlock notDoc leafRaw right
  rw [two] at leafRaw
  have leafWalk := result_default_eq (scanNextToken_preprocess (stage n b (4+2*j.val)))
    (preparationsFound n b j).2 (seed n b,'?')
  change scanNextToken_preprocess (stage n b (4+2*j.val)) = .ok (some (prepared n b (4+2*j.val),(preparedPair n b (4+2*j.val)).2)) at leafWalk
  rw [leafChar] at leafWalk
  have next : NextIsSep (stage n b (3+2*j.val)) := by
    by_cases zero : j.val = 0
    · rw [if_pos zero] at peek
      unfold NextIsSep
      rw [peek]
      decide
    · rw [if_neg zero] at peek
      unfold NextIsSep
      rw [peek]
      decide
  apply current.actual_colon_value (bundleAt n b (3+2*j.val) (by have := j.isLt; omega))
    colonWalk colonBlock (RebuiltNestedFixture.ok_of_toOption colonRaw)
    (by simpa only [one] using step n b (3+2*j.val) (by have := j.isLt; omega)) next nic real later nonzero marked leafWalk leafBlock notDoc
  all_goals first | (unfold leaf; split <;> decide) | exact RebuiltNestedFixture.ok_of_toOption leafRaw | exact right
lemma first (n b : Bool) : CompletedValueTraceOrigins (start n b) [] (stage n b 5) :=
  turn n b ⟨0,by cases n <;> decide⟩ (EmptyFramesExecuted.finalFamily n b)
lemma returnedFamily (n b : Bool) : CompletedOwnerFamily (start n b) [] (stage n b 5) :=
  (first n b).owner_family
lemma second (b : Bool) : CompletedValueTraceOrigins (start true b) [] (stage true b 7) :=
  turn true b ⟨1,by decide⟩ (returnedFamily true b)
lemma finalFamily (b : Bool) : CompletedOwnerFamily (start true b) [] (stage true b 7) :=
  (second b).owner_family
lemma marks (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b 5) = (if n then [0] else []) := by
  cases n <;> cases b <;> native_decide
lemma finalMarks (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage true b 7) = [] := by cases b <;> native_decide
lemma connected (b : Bool) :
    CompletedOwnerFamily (start true b) [] (stage true b 3) ∧
    CompletedOwnerFamily (start true b) [] (stage true b 5) ∧
    CompletedOwnerFamily (start true b) [] (stage true b 7) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 3) = [0,2] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 5) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 7) = [] ∧
    (scan (input true b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input true b)).isOk = true :=
  ⟨EmptyFramesExecuted.finalFamily true b,returnedFamily true b,finalFamily b,
    EmptyFramesExecuted.marked true b,marks true b,finalMarks b,EmptyFramesExecuted.accepted true b⟩
end EmptyFramesColonReturn
