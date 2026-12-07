import OriginalImplicitHistoryExecuted
import CommonActualColon
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace OriginalImplicitColonReturn
open ImplicitScalarKeyExecuted (input seed stage prep pair keyStepIndex)
open OriginalImplicitExecuted (start)
open RebuiltNestedFixture (result_default_eq)
def rounds (nested : Bool) : Nat := if nested then 2 else 1
lemma stepsFound (n b q : Bool) : ∀ k : Fin (keyStepIndex n+7+2*rounds n),
    (scanNextToken (stage n b q k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma preparationsFound (n b q : Bool) : ∀ j : Fin (rounds n),
    (scanNextToken_preprocess (stage n b q (keyStepIndex n+7+2*j.val))).toOption.join.isSome ∧
    (scanNextToken_preprocess (stage n b q (keyStepIndex n+8+2*j.val))).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma step (n b q : Bool) (k : Nat) (bound : k < keyStepIndex n+7+2*rounds n) :
    scanNextToken (stage n b q k) = .ok (some (stage n b q (k+1))) :=
  result_default_eq _ (stepsFound n b q ⟨k,bound⟩) (seed n b q)
lemma bundleAt (n b q : Bool) (k : Nat) (bound : k ≤ keyStepIndex n+7+2*rounds n) : ScanBundle (stage n b q k) := by
  induction k with
  | zero => exact (scanSeed_depth0 (input n b q)).2.2.2
  | succ k ih => exact (ih (by omega)).step (step n b q k (by omega))
def leaf (j : Nat) : Char := if j = 0 then 'e' else 'f'
/-- Only physical observations of the already controlled mixed mapping/sequence inputs.
No original owner,grammar,after-row,after-layout or consumed-mark premise. -/
lemma observations (n b q : Bool) : ∀ j : Fin (rounds n), let k := keyStepIndex n+7+2*j.val
    (pair n b q k).2 = ':' ∧ (prep n b q k).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives := false,documentEverStarted := true} else prep n b q k)
      ':').toOption = some (some (stage n b q (k+1))) ∧
    (stage n b q k).peek? = some '\n' ∧ (stage n b q k).needIndentCheck = false ∧ LastTokenReal (stage n b q k).tokens ∧
    (stage n b q k).line < (prep n b q k).line ∧ (stage n b q k).col ≠ 0 ∧
    (prep n b q k).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (prep n b q k) ∧
    (pair n b q (k+1)).2 = leaf j.val ∧ (prep n b q (k+1)).inFlow = false ∧
    ((if (prep n b q (k+1)).allowDirectives then {prep n b q (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b q (k+1)).col = 0 →
      atDocumentBoundary (if (prep n b q (k+1)).allowDirectives then {prep n b q (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b q (k+1)) = false) ∧
    (scanNextToken_dispatchContent
      (if (prep n b q (k+1)).allowDirectives then {prep n b q (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b q (k+1))
      (leaf j.val)).toOption = some (stage n b q (k+2)) ∧ (stage n b q (k+1)).col ≤ (prep n b q (k+1)).col := by
  unfold LastTokenReal
  cases n <;> cases b <;> cases q <;> native_decide
lemma turn (n b q : Bool) (j : Fin (rounds n))
    (current : CompletedOwnerFamily (start n b q) [] (stage n b q (keyStepIndex n+7+2*j.val))) :
    CompletedValueTraceOrigins (start n b q) [] (stage n b q (keyStepIndex n+9+2*j.val)) := by
  obtain ⟨colonChar,colonBlock,colonRaw,peek,nic,real,later,nonzero,marked,
    leafChar,leafBlock,notDoc,leafRaw,right⟩ := observations n b q j
  have colonWalk := result_default_eq (scanNextToken_preprocess (stage n b q (keyStepIndex n+7+2*j.val)))
    (preparationsFound n b q j).1 (seed n b q,'?')
  change scanNextToken_preprocess (stage n b q (keyStepIndex n+7+2*j.val)) = .ok (some (prep n b q (keyStepIndex n+7+2*j.val),(pair n b q (keyStepIndex n+7+2*j.val)).2)) at colonWalk
  rw [colonChar] at colonWalk
  have one : keyStepIndex n+7+2*j.val+1 = keyStepIndex n+8+2*j.val := by omega
  have two : keyStepIndex n+7+2*j.val+2 = keyStepIndex n+9+2*j.val := by omega
  rw [one] at colonRaw leafChar leafBlock notDoc leafRaw right
  rw [two] at leafRaw
  have leafWalk := result_default_eq (scanNextToken_preprocess (stage n b q (keyStepIndex n+8+2*j.val)))
    (preparationsFound n b q j).2 (seed n b q,'?')
  change scanNextToken_preprocess (stage n b q (keyStepIndex n+8+2*j.val)) = .ok (some (prep n b q (keyStepIndex n+8+2*j.val),(pair n b q (keyStepIndex n+8+2*j.val)).2)) at leafWalk
  rw [leafChar] at leafWalk
  have next : NextIsSep (stage n b q (keyStepIndex n+7+2*j.val)) := by unfold NextIsSep; rw [peek]; decide
  apply current.actual_colon_value (bundleAt n b q (keyStepIndex n+7+2*j.val) (by have := j.isLt; omega))
    colonWalk colonBlock (RebuiltNestedFixture.ok_of_toOption colonRaw)
    (by simpa only [one] using step n b q (keyStepIndex n+7+2*j.val) (by have := j.isLt; omega)) next nic real later nonzero marked leafWalk leafBlock notDoc
  all_goals first | (unfold leaf; split <;> decide) | exact RebuiltNestedFixture.ok_of_toOption leafRaw | exact right
lemma first (n b q : Bool) : CompletedValueTraceOrigins (start n b q) [] (stage n b q (keyStepIndex n+9)) :=
  turn n b q ⟨0,by cases n <;> decide⟩ (OriginalImplicitHistoryExecuted.family n b q)
lemma returnedFamily (n b q : Bool) : CompletedOwnerFamily (start n b q) [] (stage n b q (keyStepIndex n+9)) :=
  (first n b q).owner_family
lemma second (b q : Bool) : CompletedValueTraceOrigins (start true b q) [] (stage true b q 14) :=
  turn true b q ⟨1,by decide⟩ (returnedFamily true b q)
lemma finalFamily (b q : Bool) : CompletedOwnerFamily (start true b q) [] (stage true b q 14) :=
  (second b q).owner_family
lemma marks (n b q : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b q (keyStepIndex n+9)) = (if n then [0] else []) := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma finalMarks (b q : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage true b q 14) = [] := by cases b <;> cases q <;> native_decide
lemma initialMarks (n b q : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b q (keyStepIndex n+7))=(if n then [0,2] else [0]) := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma connected (b q : Bool) :
    CompletedOwnerFamily (start true b q) [] (stage true b q 10) ∧
    CompletedOwnerFamily (start true b q) [] (stage true b q 12) ∧
    CompletedOwnerFamily (start true b q) [] (stage true b q 14) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b q 10) = [0,2] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b q 12) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b q 14) = [] :=
  ⟨OriginalImplicitHistoryExecuted.family true b q,returnedFamily true b q,finalFamily b q,
    initialMarks true b q,marks true b q,finalMarks b q⟩
end OriginalImplicitColonReturn
