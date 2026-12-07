import FlowValueOriginalCycle
import CommonActualColon
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace FlowValueOriginalAncestorReturn
open FlowValueKeyExecuted (input seed start stage prep pair firstIndex valueLength valueEvents)
open RebuiltNestedFixture (result_default_eq)
def rounds (nested : Bool) : Nat := if nested then 2 else 1
lemma stepsFound (n b v : Bool) : ∀ k : Fin (firstIndex n+12+valueLength v+2*rounds n),
    (scanNextToken (stage n b v k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma preparationsFound (n b v : Bool) : ∀ j : Fin (rounds n),
    (scanNextToken_preprocess (stage n b v (firstIndex n+12+valueLength v+2*j.val))).toOption.join.isSome ∧
    (scanNextToken_preprocess (stage n b v (firstIndex n+13+valueLength v+2*j.val))).toOption.join.isSome := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma step (n b v : Bool) (k : Nat) (bound : k < firstIndex n+12+valueLength v+2*rounds n) :
    scanNextToken (stage n b v k) = .ok (some (stage n b v (k+1))) :=
  result_default_eq _ (stepsFound n b v ⟨k,bound⟩) (seed n b v)
lemma bundleAt (n b v : Bool) (k : Nat) (bound : k ≤ firstIndex n+12+valueLength v+2*rounds n) : ScanBundle (stage n b v k) := by
  induction k with
  | zero => exact (scanSeed_depth0 (input n b v)).2.2.2
  | succ k ih => exact (ih (by omega)).step (step n b v k (by omega))
def leaf (j : Nat) : Char := if j = 0 then 'e' else 'f'
/-- Only physical observations of the already controlled mixed mapping/sequence inputs.
No original owner,grammar,after-row,after-layout or consumed-mark premise. -/
lemma observations (n b v : Bool) : ∀ j : Fin (rounds n), let k := firstIndex n+12+valueLength v+2*j.val
    (pair n b v k).2 = ':' ∧ (prep n b v k).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b v k).allowDirectives then {prep n b v k with allowDirectives := false,documentEverStarted := true} else prep n b v k)
      ':').toOption = some (some (stage n b v (k+1))) ∧
    (stage n b v k).peek? = some '\n' ∧ (stage n b v k).needIndentCheck = false ∧ LastTokenReal (stage n b v k).tokens ∧
    (stage n b v k).line < (prep n b v k).line ∧ (stage n b v k).col ≠ 0 ∧
    (prep n b v k).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (prep n b v k) ∧
    (pair n b v (k+1)).2 = leaf j.val ∧ (prep n b v (k+1)).inFlow = false ∧
    ((if (prep n b v (k+1)).allowDirectives then {prep n b v (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b v (k+1)).col = 0 →
      atDocumentBoundary (if (prep n b v (k+1)).allowDirectives then {prep n b v (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b v (k+1)) = false) ∧
    (scanNextToken_dispatchContent
      (if (prep n b v (k+1)).allowDirectives then {prep n b v (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b v (k+1))
      (leaf j.val)).toOption = some (stage n b v (k+2)) ∧ (stage n b v (k+1)).col ≤ (prep n b v (k+1)).col := by
  unfold LastTokenReal
  cases n <;> cases b <;> cases v <;> native_decide
lemma turn (n b v : Bool) (j : Fin (rounds n))
    (current : CompletedOwnerFamily (start n b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage n b v (firstIndex n+12+valueLength v+2*j.val))) :
    CompletedValueTraceOrigins (start n b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage n b v (firstIndex n+14+valueLength v+2*j.val)) := by
  obtain ⟨colonChar,colonBlock,colonRaw,peek,nic,real,later,nonzero,marked,
    leafChar,leafBlock,notDoc,leafRaw,right⟩ := observations n b v j
  have colonWalk := result_default_eq (scanNextToken_preprocess (stage n b v (firstIndex n+12+valueLength v+2*j.val)))
    (preparationsFound n b v j).1 (seed n b v,'?')
  change scanNextToken_preprocess (stage n b v (firstIndex n+12+valueLength v+2*j.val)) = .ok (some (prep n b v (firstIndex n+12+valueLength v+2*j.val),(pair n b v (firstIndex n+12+valueLength v+2*j.val)).2)) at colonWalk
  rw [colonChar] at colonWalk
  have one : firstIndex n+12+valueLength v+2*j.val+1 = firstIndex n+13+valueLength v+2*j.val := by omega
  have two : firstIndex n+12+valueLength v+2*j.val+2 = firstIndex n+14+valueLength v+2*j.val := by omega
  rw [one] at colonRaw leafChar leafBlock notDoc leafRaw right
  rw [two] at leafRaw
  have leafWalk := result_default_eq (scanNextToken_preprocess (stage n b v (firstIndex n+13+valueLength v+2*j.val)))
    (preparationsFound n b v j).2 (seed n b v,'?')
  change scanNextToken_preprocess (stage n b v (firstIndex n+13+valueLength v+2*j.val)) = .ok (some (prep n b v (firstIndex n+13+valueLength v+2*j.val),(pair n b v (firstIndex n+13+valueLength v+2*j.val)).2)) at leafWalk
  rw [leafChar] at leafWalk
  have next : NextIsSep (stage n b v (firstIndex n+12+valueLength v+2*j.val)) := by unfold NextIsSep; rw [peek]; decide
  apply current.actual_colon_value (bundleAt n b v (firstIndex n+12+valueLength v+2*j.val) (by have := j.isLt; omega))
    colonWalk colonBlock (RebuiltNestedFixture.ok_of_toOption colonRaw)
    (by simpa only [one] using step n b v (firstIndex n+12+valueLength v+2*j.val) (by have := j.isLt; omega)) next nic real later nonzero marked leafWalk leafBlock notDoc
  all_goals first | (unfold leaf; split <;> decide) | exact RebuiltNestedFixture.ok_of_toOption leafRaw | exact right
lemma first (n b v : Bool) : CompletedValueTraceOrigins (start n b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage n b v (firstIndex n+14+valueLength v)) := by
  have actual:=turn n b v ⟨0,by cases n <;> decide⟩ (FlowValueOriginalExecuted.family n b v)
  simpa only [Nat.mul_zero,Nat.add_zero] using actual
lemma returnedFamily (n b v : Bool) : CompletedOwnerFamily (start n b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage n b v (firstIndex n+14+valueLength v)) :=
  (first n b v).owner_family
lemma second (b v : Bool) : CompletedValueTraceOrigins (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage true b v (19+valueLength v)) := by
  have index : firstIndex true+12+valueLength v+2*(1:Nat)=firstIndex true+14+valueLength v := by omega
  have current : CompletedOwnerFamily (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"])
      (stage true b v (firstIndex true+12+valueLength v+2*(1:Nat))) := by
    rw [index]
    exact returnedFamily true b v
  have actual:=turn true b v ⟨1,by decide⟩ current
  have finalIndex : firstIndex true+14+valueLength v+2*(1:Nat)=19+valueLength v := by simp [firstIndex];omega
  simpa only [finalIndex] using actual
lemma finalFamily (b v : Bool) : CompletedOwnerFamily (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage true b v (19+valueLength v)) :=
  (second b v).owner_family
lemma marks (n b v : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b v (firstIndex n+14+valueLength v)) = (if n then [0] else []) := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma finalMarks (b v : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage true b v (19+valueLength v)) = [] := by cases b <;> cases v <;> native_decide
lemma initialMarks (n b v : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b v (firstIndex n+12+valueLength v))=(if n then [0,2] else [0]) := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma connected (b v : Bool) :
    CompletedOwnerFamily (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage true b v (15+valueLength v)) ∧
    CompletedOwnerFamily (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage true b v (17+valueLength v)) ∧
    CompletedOwnerFamily (start true b v) (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"]) (stage true b v (19+valueLength v)) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b v (15+valueLength v)) = [0,2] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b v (17+valueLength v)) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b v (19+valueLength v)) = [] :=
  ⟨FlowValueOriginalExecuted.family true b v,returnedFamily true b v,finalFamily b v,
    initialMarks true b v,marks true b v,finalMarks b v⟩
end FlowValueOriginalAncestorReturn
