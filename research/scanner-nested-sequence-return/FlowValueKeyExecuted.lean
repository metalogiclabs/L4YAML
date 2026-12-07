import EventfulImplicitFrames
import ImplicitFlowEventControl
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace FlowValueKeyExecuted
open RebuiltNestedFixture (result_default_eq ok_of_toOption)
def input (n b v : Bool) := (implicitFlowInput n b "[&a a]").replace ": b\n" (if v then ": [&v b]\n" else ": [*a]\n")
def seed (n b v : Bool) := scanSeed (input n b v)
def start (n b v : Bool) : SurfPos := ⟨(input n b v).toList,0⟩
def stage (n b v : Bool) : Nat → ScannerState
  | 0 => seed n b v
  | k+1 => (scanNextToken (stage n b v k)).toOption.join.getD (seed n b v)
def pair (n b v : Bool) (k : Nat) := (scanNextToken_preprocess (stage n b v k)).toOption.join.getD (seed n b v,'?')
abbrev prep (n b v : Bool) (k : Nat) := (pair n b v k).1
def firstIndex (n : Bool) := if n then 3 else 2
def valueLength (v : Bool) : Nat := if v then 4 else 3
def valueEvents (v : Bool) : List Event := if v then [.defineAnchor "v"] else [.useAlias "a"]
def keyIndex (n v : Bool) (j : Fin 2) := firstIndex n+(6+valueLength v)*j.val
def beforeEvents (v : Bool) (j : Fin 2) : List Event := if j.val=0 then [] else [.defineAnchor "a"]++valueEvents v
lemma valueBounds (v : Bool) : 3≤valueLength v ∧ valueLength v≤4 := by cases v <;> decide
lemma bounds (n : Bool) : 2≤firstIndex n ∧ firstIndex n≤3 := by cases n <;> decide
lemma stepsFound (n b v : Bool) : ∀ k : Fin (firstIndex n+12+valueLength v),(scanNextToken (stage n b v k)).toOption.join.isSome := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma prepsFound (n b v : Bool) : ∀ k : Fin (firstIndex n+12+valueLength v),(scanNextToken_preprocess (stage n b v k)).toOption.join.isSome := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma step (n b v : Bool) (k : Nat) (bound : k<firstIndex n+12+valueLength v) : scanNextToken (stage n b v k)=.ok (some (stage n b v (k+1))) :=
  result_default_eq _ (stepsFound n b v ⟨k,bound⟩) (seed n b v)
lemma walk (n b v : Bool) (k : Nat) (bound : k<firstIndex n+12+valueLength v) :
    scanNextToken_preprocess (stage n b v k)=.ok (some (prep n b v k,(pair n b v k).2)) :=
  result_default_eq _ (prepsFound n b v ⟨k,bound⟩) (seed n b v,'?')
lemma bundleAt (n b v : Bool) (k : Nat) (bound : k≤firstIndex n+12+valueLength v) : ScanBundle (stage n b v k) := by
  induction k with
  | zero => exact (scanSeed_depth0 (input n b v)).2.2.2
  | succ k ih => exact (ih (by omega)).step (step n b v k (by omega))
lemma corrAt (n b v : Bool) (k : Nat) (bound : k≤firstIndex n+12+valueLength v) : ∃ cursor, ScannerSurfCorr (stage n b v k) cursor := by
  induction k with
  | zero =>
    obtain ⟨_,_,_,_,cursor,_,_,_,_,corr,_⟩ := (scanSeed_depth0 (input n b v)).2.2.1
    exact ⟨cursor,corr⟩
  | succ k ih =>
    obtain ⟨cursor,corr⟩ := ih (by omega)
    exact scanNextToken_corr _ _ corr _ (step n b v k (by omega))
lemma initialZero (n b v : Bool) : ∀ k : Fin 4,k.val≤firstIndex n → (stage n b v k.val).flowLevel=0 := by
  cases n <;> cases b <;> cases v <;> native_decide
lemma firstSurface (n b v : Bool) : SDepth0 (start n b v) (stage n b v (firstIndex n)) := by
  have produces : ∀ k,k≤firstIndex n → SDepth0 (start n b v) (stage n b v k) := by
    intro k
    induction k with
    | zero => intro _; exact (scanSeed_depth0 (input n b v)).2.2.1
    | succ k ih =>
      intro bound
      have upper := bounds n
      have vb:=valueBounds v
      exact (ih (by omega)).step (step n b v k (by omega))
        (initialZero n b v ⟨k,by omega⟩ (show k≤firstIndex n by omega)) (initialZero n b v ⟨k+1,by omega⟩ bound)
        (bundleAt n b v k (by omega))
  exact produces _ (Nat.le_refl _)
lemma flags (n b v : Bool) (j : Fin 2) : let k:=keyIndex n v j
    (pair n b v k).2='[' ∧ (stage n b v k).flowLevel=0 ∧
    (stage n b v k).directivesPresent=false ∧
    goOut (prep n b v k).tokens.toList []=(beforeEvents v j,[]) ∧
    (scanNextToken_dispatchFlowIndicators (prep n b v k) '[').toOption=some (some (stage n b v (k+1))) ∧
    (prep n b v k).flowLevel=0 ∧ L4YAML.Proofs.FlowSync.FlowSync (prep n b v k) ∧
    L4YAML.Proofs.FlowSync.FlowSync (stage n b v (k+1)) ∧ 1≤(stage n b v (k+1)).flowLevel ∧
    (prep n b v k).simpleKey.pos=(prep n b v k).currentPos ∧
    1≤(stage n b v (k+2)).flowLevel ∧ 1≤(stage n b v (k+3)).flowLevel ∧
    (stage n b v (k+4)).flowLevel=0 ∧ (stage n b v (k+4)).peekBack?=some ']' ∧
    (pair n b v (k+4)).2=':' ∧
    (scanNextToken_dispatchBlockIndicators (prep n b v (k+4)) ':').toOption=some (some (stage n b v (k+5))) ∧
    (prep n b v (k+4)).inFlow=false ∧ (scanValueClearKey (prep n b v (k+4))).simpleKey.possible=true ∧
    (prep n b v (k+4)).simpleKey.pos.offset<(prep n b v (k+4)).offset ∧
    goOut (stage n b v (k+4)).tokens.toList []=(beforeEvents v j++[.defineAnchor "a"],[]) := by
  unfold L4YAML.Proofs.FlowSync.FlowSync
  revert j
  cases n <;> cases b <;> cases v <;> native_decide
lemma path (n b v : Bool) (j : Fin 2) : FlowClosePath (stage n b v (keyIndex n v j+1)) (stage n b v (keyIndex n v j+4)) := by
  have upper:=bounds n
  have vb:=valueBounds v
  have jBound:=j.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p2,p3,z4,_⟩ := flags n b v j
  exact .step (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) p2
    (.step (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) p3 (.close (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) z4))
lemma sourceAt (n b v : Bool) (j : Fin 2)
    (surface : SDepth0 (start n b v) (stage n b v (keyIndex n v j))) :
    ∃ first, ScannerSurfCorr (prep n b v (keyIndex n v j)) first ∧
      FlowMotion (start n b v) first (beforeEvents v j) (stage n b v (keyIndex n v j+1)) := by
  have upper:=bounds n
  have vb:=valueBounds v
  have jBound:=j.isLt
  obtain ⟨character,zero,clear,events,_,_,_,_,positive,_⟩ := flags n b v j
  have walking:=walk n b v (keyIndex n v j) (by cases v <;> simp [keyIndex,valueLength] <;> omega)
  rw [character] at walking
  obtain ⟨slot,corr⟩ := corrAt n b v (keyIndex n v j) (by cases v <;> simp [keyIndex,valueLength] <;> omega)
  obtain ⟨first,prepared⟩ := scanNextToken_preprocess_corr _ _ corr _ _ walking
  exact ⟨first,prepared,FlowMotion.open (step n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega)) zero positive walking prepared events
    surface clear (bundleAt n b v _ (by cases v <;> simp [keyIndex,valueLength] <;> omega))⟩
lemma firstSource (n b v : Bool) : ∃ first, ScannerSurfCorr (prep n b v (keyIndex n v ⟨0,by decide⟩)) first ∧
    FlowMotion (start n b v) first [] (stage n b v (keyIndex n v ⟨0,by decide⟩+1)) := sourceAt n b v ⟨0,by decide⟩ (firstSurface n b v)
lemma accepted (n b v : Bool) : (scan (input n b v)).isOk=true ∧ (L4YAML.TokenParser.parseYaml (input n b v)).isOk=true := by
  cases n <;> cases b <;> cases v <;> native_decide
end FlowValueKeyExecuted
