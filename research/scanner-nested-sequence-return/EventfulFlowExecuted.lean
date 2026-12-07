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
namespace EventfulFlowExecuted
open RebuiltNestedFixture (result_default_eq ok_of_toOption)
def input (n b : Bool) := implicitFlowInput n b "[&a a]"
def seed (n b : Bool) := scanSeed (input n b)
def start (n b : Bool) : SurfPos := ⟨(input n b).toList,0⟩
def stage (n b : Bool) : Nat → ScannerState
  | 0 => seed n b
  | k+1 => (scanNextToken (stage n b k)).toOption.join.getD (seed n b)
def pair (n b : Bool) (k : Nat) := (scanNextToken_preprocess (stage n b k)).toOption.join.getD (seed n b,'?')
abbrev prep (n b : Bool) (k : Nat) := (pair n b k).1
def firstIndex (n : Bool) := if n then 3 else 2
def keyIndex (n : Bool) (j : Fin 2) := firstIndex n+7*j.val
def beforeEvents (j : Fin 2) : List Event := if j.val=0 then [] else [.defineAnchor "a"]
lemma bounds (n : Bool) : 2≤firstIndex n ∧ firstIndex n≤3 := by cases n <;> decide
lemma stepsFound (n b : Bool) : ∀ k : Fin 16,(scanNextToken (stage n b k)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma prepsFound (n b : Bool) : ∀ k : Fin 16,(scanNextToken_preprocess (stage n b k)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma step (n b : Bool) (k : Nat) (bound : k<16) : scanNextToken (stage n b k)=.ok (some (stage n b (k+1))) :=
  result_default_eq _ (stepsFound n b ⟨k,bound⟩) (seed n b)
lemma walk (n b : Bool) (k : Nat) (bound : k<16) :
    scanNextToken_preprocess (stage n b k)=.ok (some (prep n b k,(pair n b k).2)) :=
  result_default_eq _ (prepsFound n b ⟨k,bound⟩) (seed n b,'?')
lemma bundleAt (n b : Bool) (k : Nat) (bound : k≤16) : ScanBundle (stage n b k) := by
  induction k with
  | zero => exact (scanSeed_depth0 (input n b)).2.2.2
  | succ k ih => exact (ih (by omega)).step (step n b k (by omega))
lemma corrAt (n b : Bool) (k : Nat) (bound : k≤16) : ∃ cursor, ScannerSurfCorr (stage n b k) cursor := by
  induction k with
  | zero =>
    obtain ⟨_,_,_,_,cursor,_,_,_,_,corr,_⟩ := (scanSeed_depth0 (input n b)).2.2.1
    exact ⟨cursor,corr⟩
  | succ k ih =>
    obtain ⟨cursor,corr⟩ := ih (by omega)
    exact scanNextToken_corr _ _ corr _ (step n b k (by omega))
lemma initialZero (n b : Bool) : ∀ k : Fin 4,k.val≤firstIndex n → (stage n b k.val).flowLevel=0 := by
  cases n <;> cases b <;> native_decide
lemma firstSurface (n b : Bool) : SDepth0 (start n b) (stage n b (firstIndex n)) := by
  have produces : ∀ k,k≤firstIndex n → SDepth0 (start n b) (stage n b k) := by
    intro k
    induction k with
    | zero => intro _; exact (scanSeed_depth0 (input n b)).2.2.1
    | succ k ih =>
      intro bound
      have upper := bounds n
      exact (ih (by omega)).step (step n b k (by omega))
        (initialZero n b ⟨k,by omega⟩ (show k≤firstIndex n by omega)) (initialZero n b ⟨k+1,by omega⟩ bound)
        (bundleAt n b k (by omega))
  exact produces _ (Nat.le_refl _)
lemma flags (n b : Bool) (j : Fin 2) : let k:=keyIndex n j
    (pair n b k).2='[' ∧ (stage n b k).flowLevel=0 ∧
    (stage n b k).directivesPresent=false ∧
    goOut (prep n b k).tokens.toList []=(beforeEvents j,[]) ∧
    (scanNextToken_dispatchFlowIndicators (prep n b k) '[').toOption=some (some (stage n b (k+1))) ∧
    (prep n b k).flowLevel=0 ∧ L4YAML.Proofs.FlowSync.FlowSync (prep n b k) ∧
    L4YAML.Proofs.FlowSync.FlowSync (stage n b (k+1)) ∧ 1≤(stage n b (k+1)).flowLevel ∧
    (prep n b k).simpleKey.pos=(prep n b k).currentPos ∧
    1≤(stage n b (k+2)).flowLevel ∧ 1≤(stage n b (k+3)).flowLevel ∧
    (stage n b (k+4)).flowLevel=0 ∧ (stage n b (k+4)).peekBack?=some ']' ∧
    (pair n b (k+4)).2=':' ∧
    (scanNextToken_dispatchBlockIndicators (prep n b (k+4)) ':').toOption=some (some (stage n b (k+5))) ∧
    (prep n b (k+4)).inFlow=false ∧ (scanValueClearKey (prep n b (k+4))).simpleKey.possible=true ∧
    (prep n b (k+4)).simpleKey.pos.offset<(prep n b (k+4)).offset ∧
    goOut (stage n b (k+4)).tokens.toList []=(beforeEvents j++[.defineAnchor "a"],[]) := by
  unfold L4YAML.Proofs.FlowSync.FlowSync
  revert j
  cases n <;> cases b <;> native_decide
lemma path (n b : Bool) (j : Fin 2) : FlowClosePath (stage n b (keyIndex n j+1)) (stage n b (keyIndex n j+4)) := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p2,p3,z4,_⟩ := flags n b j
  exact .step (step n b _ (by unfold keyIndex; omega)) p2
    (.step (step n b _ (by unfold keyIndex; omega)) p3 (.close (step n b _ (by unfold keyIndex; omega)) z4))
lemma sourceAt (n b : Bool) (j : Fin 2)
    (surface : SDepth0 (start n b) (stage n b (keyIndex n j))) :
    ∃ first, ScannerSurfCorr (prep n b (keyIndex n j)) first ∧
      FlowMotion (start n b) first (beforeEvents j) (stage n b (keyIndex n j+1)) := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨character,zero,clear,events,_,_,_,_,positive,_⟩ := flags n b j
  have walking:=walk n b (keyIndex n j) (by unfold keyIndex; omega)
  rw [character] at walking
  obtain ⟨slot,corr⟩ := corrAt n b (keyIndex n j) (by unfold keyIndex; omega)
  obtain ⟨first,prepared⟩ := scanNextToken_preprocess_corr _ _ corr _ _ walking
  exact ⟨first,prepared,FlowMotion.open (step n b _ (by unfold keyIndex; omega)) zero positive walking prepared events
    surface clear (bundleAt n b _ (by unfold keyIndex; omega))⟩
lemma firstSource (n b : Bool) : ∃ first, ScannerSurfCorr (prep n b (keyIndex n ⟨0,by decide⟩)) first ∧
    FlowMotion (start n b) first [] (stage n b (keyIndex n ⟨0,by decide⟩+1)) := sourceAt n b ⟨0,by decide⟩ (firstSurface n b)
lemma betweenZero (n b : Bool) : ∀ k : Fin 4,(stage n b (firstIndex n+4+k.val)).flowLevel=0 := by
  cases n <;> cases b <;> native_decide
lemma secondSurface (n b : Bool) : SDepth0 (start n b) (stage n b (keyIndex n ⟨1,by decide⟩)) := by
  obtain ⟨first,_,motion⟩ := firstSource n b
  have positive := (flags n b ⟨0,by decide⟩).2.2.2.2.2.2.2.2.1
  have surface := (motion.close_path positive (path n b ⟨0,by decide⟩)).1
  have upper := bounds n
  have s1 := surface.step (step n b (firstIndex n+4) (by omega))
    (betweenZero n b ⟨0,by decide⟩) (betweenZero n b ⟨1,by decide⟩) (bundleAt n b _ (by omega))
  have s2 := s1.step (step n b (firstIndex n+5) (by omega))
    (betweenZero n b ⟨1,by decide⟩) (betweenZero n b ⟨2,by decide⟩) (bundleAt n b _ (by omega))
  exact s2.step (step n b (firstIndex n+6) (by omega))
    (betweenZero n b ⟨2,by decide⟩) (betweenZero n b ⟨3,by decide⟩) (bundleAt n b _ (by omega))
lemma source (n b : Bool) (j : Fin 2) : ∃ first, ScannerSurfCorr (prep n b (keyIndex n j)) first ∧
    FlowMotion (start n b) first (beforeEvents j) (stage n b (keyIndex n j+1)) := by
  apply sourceAt n b j
  have alternatives : j=⟨0,by decide⟩ ∨ j=⟨1,by decide⟩ := by
    have bound:=j.isLt
    by_cases zero : j.val=0
    · exact Or.inl (Fin.ext zero)
    · apply Or.inr
      apply Fin.ext
      change j.val=1
      omega
  rcases alternatives with rfl | rfl
  · exact firstSurface n b
  · exact secondSurface n b
lemma actualKey (n b : Bool) (j : Fin 2) : ∃ first colon value,
    TImplicitKey first colon [.defineAnchor "a"] ∧
    ScannerSurfCorr (prep n b (keyIndex n j+4)) colon ∧ GLit ':' colon value ∧
    ScannerSurfCorr (stage n b (keyIndex n j+5)) value ∧
    goOut (stage n b (keyIndex n j+4)).tokens.toList []=(beforeEvents j++[.defineAnchor "a"],[]) := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨first,atFirst,motion⟩ := source n b j
  obtain ⟨_,_,_,_,raw,zero,sync,openedSync,positive,fresh,_,_,_,back,character,colonRaw,block,live,nonempty,observed⟩ := flags n b j
  have walking:=walk n b (keyIndex n j+4) (by unfold keyIndex; omega)
  rw [character] at walking
  obtain ⟨colon,value,keyEvents,prepared,token,corr,key,coupled⟩ := motion.actual_implicit_key
    (ok_of_toOption raw) atFirst zero sync openedSync positive fresh (path n b j) (Or.inl back)
    walking (ok_of_toOption colonRaw) block live nonempty
  have same : keyEvents=[.defineAnchor "a"] :=
    List.append_cancel_left (congrArg Prod.fst (coupled.symm.trans observed))
  subst keyEvents
  exact ⟨first,colon,value,key,prepared,token,corr,observed⟩
lemma accepted (n b : Bool) : (scan (input n b)).isOk=true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk=true := by
  cases n <;> cases b <;> native_decide
end EventfulFlowExecuted
