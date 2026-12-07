import ActualImplicitScalarColon
import ImplicitSequenceMapControl
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace ImplicitScalarKeyExecuted
open RebuiltNestedFixture (result_default_eq)
def input (n b q : Bool) := implicitMixedInput n b false (if q then "\"a\"" else "a")
def seed (n b q : Bool) := scanSeed (input n b q)
def stage (n b q : Bool) : Nat → ScannerState
  | 0 => seed n b q
  | k+1 => (scanNextToken (stage n b q k)).toOption.join.getD (seed n b q)
def pair (n b q : Bool) (k : Nat) := (scanNextToken_preprocess (stage n b q k)).toOption.join.getD (seed n b q,'?')
abbrev prep (n b q : Bool) (k : Nat) := (pair n b q k).1
def keyStepIndex (n : Bool) : Nat := if n then 3 else 2
abbrev before (n b q : Bool) := stage n b q (keyStepIndex n)
abbrev read (n b q : Bool) := stage n b q (keyStepIndex n+1)
abbrev afterColon (n b q : Bool) := stage n b q (keyStepIndex n+2)
def keyChar (q : Bool) : Char := if q then '"' else 'a'
lemma stepFound (n b q : Bool) : ∀ k : Fin 7, (scanNextToken (stage n b q k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma prepFound (n b q : Bool) : ∀ k : Fin 7, (scanNextToken_preprocess (stage n b q k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma step (n b q : Bool) (k : Nat) (bound : k < 7) : scanNextToken (stage n b q k) = .ok (some (stage n b q (k+1))) :=
  result_default_eq _ (stepFound n b q ⟨k,bound⟩) (seed n b q)
lemma walk (n b q : Bool) (k : Nat) (bound : k < 7) :
    scanNextToken_preprocess (stage n b q k) = .ok (some (prep n b q k,(pair n b q k).2)) :=
  result_default_eq _ (prepFound n b q ⟨k,bound⟩) (seed n b q,'?')
lemma corrAt (n b q : Bool) (k : Nat) (bound : k ≤ 7) : ∃ cursor, ScannerSurfCorr (stage n b q k) cursor := by
  induction k with
  | zero =>
    obtain ⟨_,_,cursor,_,_,_,_,_,corr,_⟩ := (scanSeed_depth0 (input n b q)).2.1
    exact ⟨cursor,corr⟩
  | succ k ih =>
    obtain ⟨cursor,corr⟩ := ih (by omega)
    exact scanNextToken_corr _ _ corr _ (step n b q k (by omega))
lemma flags (n b q : Bool) : let k := keyStepIndex n
    (pair n b q k).2 = keyChar q ∧ (prep n b q k).inFlow = false ∧ 0 < (prep n b q k).col ∧
    (prep n b q k).simpleKey.pos = (prep n b q k).currentPos ∧ (prep n b q k).simpleKey.possible = true ∧
    (scanNextToken_dispatchContent
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives := false,documentEverStarted := true} else prep n b q k)
      (keyChar q)).toOption = some (read n b q) ∧
    (pair n b q (k+1)).2 = ':' ∧ (prep n b q (k+1)).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b q (k+1)).allowDirectives then {prep n b q (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b q (k+1))
      ':').toOption = some (some (afterColon n b q)) ∧
    (scanValueClearKey (if (prep n b q (k+1)).allowDirectives then {prep n b q (k+1) with allowDirectives := false,documentEverStarted := true} else prep n b q (k+1))).simpleKey.possible = true ∧
    (prep n b q (k+1)).simpleKey.pos.offset < (prep n b q (k+1)).offset ∧
    (read n b q).peek? = some ':' := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma producedReading (n b q : Bool) : ∃ first, SavedScalarRead (read n b q) first := by
  obtain ⟨character,block,positive,fresh,possible,raw,_,_,_,_,_,_⟩ := flags n b q
  have readerWalk := walk n b q (keyStepIndex n) (by cases n <;> decide)
  rw [character] at readerWalk
  obtain ⟨slot,corr⟩ := corrAt n b q (keyStepIndex n) (by cases n <;> decide)
  obtain ⟨first,prepared⟩ := scanNextToken_preprocess_corr _ _ corr _ _ readerWalk
  let active := if (prep n b q (keyStepIndex n)).allowDirectives then
    {prep n b q (keyStepIndex n) with allowDirectives := false,documentEverStarted := true} else prep n b q (keyStepIndex n)
  have notDoc : active.col = 0 → atDocumentBoundary active = false := by
    have column : active.col = (prep n b q (keyStepIndex n)).col := by dsimp [active]; split <;> rfl
    intro zero
    omega
  refine ⟨first,actual_saved_scalar_read (corr_of_allowDirectives_update prepared) ?_ ?_ notDoc ?_ ?_ ?_ ?_ ?_
    (RebuiltNestedFixture.ok_of_toOption raw) ?_ ?_⟩
  · change active.peek?=some (keyChar q)
    have peek := preprocess_some_peek readerWalk
    dsimp [active]; split <;> exact peek
  · change active.inFlow=false
    dsimp [active]; split <;> exact block
  · cases q <;> decide
  · cases q <;> decide
  · cases q <;> decide
  · cases q <;> decide
  · cases q <;> decide
  · change active.simpleKey.possible=true
    dsimp [active]; split <;> exact possible
  · change active.simpleKey.pos=active.currentPos
    dsimp [active]; split <;> exact fresh
lemma actualKey (n b q : Bool) : ∃ first colon value,
    SavedScalarRead (read n b q) first ∧ ScannerSurfCorr (prep n b q (keyStepIndex n+1)) colon ∧
    GLit ':' colon value ∧ ScannerSurfCorr (afterColon n b q) value ∧
    TImplicitKey first colon [] ∧ SImplicitKey first colon := by
  obtain ⟨first,reading⟩ := producedReading n b q
  obtain ⟨_,_,_,_,_,_,character,block,raw,live,nonempty,peek⟩ := flags n b q
  have colonWalk := walk n b q (keyStepIndex n+1) (by cases n <;> decide)
  rw [character] at colonWalk
  obtain ⟨colon,value,prepared,token,corr,key⟩ := reading.actual_colon_key colonWalk block
    (RebuiltNestedFixture.ok_of_toOption raw) live nonempty
  exact ⟨first,colon,value,reading,prepared,token,corr,key,key.to_surface⟩
lemma rejected_guards (n b q : Bool) : (before n b q).simpleKey.possible=true ∧ ¬ NextIsSep (read n b q) := by
  constructor
  · cases n <;> cases b <;> cases q <;> native_decide
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,peek⟩ := flags n b q
    intro wrong
    unfold NextIsSep at wrong
    rw [peek] at wrong
    cases wrong
lemma accepted (n b q : Bool) : (scan (input n b q)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b q)).isOk = true := by
  cases n <;> cases b <;> cases q <;> native_decide
end ImplicitScalarKeyExecuted
