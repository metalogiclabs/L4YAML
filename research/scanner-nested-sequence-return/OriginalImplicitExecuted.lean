import OriginalImplicitValue
import ImplicitScalarKeyExecuted
import OriginalSequencePush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace OriginalImplicitExecuted
open ImplicitScalarKeyExecuted (input seed stage pair prep keyChar keyStepIndex)
open RebuiltNestedFixture (result_default_eq ok_of_toOption)
def start (n b q : Bool) : SurfPos := ⟨(input n b q).toList,0⟩
def activeIndex (n : Bool) : Nat := if n then 2 else 1
lemma stepsFound (n b q : Bool) : ∀ k : Fin 11,(scanNextToken (stage n b q k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma prepsFound (n b q : Bool) : ∀ k : Fin 11,(scanNextToken_preprocess (stage n b q k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma step (n b q : Bool) (k : Nat) (bound : k<11) : scanNextToken (stage n b q k)=.ok (some (stage n b q (k+1))) :=
  result_default_eq _ (stepsFound n b q ⟨k,bound⟩) (seed n b q)
lemma walk (n b q : Bool) (k : Nat) (bound : k<11) :
    scanNextToken_preprocess (stage n b q k)=.ok (some (prep n b q k,(pair n b q k).2)) :=
  result_default_eq _ (prepsFound n b q ⟨k,bound⟩) (seed n b q,'?')
lemma bundleAt (n b q : Bool) (k : Nat) (bound : k≤11) : ScanBundle (stage n b q k) := by
  induction k with
  | zero => exact (scanSeed_depth0 (input n b q)).2.2.2
  | succ k ih => exact (ih (by omega)).step (step n b q k (by omega))
lemma seedFlags (n b q : Bool) : (pair n b q 0).2='?' ∧ (prep n b q 0).inFlow=false ∧
    isKeyCandidate (if (prep n b q 0).allowDirectives then {prep n b q 0 with allowDirectives:=false,documentEverStarted:=true} else prep n b q 0)=true := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma rootOrigins (n b q : Bool) : QuestionTraceOrigins (start n b q) [] (stage n b q 1) := by
  obtain ⟨character,block,key⟩ := seedFlags n b q
  have walking := walk n b q 0 (by decide)
  rw [character] at walking
  exact seed_question_trace_origins (input n b q) walking
    (question_dispatch_of_next walking block key (step n b q 0 (by decide))) (step n b q 0 (by decide))
lemma nestedFlags (b q : Bool) : (pair true b q 1).2='?' ∧ (prep true b q 1).inFlow=false ∧
    (stage true b q 1).currentIndent<((prep true b q 1).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep true b q 1).allowDirectives then {prep true b q 1 with allowDirectives:=false,documentEverStarted:=true} else prep true b q 1) '?').toOption=some (some (stage true b q 2)) := by
  cases b <;> cases q <;> native_decide
lemma activeOrigins (n b q : Bool) : QuestionTraceOrigins (start n b q) [] (stage n b q (activeIndex n)) := by
  cases n with
  | false => exact rootOrigins false b q
  | true =>
    obtain ⟨character,block,proper,raw⟩ := nestedFlags b q
    have walking := walk true b q 1 (by decide)
    rw [character] at walking
    exact (rootOrigins true b q).actual_question_push (bundleAt true b q 1 (by decide)) walking block (ok_of_toOption raw) proper
lemma dashFlags (n b q : Bool) : let k:=activeIndex n
    (pair n b q k).2='-' ∧ (prep n b q k).inFlow=false ∧ (stage n b q k).currentIndent≤((prep n b q k).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k) '-').toOption=some (some (stage n b q (keyStepIndex n))) := by
  cases n <;> cases b <;> cases q <;> native_decide
lemma initial (n b q : Bool) : ∃ (root : Fin (stage n b q (keyStepIndex n)).indents.size) (slot : SurfPos),
    root.val=(stage n b q (keyStepIndex n)).indents.size-1 ∧
    OriginalSequencePending (start n b q) [] [] (stage n b q (keyStepIndex n)) root slot := by
  obtain ⟨character,block,proper,raw⟩ := dashFlags n b q
  have walking := walk n b q (activeIndex n) (by cases n <;> decide)
  rw [character] at walking
  exact ((activeOrigins n b q).actual_dash (bundleAt n b q (activeIndex n) (by cases n <;> decide))
    walking block (ok_of_toOption raw) proper).original_frames_at (bundleAt n b q (keyStepIndex n) (by cases n <;> decide))

lemma indexBound (n : Bool) : keyStepIndex n≤3 := by cases n <;> decide
def rootIndex (n b q : Bool) := (stage n b q (keyStepIndex n)).indents.size-1
lemma keyFlags (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val
    (pair n b q k).2=keyChar q ∧ (prep n b q k).inFlow=false ∧
    (stage n b q k).currentIndent<((prep n b q k).col:Int) ∧
    (prep n b q k).simpleKey.possible=true ∧ (prep n b q k).simpleKey.pos=(prep n b q k).currentPos ∧
    (scanNextToken_dispatchContent
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k) (keyChar q)).toOption=some (stage n b q (k+1)) := by
  revert j
  cases n <;> cases b <;> cases q <;> native_decide
lemma colonFlags (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val+1
    (pair n b q k).2=':' ∧ (prep n b q k).inFlow=false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k) ':').toOption=some (some (stage n b q (k+1))) ∧
    (scanValueClearKey (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k)).simpleKey.possible=true ∧
    (prep n b q k).simpleKey.pos.offset<(prep n b q k).offset := by
  revert j
  cases n <;> cases b <;> cases q <;> native_decide
def valueChar (j : Fin 2) : Char := if j.val=0 then 'b' else 'd'
lemma valueFlags (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val+2
    (pair n b q k).2=valueChar j ∧ (prep n b q k).inFlow=false ∧
    (stage n b q k).currentIndent<((prep n b q k).col:Int) ∧
    (scanNextToken_dispatchContent
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k) (valueChar j)).toOption=some (stage n b q (k+1)) := by
  revert j
  cases n <;> cases b <;> cases q <;> native_decide
lemma keyRoot (n b q : Bool) (j : Fin 2) {root : Fin (stage n b q (keyStepIndex n+4*j.val)).indents.size} {slot : SurfPos}
    (current : OriginalSequencePending (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val)) root slot) :
    ∃ returned : Fin (stage n b q (keyStepIndex n+4*j.val+1)).indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitRead (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val+1)) returned slot := by
  obtain ⟨character,block,proper,live,fresh,raw⟩ := keyFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  apply current.actual_implicit_read (bundleAt n b q _ (by have := j.isLt; have := indexBound n; omega)) walking block
  all_goals first | (cases q <;> decide) | exact ok_of_toOption raw | exact proper | exact live | exact fresh
lemma valueRoot (n b q : Bool) (j : Fin 2) {root : Fin (stage n b q (keyStepIndex n+4*j.val+1)).indents.size} {slot : SurfPos}
    (current : OriginalSequenceImplicitRead (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val+1)) root slot) :
    ∃ returned : Fin (stage n b q (keyStepIndex n+4*j.val+2)).indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitValue (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val+2)) returned slot := by
  obtain ⟨character,block,raw,live,nonempty⟩ := colonFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val+1) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  exact current.actual_colon (bundleAt n b q _ (by have := j.isLt; have := indexBound n; omega)) walking block
    (ok_of_toOption raw) (step n b q _ (by have := j.isLt; have := indexBound n; omega)) live nonempty
lemma completedRoot (n b q : Bool) (j : Fin 2) {root : Fin (stage n b q (keyStepIndex n+4*j.val+2)).indents.size} {slot : SurfPos}
    (current : OriginalSequenceImplicitValue (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val+2)) root slot) :
    ∃ returned : Fin (stage n b q (keyStepIndex n+4*j.val+3)).indents.size,returned.val=root.val ∧
      OriginalSequenceMapCompleted (start n b q) [] [] (stage n b q (keyStepIndex n+4*j.val+3)) returned slot := by
  obtain ⟨character,block,proper,raw⟩ := valueFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val+2) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  apply current.actual_leaf (bundleAt n b q _ (by have := j.isLt; have := indexBound n; omega)) walking block
  all_goals first | (unfold valueChar; split <;> decide) | exact ok_of_toOption raw | exact proper
lemma returnFlags (n b q : Bool) : let k:=keyStepIndex n+3
    (pair n b q k).2='-' ∧ (prep n b q k).inFlow=false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep n b q k).allowDirectives then {prep n b q k with allowDirectives:=false,documentEverStarted:=true} else prep n b q k) '-').toOption=some (some (stage n b q (k+1))) ∧
    (stage n b q k).peek?=some '\n' ∧ (stage n b q k).needIndentCheck=false ∧ LastTokenReal (stage n b q k).tokens ∧
    (stage n b q k).line<(prep n b q k).line ∧ (stage n b q k).col≠0 ∧
    rootIndex n b q<(stage n b q k).indents.size-1 ∧
    ((stage n b q k).indents[rootIndex n b q]?).map IndentEntry.column=some ((prep n b q k).col:Int) := by
  unfold LastTokenReal
  cases n <;> cases b <;> cases q <;> native_decide
lemma returnedRoot (n b q : Bool) {root : Fin (stage n b q (keyStepIndex n+3)).indents.size} {slot : SurfPos}
    (index : root.val=rootIndex n b q)
    (current : OriginalSequenceMapCompleted (start n b q) [] [] (stage n b q (keyStepIndex n+3)) root slot) :
    ∃ returned : Fin (stage n b q (keyStepIndex n+4)).indents.size,returned.val=root.val ∧
      OriginalSequencePending (start n b q) [] [] (stage n b q (keyStepIndex n+4)) returned slot := by
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,below,row⟩ := returnFlags n b q
  have walking := walk n b q (keyStepIndex n+3) (by have := indexBound n; omega)
  rw [character] at walking
  have next : NextIsSep (stage n b q (keyStepIndex n+3)) := by unfold NextIsSep; rw [peek]; decide
  have actualRow : (stage n b q (keyStepIndex n+3)).indents[root].column=((prep n b q (keyStepIndex n+3)).col:Int) := by
    rw [← index,Array.getElem?_eq_getElem root.isLt] at row
    exact Option.some.inj row
  exact current.actual_dash (bundleAt n b q _ (by have := indexBound n; omega)) walking block (ok_of_toOption raw)
    next nic real later nonzero (Nat.le_refl _) (by omega) actualRow
lemma firstCompleted (n b q : Bool) : ∃ (root : Fin (stage n b q (keyStepIndex n+3)).indents.size) (slot : SurfPos),
    root.val=rootIndex n b q ∧ OriginalSequenceMapCompleted (start n b q) [] [] (stage n b q (keyStepIndex n+3)) root slot := by
  obtain ⟨root,slot,index,current⟩ := initial n b q
  obtain ⟨readIndex,readSame,readState⟩ := keyRoot n b q ⟨0,by decide⟩ current
  obtain ⟨valueIndex,valueSame,valueState⟩ := valueRoot n b q ⟨0,by decide⟩ readState
  obtain ⟨doneIndex,doneSame,doneState⟩ := completedRoot n b q ⟨0,by decide⟩ valueState
  exact ⟨doneIndex,slot,doneSame.trans (valueSame.trans (readSame.trans index)),doneState⟩
lemma pendingRoot (n b q : Bool) : ∃ (root : Fin (stage n b q (keyStepIndex n+4)).indents.size) (slot : SurfPos),
    root.val=rootIndex n b q ∧ OriginalSequencePending (start n b q) [] [] (stage n b q (keyStepIndex n+4)) root slot := by
  obtain ⟨root,slot,index,current⟩ := firstCompleted n b q
  obtain ⟨returned,same,linked⟩ := returnedRoot n b q index current
  exact ⟨returned,slot,same.trans index,linked⟩
lemma finalRoot (n b q : Bool) : ∃ (root : Fin (stage n b q (keyStepIndex n+7)).indents.size) (slot : SurfPos),
    root.val=rootIndex n b q ∧ OriginalSequenceMapCompleted (start n b q) [] [] (stage n b q (keyStepIndex n+7)) root slot := by
  obtain ⟨root,slot,index,current⟩ := pendingRoot n b q
  obtain ⟨readIndex,readSame,readState⟩ := keyRoot n b q ⟨1,by decide⟩ current
  obtain ⟨valueIndex,valueSame,valueState⟩ := valueRoot n b q ⟨1,by decide⟩ readState
  obtain ⟨doneIndex,doneSame,doneState⟩ := completedRoot n b q ⟨1,by decide⟩ valueState
  exact ⟨doneIndex,slot,doneSame.trans (valueSame.trans (readSame.trans index)),doneState⟩
lemma family (n b q : Bool) : CompletedOwnerFamily (start n b q) [] (stage n b q (keyStepIndex n+7)) := by
  obtain ⟨_,_,_,current⟩ := finalRoot n b q
  simpa only [List.append_nil] using current.owner_family
end OriginalImplicitExecuted
