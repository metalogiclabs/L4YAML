import OriginalSequenceMapReturn
import SequenceMapKeyExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000
namespace SequenceMapCycleExecuted
open SequenceMapQuestionExecuted (input start seed dash)
open SequenceMapKeyExecuted (keyed)
open RebuiltNestedFixture (result_default_eq)
def stage (n b : Bool) : Nat → ScannerState
  | 0 => keyed n b
  | k+1 => (scanNextToken (stage n b k)).toOption.join.getD (seed n b)
def pair (n b : Bool) (k : Nat) := (scanNextToken_preprocess (stage n b k)).toOption.join.getD (seed n b,'?')
abbrev prepared (n b : Bool) (k : Nat) := (pair n b k).1
lemma found (n b : Bool) : ∀ k : Fin 9, (scanNextToken (stage n b k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma prepFound (n b : Bool) : ∀ k : Fin 9, (scanNextToken_preprocess (stage n b k.val)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
lemma step (n b : Bool) (k : Nat) (bound : k < 9) : scanNextToken (stage n b k) = .ok (some (stage n b (k+1))) :=
  result_default_eq _ (found n b ⟨k,bound⟩) (seed n b)
lemma bundleAt (n b : Bool) (k : Nat) (bound : k ≤ 9) : ScanBundle (stage n b k) := by
  induction k with
  | zero => exact SequenceMapKeyExecuted.afterBundle n b
  | succ k ih => exact (ih (by omega)).step (step n b k (by omega))
lemma walk (n b : Bool) (k : Nat) (bound : k < 9) :
    scanNextToken_preprocess (stage n b k) = .ok (some (prepared n b k,(pair n b k).2)) :=
  result_default_eq _ (prepFound n b ⟨k,bound⟩) (seed n b,'?')
def valueChar (j : Nat) : Char := if j=0 then 'b' else 'd'
lemma valueFlags (n b : Bool) : ∀ j : Fin 2, let k := 5*j.val
    (pair n b k).2 = ':' ∧ (prepared n b k).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b k).allowDirectives then {prepared n b k with allowDirectives := false,documentEverStarted := true} else prepared n b k)
      ':').toOption = some (some (stage n b (k+1))) ∧
    (stage n b k).peek? = some '\n' ∧ (stage n b k).needIndentCheck = false ∧ LastTokenReal (stage n b k).tokens ∧
    (stage n b k).line < (prepared n b k).line ∧ (stage n b k).col ≠ 0 ∧
    (prepared n b k).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (prepared n b k) ∧
    (stage n b k).currentIndent = ((prepared n b k).col:Int) ∧
    (pair n b (k+1)).2 = valueChar j.val ∧ (prepared n b (k+1)).inFlow = false ∧
    (scanNextToken_dispatchContent
      (if (prepared n b (k+1)).allowDirectives then {prepared n b (k+1) with allowDirectives := false,documentEverStarted := true} else prepared n b (k+1))
      (valueChar j.val)).toOption = some (stage n b (k+2)) ∧ (stage n b (k+1)).col ≤ (prepared n b (k+1)).col := by
  unfold LastTokenReal
  cases n <;> cases b <;> native_decide
lemma valueTurn (n b : Bool) (j : Fin 2) {root : Fin (stage n b (5*j.val)).indents.size} {slot : SurfPos}
    (current : OriginalSequenceMapKeyCompleted (start n b) [] [] (stage n b (5*j.val)) root slot) :
    ∃ returned : Fin (stage n b (5*j.val+2)).indents.size, returned.val=root.val ∧
      OriginalSequenceMapCompleted (start n b) [] [] (stage n b (5*j.val+2)) returned slot := by
  obtain ⟨colonChar,colonBlock,colonRaw,peek,nic,real,later,nonzero,marked,own,leafChar,leafBlock,leafRaw,right⟩ := valueFlags n b j
  have colonWalk := walk n b (5*j.val) (by have := j.isLt; omega)
  rw [colonChar] at colonWalk
  have leafWalk := walk n b (5*j.val+1) (by have := j.isLt; omega)
  rw [leafChar] at leafWalk
  have next : NextIsSep (stage n b (5*j.val)) := by unfold NextIsSep; rw [peek]; decide
  apply current.actual_colon_value_frames (bundleAt n b _ (by have := j.isLt; omega)) colonWalk colonBlock
    (RebuiltNestedFixture.ok_of_toOption colonRaw) (step n b _ (by have := j.isLt; omega))
    next nic real later nonzero marked own leafWalk leafBlock
  all_goals first | (unfold valueChar; split <;> decide) | exact RebuiltNestedFixture.ok_of_toOption leafRaw | exact right
lemma first (n b : Bool) : ∃ (root : Fin (stage n b 2).indents.size) (slot : SurfPos),
    root.val = (dash n b).indents.size-1 ∧ OriginalSequenceMapCompleted (start n b) [] [] (stage n b 2) root slot := by
  obtain ⟨root,slot,index,current⟩ := SequenceMapKeyExecuted.produced n b
  obtain ⟨returned,same,completed⟩ := valueTurn n b ⟨0,by decide⟩ current
  exact ⟨returned,slot,same.trans index,completed⟩
lemma returnFlags (n b : Bool) :
    (pair n b 2).2 = '-' ∧ (prepared n b 2).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b 2).allowDirectives then {prepared n b 2 with allowDirectives := false,documentEverStarted := true} else prepared n b 2)
      '-').toOption = some (some (stage n b 3)) ∧
    (stage n b 2).peek? = some '\n' ∧ (stage n b 2).needIndentCheck = false ∧ LastTokenReal (stage n b 2).tokens ∧
    (stage n b 2).line < (prepared n b 2).line ∧ (stage n b 2).col ≠ 0 ∧
    (dash n b).indents.size-1 < (stage n b 2).indents.size-1 ∧
    ((stage n b 2).indents[(dash n b).indents.size-1]?).map IndentEntry.column = some ((prepared n b 2).col:Int) := by
  unfold LastTokenReal
  cases n <;> cases b <;> native_decide
lemma returned (n b : Bool) : ∃ (root : Fin (stage n b 3).indents.size) (slot : SurfPos),
    root.val=(dash n b).indents.size-1 ∧ OriginalSequencePending (start n b) [] [] (stage n b 3) root slot := by
  obtain ⟨root,slot,index,current⟩ := first n b
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,below,row⟩ := returnFlags n b
  have colonWalk := walk n b 2 (by decide)
  rw [character] at colonWalk
  have next : NextIsSep (stage n b 2) := by unfold NextIsSep; rw [peek]; decide
  have physicalRow : (stage n b 2).indents[root].column = ((prepared n b 2).col:Int) := by
    rw [← index,Array.getElem?_eq_getElem root.isLt] at row
    simp only [Option.map_some] at row
    exact Option.some.inj row
  obtain ⟨after,same,pending⟩ := current.actual_dash (bundleAt n b 2 (by decide)) colonWalk block
    (RebuiltNestedFixture.ok_of_toOption raw) next nic real later nonzero (landing := root) (by omega) (by omega) physicalRow
  exact ⟨after,slot,same.trans index,pending⟩
lemma secondFlags (n b : Bool) :
    (pair n b 3).2 = '?' ∧ (prepared n b 3).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b 3).allowDirectives then {prepared n b 3 with allowDirectives := false,documentEverStarted := true} else prepared n b 3)
      '?').toOption = some (some (stage n b 4)) ∧
    (stage n b 3).currentIndent < ((prepared n b 3).col:Int) ∧
    (pair n b 4).2 = 'c' ∧ (prepared n b 4).inFlow = false ∧
    (scanNextToken_dispatchContent
      (if (prepared n b 4).allowDirectives then {prepared n b 4 with allowDirectives := false,documentEverStarted := true} else prepared n b 4)
      'c').toOption = some (stage n b 5) ∧ (stage n b 4).currentIndent < ((prepared n b 4).col:Int) := by
  cases n <;> cases b <;> native_decide
lemma secondKey (n b : Bool) : ∃ (root : Fin (stage n b 5).indents.size) (slot : SurfPos),
    root.val=(dash n b).indents.size-1 ∧ OriginalSequenceMapKeyCompleted (start n b) [] [] (stage n b 5) root slot := by
  obtain ⟨root,slot,index,current⟩ := returned n b
  obtain ⟨questionChar,questionBlock,questionRaw,proper,keyChar,keyBlock,keyRaw,keyProper⟩ := secondFlags n b
  have questionWalk := walk n b 3 (by decide)
  rw [questionChar] at questionWalk
  obtain ⟨middle,same,question⟩ := current.actual_question_frames (bundleAt n b 3 (by decide)) questionWalk questionBlock
    (RebuiltNestedFixture.ok_of_toOption questionRaw) proper
  have keyWalk := walk n b 4 (by decide)
  rw [keyChar] at keyWalk
  obtain ⟨after,sameKey,key⟩ := question.actual_key (bundleAt n b 4 (by decide)) keyWalk keyBlock
    (by decide) (by decide) (by decide) (by decide) (by decide) (RebuiltNestedFixture.ok_of_toOption keyRaw) keyProper
  exact ⟨after,slot,sameKey.trans (same.trans index),key⟩
lemma second (n b : Bool) : ∃ (root : Fin (stage n b 7).indents.size) (slot : SurfPos),
    root.val=(dash n b).indents.size-1 ∧ OriginalSequenceMapCompleted (start n b) [] [] (stage n b 7) root slot := by
  obtain ⟨root,slot,index,key⟩ := secondKey n b
  obtain ⟨after,same,completed⟩ := valueTurn n b ⟨1,by decide⟩ key
  exact ⟨after,slot,same.trans index,completed⟩
lemma family (n b : Bool) : CompletedOwnerFamily (start n b) [] (stage n b 7) := by
  obtain ⟨_,_,_,current⟩ := second n b
  simpa only [List.append_nil] using current.owner_family
lemma marks (n b : Bool) :
    L4YAML.Proofs.RegisterWitness.markedCols (stage n b 2) = (if n then [0,2] else [0]) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage n b 5) = (if n then if b then [0,2,4] else [0,2,6] else if b then [0,2] else [0,4]) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage n b 7) = (if n then [0,2] else [0]) := by
  cases n <;> cases b <;> native_decide
lemma connected (n b : Bool) :
    (∃ (root : Fin (stage n b 3).indents.size) (slot : SurfPos), root.val=(dash n b).indents.size-1 ∧
      OriginalSequencePending (start n b) [] [] (stage n b 3) root slot) ∧
    (∃ (root : Fin (stage n b 7).indents.size) (slot : SurfPos), root.val=(dash n b).indents.size-1 ∧
      OriginalSequenceMapCompleted (start n b) [] [] (stage n b 7) root slot) ∧
    CompletedOwnerFamily (start n b) [] (stage n b 7) ∧
    (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true :=
  ⟨returned n b,second n b,family n b,SequenceMapQuestionExecuted.accepted n b⟩
end SequenceMapCycleExecuted
