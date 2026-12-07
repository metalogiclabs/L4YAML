import OriginalSequenceMapKey
import SequenceMapQuestionExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace SequenceMapKeyExecuted
open SequenceMapQuestionExecuted (input start seed dash mapped questionPrep)
open RebuiltNestedFixture (result_default_eq)
lemma prepFound (n b : Bool) : (scanNextToken_preprocess (mapped n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def pair (n b : Bool) := (scanNextToken_preprocess (mapped n b)).toOption.join.getD (seed n b,'a')
abbrev prep (n b : Bool) := (pair n b).1
lemma character (n b : Bool) : (pair n b).2 = 'a' := by cases n <;> cases b <;> native_decide
lemma walk (n b : Bool) : scanNextToken_preprocess (mapped n b) = .ok (some (prep n b,'a')) := by
  have actual := result_default_eq (scanNextToken_preprocess (mapped n b)) (prepFound n b) (seed n b,'a')
  change scanNextToken_preprocess (mapped n b) = .ok (some (prep n b,(pair n b).2)) at actual
  rwa [character] at actual
lemma found (n b : Bool) : (scanNextToken (mapped n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def keyed (n b : Bool) := (scanNextToken (mapped n b)).toOption.join.getD (seed n b)
lemma step (n b : Bool) : scanNextToken (mapped n b) = .ok (some (keyed n b)) := result_default_eq _ (found n b) (seed n b)
lemma raw (n b : Bool) : scanNextToken_dispatchContent
    (if (prep n b).allowDirectives then {prep n b with allowDirectives := false,documentEverStarted := true} else prep n b)
    'a' = .ok (keyed n b) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma flags (n b : Bool) : (prep n b).inFlow = false ∧ (mapped n b).currentIndent < ((prep n b).col:Int) := by
  cases n <;> cases b <;> native_decide
lemma beforeBundle (n b : Bool) : ScanBundle (mapped n b) :=
  (SequenceMapQuestionExecuted.dashBundle n b).step (SequenceMapQuestionExecuted.questionStep n b)
lemma afterBundle (n b : Bool) : ScanBundle (keyed n b) := (beforeBundle n b).step (step n b)
lemma produced (n b : Bool) : ∃ (root : Fin (keyed n b).indents.size) (slot : SurfPos),
    root.val = (dash n b).indents.size-1 ∧ OriginalSequenceMapKeyCompleted (start n b) [] [] (keyed n b) root slot := by
  obtain ⟨root,slot,index,current⟩ := SequenceMapQuestionExecuted.produced n b
  obtain ⟨returned,same,finished⟩ := current.actual_key (beforeBundle n b) (walk n b) (flags n b).1
    (by decide) (by decide) (by decide) (by decide) (by decide) (raw n b) (flags n b).2
  exact ⟨returned,slot,same.trans index,finished⟩
lemma family (n b : Bool) : CompletedOwnerFamily (start n b) [] (keyed n b) := by
  obtain ⟨root,slot,_,current⟩ := produced n b
  simpa only [List.append_nil] using current.owner_family (afterBundle n b)
lemma newMark (n b : Bool) : (questionPrep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (keyed n b) := by
  cases n <;> cases b <;> native_decide
lemma strictValue (n b : Bool) : ∃ gram scan, ScannerSurfCorr (keyed n b) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (keyed n b),
      ∀ line, SSLComments gram line → ExplValueLine (start n b) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (family n b).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
lemma connected (n b : Bool) :
    (∃ (root : Fin (keyed n b).indents.size) (slot : SurfPos), root.val = (dash n b).indents.size-1 ∧
      OriginalSequenceMapKeyCompleted (start n b) [] [] (keyed n b) root slot) ∧
    CompletedOwnerFamily (start n b) [] (keyed n b) ∧
    (questionPrep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (keyed n b) ∧
    (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true :=
  ⟨produced n b,family n b,newMark n b,SequenceMapQuestionExecuted.accepted n b⟩
end SequenceMapKeyExecuted
