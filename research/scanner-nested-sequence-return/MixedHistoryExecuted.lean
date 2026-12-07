import OriginalMixedHistory
import SequenceMapCycleExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000
namespace MixedHistoryExecuted
open SequenceMapQuestionExecuted (input start seed dash)
open SequenceMapCycleExecuted (stage prepared pair walk step bundleAt valueChar valueFlags returnFlags secondFlags)
def rootIndex (n b : Bool) := (dash n b).indents.size-1
lemma valueSegment (n b : Bool) (j : Fin 2) :
    OriginalOwnedSegment (rootIndex n b) .mapKey (stage n b (5*j.val)) .mapCompleted (stage n b (5*j.val+2)) := by
  obtain ⟨colonChar,colonBlock,colonRaw,peek,nic,real,later,nonzero,marked,own,leafChar,leafBlock,leafRaw,right⟩ := valueFlags n b j
  have colonWalk := walk n b (5*j.val) (by have := j.isLt; omega)
  rw [colonChar] at colonWalk
  have leafWalk := walk n b (5*j.val+1) (by have := j.isLt; omega)
  rw [leafChar] at leafWalk
  have next : NextIsSep (stage n b (5*j.val)) := by unfold NextIsSep; rw [peek]; decide
  apply OriginalOwnedSegment.colonValue colonWalk colonBlock
    (RebuiltNestedFixture.ok_of_toOption colonRaw) (step n b _ (by have := j.isLt; omega))
    next nic real later nonzero marked own leafWalk leafBlock
  all_goals first | (unfold valueChar; split <;> decide) | exact RebuiltNestedFixture.ok_of_toOption leafRaw | exact right | exact step n b _ (by have := j.isLt; omega)
lemma returnSegment (n b : Bool) :
    OriginalOwnedSegment (rootIndex n b) .mapCompleted (stage n b 2) (.sequence .pending) (stage n b 3) := by
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,below,row⟩ := returnFlags n b
  have dashWalk := walk n b 2 (by decide)
  rw [character] at dashWalk
  have next : NextIsSep (stage n b 2) := by unfold NextIsSep; rw [peek]; decide
  let landing : Fin (stage n b 2).indents.size := ⟨rootIndex n b,by dsimp [rootIndex]; omega⟩
  have physicalRow : (stage n b 2).indents[landing].column = ((prepared n b 2).col:Int) := by
    change ((stage n b 2).indents[landing.val]?).map IndentEntry.column = _ at row
    rw [Array.getElem?_eq_getElem landing.isLt] at row
    exact Option.some.inj row
  exact .mapDash landing dashWalk block (RebuiltNestedFixture.ok_of_toOption raw) next nic real later nonzero
    (Nat.le_refl _) below physicalRow (step n b 2 (by decide))
lemma questionSegment (n b : Bool) :
    OriginalOwnedSegment (rootIndex n b) (.sequence .pending) (stage n b 3) .mapPending (stage n b 4) := by
  obtain ⟨questionChar,questionBlock,questionRaw,proper,_,_,_,_⟩ := secondFlags n b
  have questionWalk := walk n b 3 (by decide)
  rw [questionChar] at questionWalk
  exact .question questionWalk questionBlock (RebuiltNestedFixture.ok_of_toOption questionRaw) proper (step n b 3 (by decide))
lemma keySegment (n b : Bool) :
    OriginalOwnedSegment (rootIndex n b) .mapPending (stage n b 4) .mapKey (stage n b 5) := by
  obtain ⟨_,_,_,_,keyChar,keyBlock,keyRaw,keyProper⟩ := secondFlags n b
  have keyWalk := walk n b 4 (by decide)
  rw [keyChar] at keyWalk
  exact .key keyWalk keyBlock (by decide) (by decide) (by decide) (by decide) (by decide)
    (RebuiltNestedFixture.ok_of_toOption keyRaw) keyProper (step n b 4 (by decide))
lemma pendingHistory (n b : Bool) : OriginalOwnedHistory (rootIndex n b) .mapKey (stage n b 0) (.sequence .pending) (stage n b 3) :=
  .cons (valueSegment n b ⟨0,by decide⟩) (.cons (returnSegment n b) .nil)
lemma history (n b : Bool) : OriginalOwnedHistory (rootIndex n b) .mapKey (stage n b 0) .mapCompleted (stage n b 7) :=
  (pendingHistory n b).append (.cons (questionSegment n b) (.cons (keySegment n b) (.cons (valueSegment n b ⟨1,by decide⟩) .nil)))
lemma initial (n b : Bool) : ∃ slot, OriginalOwnedAt (start n b) slot [] [] (rootIndex n b) .mapKey (stage n b 0) := by
  obtain ⟨root,slot,index,current⟩ := SequenceMapKeyExecuted.produced n b
  exact ⟨slot,root,index,current⟩
lemma pendingRoot (n b : Bool) : ∃ slot, OriginalOwnedAt (start n b) slot [] [] (rootIndex n b) (.sequence .pending) (stage n b 3) := by
  obtain ⟨slot,current⟩ := initial n b
  exact ⟨slot,((pendingHistory n b).preserve (bundleAt n b 0 (by decide)) current).2⟩
lemma finalRoot (n b : Bool) : ∃ slot, OriginalOwnedAt (start n b) slot [] [] (rootIndex n b) .mapCompleted (stage n b 7) := by
  obtain ⟨slot,current⟩ := initial n b
  exact ⟨slot,((history n b).preserve (bundleAt n b 0 (by decide)) current).2⟩
lemma family (n b : Bool) : CompletedOwnerFamily (start n b) [] (stage n b 7) := by
  obtain ⟨_,_,_,current⟩ := finalRoot n b
  simpa only [List.append_nil] using current.owner_family
lemma strictPending (n b : Bool) : ∃ (slot : SurfPos) (level : Fin (stage n b 3).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 3),
      ∀ mid, SBlockIndented (width (stage n b 3) level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width (stage n b 3) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨_,_,_,current⟩ := pendingRoot n b
  exact current.pending_block_pack (bundleAt n b 3 (by decide))
lemma strictCompleted (n b : Bool) : ∃ (gram scan : SurfPos) (level : Fin (stage n b 7).indents.size),
    ScannerSurfCorr (stage n b 7) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 7),
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width (stage n b 7) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨_,_,_,current⟩ := finalRoot n b
  exact current.pending_content_pack_root
lemma strictValue (n b : Bool) : ∃ gram scan, ScannerSurfCorr (stage n b 7) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 7),
      ∀ line, SSLComments gram line → ExplValueLine (start n b) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (family n b).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
lemma connected (n b : Bool) :
    (∃ slot, OriginalOwnedAt (start n b) slot [] [] (rootIndex n b) (.sequence .pending) (stage n b 3)) ∧
    (∃ slot, OriginalOwnedAt (start n b) slot [] [] (rootIndex n b) .mapCompleted (stage n b 7)) ∧
    CompletedOwnerFamily (start n b) [] (stage n b 7) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage n b 7) = (if n then [0,2] else [0]) ∧
    (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true :=
  ⟨pendingRoot n b,finalRoot n b,family n b,(SequenceMapCycleExecuted.marks n b).2.2,SequenceMapQuestionExecuted.accepted n b⟩
end MixedHistoryExecuted
