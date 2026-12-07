import OriginalImplicitExecuted
import OriginalMixedHistory
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace OriginalImplicitHistoryExecuted
open ImplicitScalarKeyExecuted (input seed stage pair prep keyChar keyStepIndex)
open OriginalImplicitExecuted (start rootIndex step walk bundleAt indexBound keyFlags colonFlags valueFlags valueChar returnFlags)
open RebuiltNestedFixture (ok_of_toOption)
lemma readSegment (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val
    OriginalOwnedSegment (rootIndex n b q) (.sequence .pending) (stage n b q k) .implicitRead (stage n b q (k+1)) := by
  obtain ⟨character,block,proper,live,fresh,raw⟩ := keyFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  apply OriginalOwnedSegment.implicitRead walking block
  all_goals first | (cases q <;> decide) | exact ok_of_toOption raw | exact proper | exact live | exact fresh | exact step n b q _ (by have := j.isLt; have := indexBound n; omega)
lemma colonSegment (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val+1
    OriginalOwnedSegment (rootIndex n b q) .implicitRead (stage n b q k) .implicitValue (stage n b q (k+1)) := by
  obtain ⟨character,block,raw,live,nonempty⟩ := colonFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val+1) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  exact .implicitColon walking block (ok_of_toOption raw) (step n b q _ (by have := j.isLt; have := indexBound n; omega)) live nonempty
lemma valueSegment (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val+2
    OriginalOwnedSegment (rootIndex n b q) .implicitValue (stage n b q k) .mapCompleted (stage n b q (k+1)) := by
  obtain ⟨character,block,proper,raw⟩ := valueFlags n b q j
  have walking := walk n b q (keyStepIndex n+4*j.val+2) (by have := j.isLt; have := indexBound n; omega)
  rw [character] at walking
  apply OriginalOwnedSegment.implicitValue walking block
  all_goals first | (unfold valueChar; split <;> decide) | exact ok_of_toOption raw | exact proper | exact step n b q _ (by have := j.isLt; have := indexBound n; omega)
lemma returnSegment (n b q : Bool) : let k:=keyStepIndex n+3
    OriginalOwnedSegment (rootIndex n b q) .mapCompleted (stage n b q k) (.sequence .pending) (stage n b q (k+1)) := by
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,below,row⟩ := returnFlags n b q
  have walking := walk n b q (keyStepIndex n+3) (by have := indexBound n; omega)
  rw [character] at walking
  have next : NextIsSep (stage n b q (keyStepIndex n+3)) := by unfold NextIsSep; rw [peek]; decide
  let landing : Fin (stage n b q (keyStepIndex n+3)).indents.size := ⟨rootIndex n b q,by omega⟩
  have actualRow : (stage n b q (keyStepIndex n+3)).indents[landing].column=((prep n b q (keyStepIndex n+3)).col:Int) := by
    rw [Array.getElem?_eq_getElem landing.isLt] at row
    exact Option.some.inj row
  exact .mapDash landing walking block (ok_of_toOption raw) next nic real later nonzero (Nat.le_refl _) below actualRow
    (step n b q _ (by have := indexBound n; omega))
lemma cycle (n b q : Bool) (j : Fin 2) : let k:=keyStepIndex n+4*j.val
    OriginalOwnedHistory (rootIndex n b q) (.sequence .pending) (stage n b q k) .mapCompleted (stage n b q (k+3)) :=
  .cons (readSegment n b q j) (.cons (colonSegment n b q j) (.cons (valueSegment n b q j) .nil))
lemma pendingHistory (n b q : Bool) :
    OriginalOwnedHistory (rootIndex n b q) (.sequence .pending) (stage n b q (keyStepIndex n)) (.sequence .pending) (stage n b q (keyStepIndex n+4)) :=
  (cycle n b q ⟨0,by decide⟩).append (.cons (returnSegment n b q) .nil)
lemma history (n b q : Bool) :
    OriginalOwnedHistory (rootIndex n b q) (.sequence .pending) (stage n b q (keyStepIndex n)) .mapCompleted (stage n b q (keyStepIndex n+7)) :=
  (pendingHistory n b q).append (cycle n b q ⟨1,by decide⟩)
lemma initial (n b q : Bool) : ∃ slot,
    OriginalOwnedAt (start n b q) slot [] [] (rootIndex n b q) (.sequence .pending) (stage n b q (keyStepIndex n)) := by
  obtain ⟨root,slot,index,current⟩ := OriginalImplicitExecuted.initial n b q
  exact ⟨slot,root,index,current⟩
lemma pendingRoot (n b q : Bool) : ∃ slot,
    OriginalOwnedAt (start n b q) slot [] [] (rootIndex n b q) (.sequence .pending) (stage n b q (keyStepIndex n+4)) := by
  obtain ⟨slot,current⟩ := initial n b q
  exact ⟨slot,((pendingHistory n b q).preserve (bundleAt n b q _ (by have := indexBound n; omega)) current).2⟩
lemma finalRoot (n b q : Bool) : ∃ slot,
    OriginalOwnedAt (start n b q) slot [] [] (rootIndex n b q) .mapCompleted (stage n b q (keyStepIndex n+7)) := by
  obtain ⟨slot,current⟩ := initial n b q
  exact ⟨slot,((history n b q).preserve (bundleAt n b q _ (by have := indexBound n; omega)) current).2⟩
lemma family (n b q : Bool) : CompletedOwnerFamily (start n b q) [] (stage n b q (keyStepIndex n+7)) := by
  obtain ⟨_,_,_,current⟩ := finalRoot n b q
  simpa only [List.append_nil] using current.owner_family
lemma strictPending (n b q : Bool) : ∃ (slot : SurfPos) (level : Fin (stage n b q (keyStepIndex n+4)).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b q (keyStepIndex n+4)),
      ∀ mid,SBlockIndented (width (stage n b q (keyStepIndex n+4)) level) .blockIn slot mid →
        ∀ ending,SCompactSeqTail (width (stage n b q (keyStepIndex n+4)) level) mid ending → ExplValueLine (start n b q) column ending := by
  obtain ⟨_,_,_,current⟩ := pendingRoot n b q
  exact current.pending_block_pack (bundleAt n b q _ (by have := indexBound n; omega))
lemma strictCompleted (n b q : Bool) : ∃ (gram scan : SurfPos) (level : Fin (stage n b q (keyStepIndex n+7)).indents.size),
    ScannerSurfCorr (stage n b q (keyStepIndex n+7)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b q (keyStepIndex n+7)),
      ∀ mid,SSLComments gram mid → ∀ ending,SCompactSeqTail (width (stage n b q (keyStepIndex n+7)) level) mid ending → ExplValueLine (start n b q) column ending := by
  obtain ⟨_,_,_,current⟩ := finalRoot n b q
  exact current.pending_content_pack_root
lemma strictValue (n b q : Bool) : ∃ gram scan,ScannerSurfCorr (stage n b q (keyStepIndex n+7)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b q (keyStepIndex n+7)),∀ line,SSLComments gram line → ExplValueLine (start n b q) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (family n b q).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
end OriginalImplicitHistoryExecuted
