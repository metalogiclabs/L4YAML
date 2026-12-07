import OriginalImplicitValue
import OriginalSequenceMapReturn
import OriginalSequenceHistory
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Phase interface extending the existing finite sequence history with
its actual mapping-item phases. Original root/slot/prior never change. -/
inductive OriginalOwnedMode where
  | sequence (mode : SequenceMode)
  | mapPending | mapKey | mapCompleted | implicitRead | implicitValue

def OriginalOwnedAt (start rootSlot : SurfPos) (prior events : List Event)
    (rootIndex : Nat) (mode : OriginalOwnedMode) (sc : ScannerState) : Prop :=
  match mode with
  | .sequence mode => OriginalSequenceAt start rootSlot prior events rootIndex mode sc
  | .mapPending => ∃ root : Fin sc.indents.size, root.val=rootIndex ∧ OriginalSequenceMapPending start prior events sc root rootSlot
  | .mapKey => ∃ root : Fin sc.indents.size, root.val=rootIndex ∧ OriginalSequenceMapKeyCompleted start prior events sc root rootSlot
  | .mapCompleted => ∃ root : Fin sc.indents.size, root.val=rootIndex ∧ OriginalSequenceMapCompleted start prior events sc root rootSlot
  | .implicitRead => ∃ root : Fin sc.indents.size, root.val=rootIndex ∧ OriginalSequenceImplicitRead start prior events sc root rootSlot
  | .implicitValue => ∃ root : Fin sc.indents.size, root.val=rootIndex ∧ OriginalSequenceImplicitValue start prior events sc root rootSlot

/-- ACTUAL operational segments with physical before-state guards only.
The colon/value segment contains two actual scanner steps. No constructor
assumes an after owner,grammar,source,frame stack or preservation theorem.
This is a scoped execution language,not a claim of all-phase coverage. -/
inductive OriginalOwnedSegment (rootIndex : Nat) :
    OriginalOwnedMode → ScannerState → OriginalOwnedMode → ScannerState → Prop where
  | sequence {first last : SequenceMode} {before after : ScannerState}
      (history : SequencePhysicalHistory rootIndex first before last after) :
      OriginalOwnedSegment rootIndex (.sequence first) before (.sequence last) after
  | question {before prep after : ScannerState}
      (walk : scanNextToken_preprocess before = .ok (some (prep,'?'))) (block : prep.inFlow = false)
      (raw : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) '?' = .ok (some after))
      (proper : before.currentIndent < (prep.col:Int)) (actual : scanNextToken before = .ok (some after)) :
      OriginalOwnedSegment rootIndex (.sequence .pending) before .mapPending after
  | key {before prep after : ScannerState} {ch : Char}
      (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
      (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
      (raw : scanNextToken_dispatchContent
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
      (proper : before.currentIndent < (prep.col:Int)) (actual : scanNextToken before = .ok (some after)) :
      OriginalOwnedSegment rootIndex .mapPending before .mapKey after
  | colonValue {before prep middle leafPrep after : ScannerState} {ch : Char}
      (walk : scanNextToken_preprocess before = .ok (some (prep,':'))) (block : prep.inFlow = false)
      (raw : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ':' = .ok (some middle))
      (colonStep : scanNextToken before = .ok (some middle))
      (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
      (later : before.line < prep.line) (nonzero : before.col ≠ 0)
      (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep) (own : before.currentIndent = (prep.col:Int))
      (leafWalk : scanNextToken_preprocess middle = .ok (some (leafPrep,ch))) (leafBlock : leafPrep.inFlow = false)
      (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
      (content : scanNextToken_dispatchContent
        (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) ch = .ok after)
      (right : middle.col ≤ leafPrep.col) (leafStep : scanNextToken middle = .ok (some after)) :
      OriginalOwnedSegment rootIndex .mapKey before .mapCompleted after
  | mapDash {before prep after : ScannerState} (landing : Fin before.indents.size)
      (walk : scanNextToken_preprocess before = .ok (some (prep,'-'))) (block : prep.inFlow = false)
      (raw : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) '-' = .ok (some after))
      (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
      (later : before.line < prep.line) (nonzero : before.col ≠ 0)
      (above : rootIndex ≤ landing.val) (below : landing.val < before.indents.size-1)
      (column : before.indents[landing].column = (prep.col:Int)) (actual : scanNextToken before = .ok (some after)) :
      OriginalOwnedSegment rootIndex .mapCompleted before (.sequence .pending) after

  | implicitRead {before prep after : ScannerState} {ch : Char}
      (walk : scanNextToken_preprocess before=.ok (some (prep,ch))) (block : prep.inFlow=false)
      (amp : ch≠'&') (alias : ch≠'*') (tag : ch≠'!') (literal : ch≠'|') (folded : ch≠'>')
      (raw : scanNextToken_dispatchContent
        (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok after)
      (proper : before.currentIndent<(prep.col:Int)) (live : prep.simpleKey.possible=true)
      (fresh : prep.simpleKey.pos=prep.currentPos) (actual : scanNextToken before=.ok (some after)) :
      OriginalOwnedSegment rootIndex (.sequence .pending) before .implicitRead after
  | implicitColon {before prep after : ScannerState}
      (walk : scanNextToken_preprocess before=.ok (some (prep,':'))) (block : prep.inFlow=false)
      (raw : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ':'=.ok (some after))
      (actual : scanNextToken before=.ok (some after))
      (live : (scanValueClearKey (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep)).simpleKey.possible=true)
      (nonempty : prep.simpleKey.pos.offset<prep.offset) :
      OriginalOwnedSegment rootIndex .implicitRead before .implicitValue after
  | implicitValue {before prep after : ScannerState} {ch : Char}
      (walk : scanNextToken_preprocess before=.ok (some (prep,ch))) (block : prep.inFlow=false)
      (amp : ch≠'&') (alias : ch≠'*') (tag : ch≠'!') (literal : ch≠'|') (folded : ch≠'>')
      (raw : scanNextToken_dispatchContent
        (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok after)
      (proper : before.currentIndent<(prep.col:Int)) (actual : scanNextToken before=.ok (some after)) :
      OriginalOwnedSegment rootIndex .implicitValue before .mapCompleted after

lemma SequencePhysicalHistory.scan_bundle {rootIndex : Nat} {first last : SequenceMode} {before after : ScannerState}
    (history : SequencePhysicalHistory rootIndex first before last after) (bundle : ScanBundle before) : ScanBundle after := by
  induction history with
  | nil => exact bundle
  | cons step rest ih => exact ih (bundle.step step.actual)

lemma OriginalOwnedSegment.scan_bundle {rootIndex : Nat} {first last : OriginalOwnedMode} {before after : ScannerState}
    (segment : OriginalOwnedSegment rootIndex first before last after) (bundle : ScanBundle before) : ScanBundle after := by
  cases segment with
  | sequence history => exact history.scan_bundle bundle
  | question _ _ _ _ actual => exact bundle.step actual
  | key _ _ _ _ _ _ _ _ _ actual => exact bundle.step actual
  | colonValue _ _ _ colonStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leafStep => exact (bundle.step colonStep).step leafStep
  | mapDash _ _ _ _ _ _ _ _ _ _ _ _ actual => exact bundle.step actual
  | implicitRead _ _ _ _ _ _ _ _ _ _ _ actual => exact bundle.step actual
  | implicitColon _ _ _ actual _ _ => exact bundle.step actual
  | implicitValue _ _ _ _ _ _ _ _ _ actual => exact bundle.step actual

/-- ONE original certificate and both open routes are produced at every
phase of any segment. No after-certificate appears among the inputs. -/
lemma OriginalOwnedSegment.preserve {start rootSlot : SurfPos} {prior events : List Event}
    {rootIndex : Nat} {first last : OriginalOwnedMode} {before after : ScannerState}
    (segment : OriginalOwnedSegment rootIndex first before last after) (bundle : ScanBundle before)
    (current : OriginalOwnedAt start rootSlot prior events rootIndex first before) :
    OriginalOwnedAt start rootSlot prior events rootIndex last after := by
  cases segment with
  | sequence history => exact (history.preserve bundle current).2
  | question walk block raw proper actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_question_frames bundle walk block raw proper
    exact ⟨returned,same.trans index,produced⟩
  | key walk block amp alias tag literal folded raw proper actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_key bundle walk block amp alias tag literal folded raw proper
    exact ⟨returned,same.trans index,produced⟩
  | colonValue walk block raw colonStep next nic real later nonzero marked own leafWalk leafBlock amp alias tag literal folded content right leafStep =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_colon_value_frames bundle walk block raw colonStep next nic real later nonzero
      marked own leafWalk leafBlock amp alias tag literal folded content right
    exact ⟨returned,same.trans index,produced⟩
  | mapDash landing walk block raw next nic real later nonzero above below column actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_dash bundle walk block raw next nic real later nonzero (by omega) below column
    exact ⟨returned,same.trans index,produced⟩
  | implicitRead walk block amp alias tag literal folded raw proper live fresh actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_implicit_read bundle walk block amp alias tag literal folded raw proper live fresh
    exact ⟨returned,same.trans index,produced⟩
  | implicitColon walk block raw actual live nonempty =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_colon bundle walk block raw actual live nonempty
    exact ⟨returned,same.trans index,produced⟩
  | implicitValue walk block amp alias tag literal folded raw proper actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_leaf bundle walk block amp alias tag literal folded raw proper
    exact ⟨returned,same.trans index,produced⟩

inductive OriginalOwnedHistory (rootIndex : Nat) :
    OriginalOwnedMode → ScannerState → OriginalOwnedMode → ScannerState → Prop where
  | nil {mode : OriginalOwnedMode} {sc : ScannerState} : OriginalOwnedHistory rootIndex mode sc mode sc
  | cons {first next last : OriginalOwnedMode} {before middle after : ScannerState}
      (segment : OriginalOwnedSegment rootIndex first before next middle)
      (rest : OriginalOwnedHistory rootIndex next middle last after) :
      OriginalOwnedHistory rootIndex first before last after

lemma OriginalOwnedHistory.append {rootIndex : Nat} {first middle last : OriginalOwnedMode} {before next after : ScannerState}
    (leading : OriginalOwnedHistory rootIndex first before middle next)
    (trailing : OriginalOwnedHistory rootIndex middle next last after) : OriginalOwnedHistory rootIndex first before last after := by
  induction leading with
  | nil => exact trailing
  | cons segment rest ih => exact .cons segment (ih trailing)

/-- Arbitrary finite nesting/history in the declared operational domain:
old proper/empty sequence histories and repeated explicit/implicit mapping-item cycles share
ONE fixed original root,slot,prior prefix and open future-tail semantics. -/
lemma OriginalOwnedHistory.preserve {start rootSlot : SurfPos} {prior events : List Event}
    {rootIndex : Nat} {first last : OriginalOwnedMode} {before after : ScannerState}
    (history : OriginalOwnedHistory rootIndex first before last after) (bundle : ScanBundle before)
    (current : OriginalOwnedAt start rootSlot prior events rootIndex first before) :
    ScanBundle after ∧ OriginalOwnedAt start rootSlot prior events rootIndex last after := by
  induction history with
  | nil => exact ⟨bundle,current⟩
  | cons segment rest ih => exact ih (segment.scan_bundle bundle) (segment.preserve bundle current)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
