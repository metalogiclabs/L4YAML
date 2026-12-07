import OriginalSequenceEmpty
import OriginalSequencePush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

inductive SequenceMode where
  | pending | completed

/-- Operational segments for the proper-sequence subtree. Constructors
contain only ACTUAL scanner steps and physical dispatch/landing guards.
They do not assert coverage of all scanner phases or all accepted inputs. -/
inductive SequencePhysicalStep (rootIndex : Nat) :
    SequenceMode → ScannerState → SequenceMode → ScannerState → Prop where
  | push {before prep after : ScannerState}
      (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
      (block : prep.inFlow = false)
      (dispatch : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
        '-' = .ok (some after))
      (right : before.currentIndent < (prep.col:Int))
      (actual : scanNextToken before = .ok (some after)) :
      SequencePhysicalStep rootIndex .pending before .pending after
  | leaf {before prep after : ScannerState} {ch : Char}
      (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
      (block : prep.inFlow = false)
      (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
        atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
      (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
      (dispatch : scanNextToken_dispatchContent
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
      (right : before.currentIndent < (prep.col:Int))
      (actual : scanNextToken before = .ok (some after)) :
      SequencePhysicalStep rootIndex .pending before .completed after
  | dash {before prep after : ScannerState} (landing : Fin before.indents.size)
      (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
      (block : prep.inFlow = false)
      (dispatch : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
        '-' = .ok (some after))
      (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
      (later : before.line < prep.line) (nonzero : before.col ≠ 0)
      (aboveRoot : rootIndex ≤ landing.val) (column : before.indents[landing].column = (prep.col:Int))
      (actual : scanNextToken before = .ok (some after)) :
      SequencePhysicalStep rootIndex .completed before .pending after
  | emptyDash {before prep after : ScannerState} (landing : Fin before.indents.size)
      (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
      (block : prep.inFlow = false)
      (dispatch : scanNextToken_dispatchBlockIndicators
        (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
        '-' = .ok (some after))
      (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
      (later : before.line < prep.line) (nonzero : before.col ≠ 0)
      (aboveRoot : rootIndex ≤ landing.val) (column : before.indents[landing].column = (prep.col:Int))
      (actual : scanNextToken before = .ok (some after)) :
      SequencePhysicalStep rootIndex .pending before .pending after

lemma SequencePhysicalStep.actual {rootIndex : Nat} {first last : SequenceMode} {before after : ScannerState}
    (step : SequencePhysicalStep rootIndex first before last after) :
    scanNextToken before = .ok (some after) := by
  cases step <;> assumption

/-- The root index and original slot are fixed across the whole history.
Only the current physical row-bound proof changes. -/
def OriginalSequenceAt (start rootSlot : SurfPos) (prior events : List Event)
    (rootIndex : Nat) (mode : SequenceMode) (sc : ScannerState) : Prop :=
  ∃ root : Fin sc.indents.size, root.val = rootIndex ∧
    match mode with
    | .pending => OriginalSequencePending start prior events sc root rootSlot
    | .completed => OriginalSequenceCompleted start prior events sc root rootSlot

lemma SequencePhysicalStep.preserve {start rootSlot : SurfPos} {prior events : List Event}
    {rootIndex : Nat} {first last : SequenceMode} {before after : ScannerState}
    (step : SequencePhysicalStep rootIndex first before last after)
    (bundle : ScanBundle before)
    (current : OriginalSequenceAt start rootSlot prior events rootIndex first before) :
    OriginalSequenceAt start rootSlot prior events rootIndex last after := by
  cases step with
  | push walk block dispatch right actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_push bundle walk block dispatch right
    exact ⟨returned,same.trans index,produced⟩
  | leaf walk block notDoc amp alias tag literal folded dispatch right actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_leaf bundle walk block notDoc amp alias tag literal folded dispatch right
    exact ⟨returned,same.trans index,produced⟩
  | dash landing walk block dispatch next nic real later nonzero aboveRoot column actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_dash bundle walk block dispatch next nic real later nonzero (by omega) column
    exact ⟨returned,same.trans index,produced⟩
  | emptyDash landing walk block dispatch next nic real later nonzero aboveRoot column actual =>
    obtain ⟨root,index,current⟩ := current
    obtain ⟨returned,same,produced⟩ := current.actual_empty_dash bundle walk block dispatch next nic real later nonzero (by omega) column
    exact ⟨returned,same.trans index,produced⟩

inductive SequencePhysicalHistory (rootIndex : Nat) :
    SequenceMode → ScannerState → SequenceMode → ScannerState → Prop where
  | nil {mode : SequenceMode} {sc : ScannerState} : SequencePhysicalHistory rootIndex mode sc mode sc
  | cons {first next last : SequenceMode} {before middle after : ScannerState}
      (step : SequencePhysicalStep rootIndex first before next middle)
      (rest : SequencePhysicalHistory rootIndex next middle last after) :
      SequencePhysicalHistory rootIndex first before last after

lemma SequencePhysicalHistory.append {rootIndex : Nat} {first middle last : SequenceMode}
    {before next after : ScannerState}
    (leading : SequencePhysicalHistory rootIndex first before middle next)
    (trailing : SequencePhysicalHistory rootIndex middle next last after) :
    SequencePhysicalHistory rootIndex first before last after := by
  induction leading with
  | nil => exact trailing
  | cons step rest ih => exact .cons step (ih trailing)

/-- Arbitrary finite histories of actual proper sequence pushes,proper
silent readers and matching-row returns preserve ONE original root and
all future tails. No depth/step bound or caller after-semantic premise. -/
lemma SequencePhysicalHistory.preserve {start rootSlot : SurfPos} {prior events : List Event}
    {rootIndex : Nat} {first last : SequenceMode} {before after : ScannerState}
    (history : SequencePhysicalHistory rootIndex first before last after)
    (bundle : ScanBundle before)
    (current : OriginalSequenceAt start rootSlot prior events rootIndex first before) :
    ScanBundle after ∧ OriginalSequenceAt start rootSlot prior events rootIndex last after := by
  induction history with
  | nil => exact ⟨bundle,current⟩
  | cons step rest ih => exact ih (bundle.step step.actual) (step.preserve bundle current)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
