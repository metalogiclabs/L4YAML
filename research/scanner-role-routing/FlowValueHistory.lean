import SurvivingMapRows
import FreshLanding
import FlowReturnMetadata
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The entry's ACTUAL grammar prefix, retaining its value constructor.
    Explicit and implicit values keep their distinct grammar domains. -/
inductive MapValueHead (n : Nat) : SurfPos → SurfPos → List Event → Prop where
  | empty {colon value : SurfPos} (token : GLit ':' colon value) : MapValueHead n colon value []
  | implicit {key colon value : SurfPos} {events : List Event}
      (body : TImplicitKey key colon events) (token : GLit ':' colon value) :
      MapValueHead n key value events
  | explicit {question slot keyEnd colon value : SurfPos} {events : List Event}
      (questionToken : GLit '?' question slot)
      (keyS : SBlockIndented n .blockOut slot keyEnd)
      (keyT : TBlockIndented n .blockOut slot keyEnd events)
      (ind : SIndent n keyEnd colon) (token : GLit ':' colon value) :
      MapValueHead n question value events

lemma MapValueHead.surface {n : Nat} {key value ending : SurfPos} {events : List Event}
    (head : MapValueHead n key value events)
    (node : SBlockNode (n+1) .blockOut value ending) : SBlockMapEntry n key ending := by
  cases head with
  | empty token => exact .emptyKeyNode _ _ _ _ token node
  | implicit key token => exact .implicitKeyNode _ _ _ _ _ key.to_surface token node
  | explicit question keyS keyT ind token => exact .explicit _ _ _ _ _ _ _ question keyS ind token (.node _ _ _ _ node)

lemma MapValueHead.trace {n : Nat} {key value ending : SurfPos} {before events : List Event}
    (head : MapValueHead n key value before)
    (node : TBlockNode (n+1) .blockOut value ending events) : TBlockMapEntry n key ending (before ++ events) := by
  cases head with
  | empty token => simpa using TBlockMapEntry.emptyKeyNode _ _ _ _ _ token node
  | implicit key token => exact .implicitKeyNode _ _ _ _ _ _ _ key token node
  | explicit question keyS keyT ind token => exact .explicit _ _ _ _ _ _ _ _ _ question keyT ind token (.node _ _ _ _ _ node)

/-- Produce the outer flow route from the retained original map and the
    actual entry head. This pays the route for EMPTY, implicit and explicit
    map values without supplying a desired FlowRoute or a future node. -/
lemma PairedMapSource.value_flow_route {start first key value base : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} {prior past headEvents : List Event}
    (source : PairedMapSource start first sc level prior)
    (history : TMapPrefix (width sc level) first key past)
    (head : MapValueHead (width sc level) key value headEvents)
    (separation : SSeparate (width sc level+1) .flowOut value base) :
    FlowRoute start base (width sc level+1) (prior ++ past ++ headEvents) := by
  intro ending events content e comments
  have node : TBlockNode (width sc level+1) .blockOut value e events :=
    .flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ content) comments
  have whole := source.trace e _ (history.complete (head.trace node) (.nil _ _))
  simpa only [List.append_nil,List.append_assoc] using whole

lemma PairedMapSource.flow_step {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {prior : List Event}
    (source : PairedMapSource start first before old prior)
    (flow : before.inFlow = true) (step : scanNextToken before = .ok (some after)) :
    ∃ level : Fin after.indents.size, level.val = old.val ∧ PairedMapSource start first after level prior := by
  have arrays := L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step
  have marks := flow_step_pendingKeys before after flow step
  let level : Fin after.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [arrays]; rfl
  refine ⟨level,rfl,source.reindex row ?_⟩
  intro column member _
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,arrays,marks] using member

lemma PairedMapSource.flow_dispatch {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {prior : List Event} {ch : Char}
    (source : PairedMapSource start first before old prior)
    (step : scanNextToken_dispatchFlowIndicators before ch = .ok (some after)) :
    ∃ level : Fin after.indents.size, level.val = old.val ∧ PairedMapSource start first after level prior := by
  have arrays := L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step
  have marks := L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step
  let level : Fin after.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [arrays]; rfl
  refine ⟨level,rfl,source.reindex row ?_⟩
  intro column member _
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,arrays,marks] using member

lemma MapSource.content_floor {start first : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} (source : MapSource start first sc level)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) :
    width sc level+1 ≤ minContentIndentOf sc := by
  have last : sc.indents.size-1 < sc.indents.size := by have := base.size_pos; omega
  have lower := mono.le_last (sc.indents.size-1) last level.val level.isLt (by omega)
  have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last base.size_pos
  have leTop : sc.indents[level].column ≤ sc.currentIndent := by rw [top]; exact lower
  have nonnegative : 0 ≤ sc.currentIndent := Int.le_trans source.nonnegative leTop
  have widths : width sc level ≤ sc.currentIndent.toNat := Int.toNat_le_toNat leTop
  have actual : minContentIndentOf sc = sc.currentIndent.toNat+1 := by
    unfold minContentIndentOf
    omega
  omega

lemma PairedMapSource.flow_path {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {prior : List Event}
    (source : PairedMapSource start first before old prior)
    (positive : 1 ≤ before.flowLevel) (path : FlowClosePath before after) :
    ∃ level : Fin after.indents.size, level.val = old.val ∧ PairedMapSource start first after level prior := by
  induction path with
  | close step zero => exact source.flow_step (by unfold ScannerState.inFlow; simp; omega) step
  | step step pos rest ih =>
    obtain ⟨middle,same,atMiddle⟩ := source.flow_step (by unfold ScannerState.inFlow; simp; omega) step
    obtain ⟨level,index,atLevel⟩ := ih atMiddle pos
    exact ⟨level,index.trans same,atLevel⟩

lemma closed_flow_value_source {base value : SurfPos} {prior : List Event}
    {sc : ScannerState} {n : Nat} (closed : ClosedFlowAt base prior sc)
    (separation : SSeparate (n+1) .flowOut value base)
    (bound : n+1 ≤ minContentIndentOf sc) :
    ∃ ending events, ScannerSurfCorr sc ending ∧
      (∀ e, SSLComments ending e → SBlockNode (n+1) .blockOut value e) ∧
      (∀ e, SSLComments ending e → TBlockNode (n+1) .blockOut value e events) ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut sc.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨ending,events,corr,content,coupling⟩ := closed
  have node := content (n+1) bound
  exact ⟨ending,events,corr,
    (fun e comments => .flowInBlock _ _ _ _ _ _ separation (.content _ _ _ _ node.to_surface) comments),
    (fun e comments => .flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ node) comments),coupling⟩

/-- Completing the ACTUAL flow value produces the next mapping history.
    The source families retain arbitrary future entries, not merely a
    stream that happens to close at this one cursor. -/
lemma PairedMapSource.flow_value_history {start first key value base ending line next : SurfPos}
    {sc : ScannerState} {level : Fin sc.indents.size} {prior past headEvents : List Event}
    (source : PairedMapSource start first sc level prior)
    (historyS : MapPrefix sc level first key)
    (historyT : TMapPrefix (width sc level) first key past)
    (head : MapValueHead (width sc level) key value headEvents)
    (closed : ClosedFlowAt base (prior ++ past ++ headEvents) sc)
    (separation : SSeparate (width sc level+1) .flowOut value base)
    (bound : width sc level+1 ≤ minContentIndentOf sc)
    (corr : ScannerSurfCorr sc ending) (comments : SSLComments ending line)
    (ind : SIndent (width sc level) line next) :
    ∃ events, MapPrefix sc level first next ∧
      TMapPrefix (width sc level) first next (past ++ headEvents ++ events) ∧
      PairedMapSource start next sc level (prior ++ past ++ headEvents ++ events) ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut sc.tokens.toList [] =
        (prior ++ past ++ headEvents ++ events,[]) := by
  obtain ⟨actual,events,atActual,valueS,valueT,coupling⟩ := closed_flow_value_source closed separation bound
  have same := ScannerSurfCorr_unique atActual corr
  subst actual
  have nextS := historyS.push (head.surface (valueS line comments)) ind
  have nextT := historyT.push (head.trace (valueT line comments)) ind
  have absorbed := source.after_history nextS nextT
  refine ⟨events,nextS,?_,?_,coupling⟩
  · simpa only [List.append_assoc] using nextT
  · simpa only [List.append_assoc] using absorbed

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
