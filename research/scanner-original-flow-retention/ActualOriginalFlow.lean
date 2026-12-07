import FrozenOriginalFlow
import FlowOpenFromSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual question park's successful right-hand flow open produces
its required separation. Run-end underflow contradicts the actual column;
the tab alternative is refused by the existing located tab gate. -/
lemma original_question_flow_separation {start question slot opening : SurfPos} {prior : List Event}
    {before prep : ScannerState} {c : Char}
    (original : FrozenOriginalQuestion start question slot prior before)
    (corr : ScannerSurfCorr before slot) (next : NextIsSep before)
    (nic : before.needIndentCheck = false)
    (walk : scanNextToken_preprocess before = .ok (some (prep,c)))
    (prepared : ScannerSurfCorr prep opening) (bracket : c = '[' ∨ c = '{')
    (right : before.currentIndent < (prep.col : Int)) :
    SSeparate (question.col+1) .flowOut slot opening := by
  obtain ⟨level,top,column,token,_,source,_⟩ := original.origin
  have floor : IndentFloor before (question.col+1) := ⟨nic,original.floor⟩
  have positive : 0 < before.indents.size := by have := level.isLt; omega
  have current : before.currentIndent = before.indents[level].column := by
    change before.currentIndent = before.indents[level.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
  have nonnegative := source.surface.nonnegative
  have widthCurrent : before.currentIndent = (question.col : Int) := by unfold width at column; omega
  have slotColumn : slot.col = question.col+1 := by cases token; rfl
  obtain ⟨actual,atActual,separated⟩ := preprocess_some_separate_at_floor (question.col+1)
    before slot prep c floor corr walk (GStar.nil _) (fun _ _ => next.gate)
  have same : actual = opening := ScannerSurfCorr_unique atActual prepared
  subst actual
  rcases separated with separated | under
  · exact resolve_eps_of_next next corr prepared (preprocess_some_peek walk) bracket separated.1
  · obtain ⟨line,_,zero,under,tabFacts,_⟩ := under
    obtain ⟨j,sx,short,indent,_,endingOrTab⟩ := under
    rcases endingOrTab with ending | tab
    · have col := L4YAML.Proofs.LandingTab.SIndent_col' indent
      rw [ending,zero] at col
      have prepCol := prepared.col_eq
      omega
    · exact (flowOpen_underRunTab_refuted floor tabFacts
        (by intro same; have := congrArg SurfPos.col same; omega) zero short indent tab bracket walk).elim

/-- Actual before question+fold state and real open PRODUCE the whole
matched original flow phase,including route,floor and arbitrary prior
history/ancestor callbacks. No caller OpenFacts,after owner/source,
separation or whole-input acceptance premise. -/
lemma QuestionTraceOrigins.actual_flow_open {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {c : Char}
    (phase : QuestionTraceOrigins start prior before) (surface : SDepth0 start before)
    (bundle : ScanBundle before) (zero : before.flowLevel = 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,c)))
    (dispatch : scanNextToken_dispatchFlowIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      c = .ok (some after))
    (step : scanNextToken before = .ok (some after)) (positive : 1 ≤ after.flowLevel)
    (right : before.currentIndent < (prep.col : Int)) : OriginalQuestionFlow start prior after := by
  obtain ⟨question,slot,corr,original⟩ := FrozenOriginalQuestion.of_current phase
  obtain ⟨opening,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep c walk
  have bracket : c = '[' ∨ c = '{' := (open_step_bracket step zero positive).2 prep c walk
  have separation := original_question_flow_separation original corr phase.phase.next phase.phase.nic
    walk prepared bracket right
  have keyTop : before.explicitKeyCol ≤ before.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := phase.phase.produced.1
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop right
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have rows : after.indents = before.indents :=
    (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents dispatch).trans (activeRows.trans arrays.1)
  have marks : after.pendingKeys = before.pendingKeys :=
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys dispatch).trans (activeMarks.trans arrays.2)
  have frozen := original.transport rows marks
  obtain ⟨level,_,column,_,mapping,parent,_⟩ := original.origin
  have route : FlowRoute start opening (question.col+1) prior := by
    intro ending events content last comments
    apply parent.trace last events
    have key : TBlockIndented question.col .blockOut slot last events :=
      .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ content) comments)
    simpa only [TraceFill,mapping,Bool.false_eq_true,↓reduceIte,← column] using key
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,block,closed,opened,state,_,coupled⟩ := phase.phase.produced
  have preparedEvents : goOut prep.tokens.toList [] = (prior,[]) := by
    simpa only [coupled] using (preprocess_goOut walk).trans state.events
  have clear : before.directivesPresent = false := (open_step_bracket step zero positive).1
  have aligned := FlowAt.open_from_route step zero positive walk prepared preparedEvents surface clear bundle
    state.stream coupled route frozen.floor
  exact ⟨question,slot,opening,positive,frozen,separation,aligned⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
