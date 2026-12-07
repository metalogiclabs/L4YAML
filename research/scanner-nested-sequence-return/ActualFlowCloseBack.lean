import EventfulFlowImplicitKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/- Capstone chain: actual closing dispatch→original eventful key/live
   value production→the three R2 consumers→ScanTraceGap.block/flowClose
   →scan_trace_of_gap. This discharges a PHYSICAL guard,not global B/BF. -/

lemma flow_dispatch_close_back {sc after : ScannerState} {cursor : SurfPos} {ch : Char}
    (corr : ScannerSurfCorr sc cursor) (peek : sc.peek?=some ch)
    (raw : scanNextToken_dispatchFlowIndicators sc ch=.ok (some after))
    (positive : 1≤sc.flowLevel) (zero : after.flowLevel=0) :
    after.peekBack?=some ']' ∨ after.peekBack?=some '}' := by
  unfold scanNextToken_dispatchFlowIndicators at raw
  replace raw := peel_flowAdj raw
  simp only [bind, Except.bind, pure, Except.pure] at raw
  split at raw
  · have same := Option.some.inj (Except.ok.inj raw)
    subst after
    have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sc
    omega
  · split at raw
    · rename_i bracket
      have character : ch=']' := by simpa only [beq_iff_eq] using bracket
      split at raw
      · simp at raw
      · split at raw
        · simp at raw
        · split at raw
          · simp at raw

          · have same := Option.some.inj (Except.ok.inj raw)
            subst after
            exact .inl (scanFlowSequenceEnd_peekBack corr (peek.trans (congrArg some character)))
    · split at raw
      · have same := Option.some.inj (Except.ok.inj raw)
        subst after
        have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sc
        omega
      · split at raw
        · rename_i bracket
          have character : ch='}' := by simpa only [beq_iff_eq] using bracket
          split at raw
          · simp at raw
          · split at raw
            · simp at raw
            · split at raw
              · simp at raw
              · have same := Option.some.inj (Except.ok.inj raw)
                subst after
                exact .inr (scanFlowMappingEnd_peekBack corr (peek.trans (congrArg some character)))
        · split at raw
          · split at raw
            · simp at raw
            · split at raw
              · simp at raw
              · rename_i next entry
                have same := Option.some.inj (Except.ok.inj raw)
                subst after
                have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel sc next entry
                omega
          · simp at raw


/-- A real outer close,including all preprocess/check/dispatch branches,
    produces the closing back-character from its physical cursor. -/
lemma actual_flow_close_back {before after : ScannerState} {cursor : SurfPos}
    (corr : ScannerSurfCorr before cursor)
    (actual : scanNextToken before=.ok (some after))
    (positive : 1≤before.flowLevel) (zero : after.flowLevel=0) :
    after.peekBack?=some ']' ∨ after.peekBack?=some '}' := by
  unfold scanNextToken at actual
  simp only [bind, Except.bind, pure, Except.pure] at actual
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  rename_i prep ch walk
  have level:=preprocess_preserves_flowLevel before prep ch walk
  obtain ⟨prepared,atPrepared⟩ := scanNextToken_preprocess_corr before cursor corr prep ch walk
  have peek:=preprocess_some_peek walk
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  rename_i structural structuralStep
  split at actual
  · simp only [Except.ok.injEq, Option.some.injEq] at actual
    have := L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ structuralStep
    subst actual
    omega
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  rename_i flow flowStep
  have activeLevel : (if prep.allowDirectives then
      {prep with allowDirectives:=false,documentEverStarted:=true} else prep).flowLevel=prep.flowLevel := by
    split <;> rfl
  have activePeek : (if prep.allowDirectives then
      {prep with allowDirectives:=false,documentEverStarted:=true} else prep).peek?=some ch := by
    split <;> exact peek
  split at actual
  · simp only [Except.ok.injEq, Option.some.injEq] at actual
    subst actual
    exact flow_dispatch_close_back (corr_of_allowDirectives_update atPrepared) activePeek flowStep (by omega) zero
  split at actual <;> (try (simp at actual; done))
  rename_i block blockStep
  split at actual
  · simp only [Except.ok.injEq, Option.some.injEq] at actual
    have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ blockStep
    subst actual
    omega
  split at actual <;> (try (simp at actual; done))
  split at actual <;> (try (simp at actual; done))
  rename_i content contentStep
  simp only [Except.ok.injEq, Option.some.injEq] at actual
  have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ contentStep
  subst actual
  omega

/-- The entire actual first-close path pays its physical closing guard.
    No flow syntax,closed semantic node,owner or finite depth bound is an
    input. Cursor correspondence rides each real step. -/
lemma _root_.L4YAML.Proofs.Serialization.TraceOf.FlowClosePath.closing_back {before after : ScannerState} {cursor : SurfPos}
    (path : FlowClosePath before after) (positive : 1≤before.flowLevel)
    (corr : ScannerSurfCorr before cursor) :
    after.peekBack?=some ']' ∨ after.peekBack?=some '}' := by
  induction path generalizing cursor with
  | close step zero => exact actual_flow_close_back corr step positive zero
  | step step nextPositive rest ih =>
    obtain ⟨nextCursor,nextCorr⟩ := scanNextToken_corr _ _ corr _ step
    exact ih nextPositive nextCorr

/-- The actual eventful key producer with its observed closing guard
    discharged by the real first-close path. The exact legacy API remains. -/
lemma FlowMotion.actual_implicit_key_from_path {start first : SurfPos} {prior : List Event}
    {atOpen opened closed prep after : ScannerState} {ch : Char}
    (motion : FlowMotion start first prior opened)
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch=.ok (some opened))
    (atFirst : ScannerSurfCorr atOpen first)
    (zero : atOpen.flowLevel=0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened) (positive : 1≤opened.flowLevel)
    (fresh : atOpen.simpleKey.pos=atOpen.currentPos)
    (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed=.ok (some (prep,':')))
    (colonDispatch : scanNextToken_dispatchBlockIndicators prep ':'=.ok (some after)) (block : prep.inFlow=false)
    (live : (scanValueClearKey prep).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∃ colon value keyEvents, ScannerSurfCorr prep colon ∧ GLit ':' colon value ∧
      ScannerSurfCorr after value ∧ TImplicitKey first colon keyEvents ∧
      goOut closed.tokens.toList []=(prior++keyEvents,[]) := by
  have closing : closed.peekBack?=some ']' ∨ closed.peekBack?=some '}' := by
    obtain ⟨_,_,_,cursor,_,_,_,_,corr,_,_,_⟩ := motion
    exact path.closing_back positive corr
  exact motion.actual_implicit_key dispatch atFirst zero sync openedSync positive fresh path
    closing walk colonDispatch block live nonempty

end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
