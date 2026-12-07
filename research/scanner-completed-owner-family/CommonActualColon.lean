import CompletedOwnerFamily
import ColonPhysicalSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- ONE actual colon consumer for sequence,value and flow-completed keys.
No phase-specific state,caller after-owner/layout/route,or event reset. -/
lemma CompletedOwnerFamily.actual_landed_colon {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : CompletedOwnerFamily start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep) :
    ValueTraceOrigins start prior after := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := phase.atKey
  obtain ⟨line,colon,comments,indent,prepared,saved,fresh⟩ :=
    actual_landed_colon_layout corr whites next nic real later nonzero walk block dispatch
  have originalMark := (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem marked
  have original := owners prep.col originalMark
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeKey : active.simpleKey = prep.simpleKey := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeCorr : ScannerSurfCorr active colon := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ':' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have slotsPrep : prep.simpleKey.possible = true → ∀ i t,
      i = prep.simpleKey.tokenIndex ∨ i = prep.simpleKey.tokenIndex+1 →
      prep.tokens.toList[i]? = some t → t.val = .placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv before prep ':' walk bundle.akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht
      exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht
      exact h4 h2
  have slotsActive : active.simpleKey.possible = true → ∀ i t,
      i = active.simpleKey.tokenIndex ∨ i = active.simpleKey.tokenIndex+1 →
      active.tokens.toList[i]? = some t → t.val = .placeholder := by
    simpa only [activeKey,activeTokens] using slotsPrep
  obtain ⟨blockPos,closed,opened,state,coupled⟩ := phase.state
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have route : ∀ value ending events, GLit ':' colon value → TBlockNode (prep.col+1) .blockOut value ending events →
      TLYamlStream start ending (closed++opened++events) := by
    intro value ending events token node
    have paid := (original.colon_return comments indent token ending events (.node _ _ _ _ _ node)).close
    simpa only [coupled] using paid
  have floor : IndentFloor after (prep.col+1) :=
    indicator_floor_colon_at_col_of_save prepared.col_eq prepared activeBlock fresh walk dispatch
  have afterNext := dispatchBlock_colon_next activeBlock peek dispatch
  obtain ⟨value,token,afterCorr,afterState,afterPending⟩ :=
    TPendingNode.colon_step stateActive activeCorr peek dispatch slotsActive route floor afterNext
  have coverAfter : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.scanValue_markedCols
      (dispatchBlock_colon_scanValue dispatch) (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have prepMark : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using activeMark
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMark
  have trace := original.restrictOriginal (fun c member _ => coverAfter c member)
  have colValue : value.col = prep.col+1 := by
    have step : value.col = colon.col+1 := by cases token; rfl
    rw [prepared.col_eq] at step
    exact step
  exact ⟨⟨gram,line,colon,value,blockPos,closed,opened,prep.col,colValue,afterCorr,comments,indent,token,
    trace.surface,trace,afterState,afterPending,coupled,floor⟩,afterNext,dispatchBlock_colon_offerPred dispatch⟩

/-- The actual marked later-line colon AND actual proper value reader
    PRODUCE original after-value ownership. Physical row/consumed-mark
    facts are produced internally; neither is a caller premise.
    Feeds scanner trace converse and the strict R2 value-line consumers. -/
lemma CompletedOwnerFamily.actual_colon_value {start : SurfPos} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {before prep middle leafPrep after : ScannerState} {ch : Char}
    (phase : CompletedOwnerFamily start prior before) (bundle : ScanBundle before)
    (colonWalk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (colonBlock : prep.inFlow = false)
    (colonRaw : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some middle))
    (colonStep : scanNextToken before = .ok (some middle))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep)
    (leafWalk : scanNextToken_preprocess middle = .ok (some (leafPrep,ch)))
    (leafBlock : leafPrep.inFlow = false)
    (notDoc : (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep).col = 0 →
      atDocumentBoundary (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (content : scanNextToken_dispatchContent
      (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep)
      ch = .ok after)
    (right : middle.col ≤ leafPrep.col) : CompletedValueTraceOrigins start prior after := by
  have parked := phase.actual_landed_colon bundle colonWalk colonBlock colonRaw next nic real later nonzero marked
  obtain ⟨gram,scan,corr,whites,_⟩ := phase.atKey
  have physical := actual_marked_colon_physical bundle corr whites next nic real later nonzero colonWalk colonBlock colonRaw marked
  exact parked.actual_leaf (bundle.step colonStep) leafWalk leafBlock notDoc amp alias tag literal folded content right
    physical.1 physical.2


end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
