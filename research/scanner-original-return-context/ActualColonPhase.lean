import ActualColonGeometry
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

lemma TraceOwner.restrictOriginal {start gram : SurfPos} {live : List Event} {column : Nat}
    {before after : ScannerState} (original : TraceOwner start gram live before column)
    (cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c < column →
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) : TraceOwner start gram live after column := by
  rw [TraceOwner] at original ⊢
  obtain ⟨question,slot,preEvents,keyEvents,token,keyS,completeS,ancestorsS,key,context,coupled,retained⟩ := original
  refine ⟨question,slot,preEvents,keyEvents,token,keyS,completeS,?_,key,context,coupled,?_⟩
  · intro older marked below value entry ending tail
    exact ancestorsS older (cover older marked below) below value entry ending tail
  · intro nextGram future events futureCover filledS filled older marked below
    exact retained nextGram future events
      (fun c member bound => cover c (futureCover c member bound) bound) filledS filled
      older (cover older marked below) below

/-- Real explicit-value park, retaining the original completed key and its
    ancestry at the CURRENT scanner state. Its width is a grammar obligation
    fixed by the actual cursor immediately after ':', not a copied mode. -/
structure ValueTraceOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  active : ∃ (gram line colon value block : SurfPos) (closed opened : List Event) (n : Nat),
    value.col = n+1 ∧ ScannerSurfCorr sc value ∧ SSLComments gram line ∧ SIndent n line colon ∧
    GLit ':' colon value ∧ Owner start gram sc n ∧ TraceOwner start gram prior sc n ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block value closed opened [] ∧ closed++opened=prior ∧
    IndentFloor sc (n+1)
  next : NextIsSep sc
  offer : OfferPred sc.tokens

/-- CURRENT completed sequence + actual later-line marked colon walk/raw
    dispatch PRODUCES comments, indentation, original key owners, actual T
    value park and event coupling. No owner/key/layout/after-route input. -/
lemma CompletedTraceOrigins.actual_landed_colon {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : CompletedTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep) :
    ValueTraceOrigins start prior after := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := phase.original_owners bundle
  obtain ⟨line,colon,comments,indent,prepared,saved,fresh⟩ :=
    actual_landed_colon_layout corr whites next nic real later nonzero walk block dispatch
  have originalMark := (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem marked
  have originals := owners prep.col originalMark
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
  obtain ⟨_,_,blockPos,_,_,closed,opened,_,_,_,_,_,_,state,_,coupled⟩ := phase.phase.active
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have route : ∀ value ending events, GLit ':' colon value → TBlockNode (prep.col+1) .blockOut value ending events →
      TLYamlStream start ending (closed++opened++events) := by
    intro value ending events token node
    have paid := (originals.2.colon_return comments indent token ending events (.node _ _ _ _ _ node)).close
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
  have surface := originals.1.restrictOriginal (fun c member _ => coverAfter c member)
  have trace := originals.2.restrictOriginal (fun c member _ => coverAfter c member)
  have colValue : value.col = prep.col+1 := by
    have step : value.col = colon.col+1 := by cases token; rfl
    rw [prepared.col_eq] at step
    exact step
  exact ⟨⟨gram,line,colon,value,blockPos,closed,opened,prep.col,colValue,afterCorr,comments,indent,token,
    surface,trace,afterState,afterPending,coupled,floor⟩,afterNext,dispatchBlock_colon_offerPred dispatch⟩

lemma ValueTraceOrigins.depth0 {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : ValueTraceOrigins start prior sc) : TDepth0 start sc := by
  obtain ⟨_,_,_,value,block,closed,opened,_,_,corr,_,_,_,_,_,state,pending,_⟩ := phase.active
  exact ⟨false,block,value,closed,opened,[],state,pending,corr,by intro h; cases h⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
