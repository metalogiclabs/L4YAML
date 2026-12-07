import CompletedValueOwners
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- CURRENT original value park plus the actual proper plain/quoted reader
    PRODUCES the completed value, original older owners, S value lines,
    arbitrary T mapping-tail return and actual event-coupled T park.
    Physical landing/right guard excludes the separate dedented-value branch.
    Feeds scanner trace converse via the following real ancestor colon. -/
lemma ValueTraceOrigins.actual_leaf {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    (phase : ValueTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (right : before.col ≤ prep.col)
    (row : before.currentIndent+1 = (before.col : Int))
    (consumed : before.col-1 ∉ L4YAML.Proofs.RegisterWitness.markedCols before) :
    CompletedValueTraceOrigins start prior after := by
  obtain ⟨oldGram,line,colon,value,blockPos,closed,opened,column,valueColumn,corr,comments,indent,token,
    surface,original,state,_,coupled,floor⟩ := phase.active
  obtain ⟨landing,prepared⟩ := scanNextToken_preprocess_corr before value corr prep ch walk
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeCorr : ScannerSurfCorr active landing := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ch := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  obtain ⟨_,scan,_,_,atScan⟩ := ContentBridge.content_leaf_at 0 activeCorr peek activeBlock notDoc
    amp alias tag literal folded step (Nat.zero_le _)
  have gate := slotGateAt_of_offerPred phase.offer bundle.base walk
  have separationAndFloor : SSeparate (column+1) .flowOut value landing ∧
      column+1 ≤ minContentIndentOf active := by
    rcases TPendingNode.content_sep_of_preprocess rfl floor (by omega) (by omega) phase.next
        corr prepared atScan walk notDoc activeBlock step gate with separated | dedent
    · exact separated
    · obtain ⟨line,j,_,zero,under,indent⟩ := dedent
      have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
      have beforeColumn := corr.col_eq
      have afterColumn := prepared.col_eq
      omega
  obtain ⟨gram,actual,content,whites,afterCorr⟩ := ContentBridge.content_leaf_at (column+1)
    activeCorr peek activeBlock notDoc amp alias tag literal folded step separationAndFloor.2
  have itemT : ∀ ending, SSLComments gram ending → TBlockIndented column .blockOut value ending [] := by
    intro ending trailing
    exact .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ separationAndFloor.1 (.content _ _ _ _ _ content) trailing)
  have itemS : ∀ ending, SSLComments gram ending → SBlockIndented column .blockOut value ending := by
    intro ending trailing
    exact .node _ _ _ _ (.flowInBlock _ _ _ _ _ _ separationAndFloor.1 (.content _ _ _ _ content.to_surface) trailing)
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have coverAll : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member
    have prepMark : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using activeMark
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMark
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c < column →
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := fun c member _ => coverAll c member
  have currentColumn : before.col = column+1 := by have := corr.col_eq; omega
  have lastLt : before.indents.size-1 < before.indents.size := by have := bundle.base.size_pos; omega
  let last : Fin before.indents.size := ⟨before.indents.size-1,lastLt⟩
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have currentWidth : width before last = column := by unfold width; dsimp [last]; omega
  have bound : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c < column := by
    intro c member
    have marked := coverAll c member
    have below := marked_le_top_row bundle.mono (show last.val = before.indents.size-1 from rfl) c marked
    rw [currentWidth] at below
    have different : c ≠ column := by intro same; subst c; rw [currentColumn] at consumed; exact consumed marked
    omega
  have returned : ∀ ending, SSLComments gram ending →
      TResumeFrames (TLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending prior := by
    intro ending trailing
    simpa only [List.append_nil] using original.colon_return comments indent token ending [] (itemT ending trailing)
  have zero : active.flowLevel = 0 := by
    unfold ScannerState.inFlow at activeBlock
    simpa using activeBlock
  have silent := actual_leaf_silent activeCorr peek zero notDoc amp alias tag step []
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have afterState : DocBridge.TSLYamlStream start after blockPos closed opened [] :=
    ⟨state.stream,by rw [silent,activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have afterPending : TPendingNode start after false blockPos actual closed opened [] :=
    .pendingContent blockPos actual gram closed opened
      (fun ending trailing => by simpa only [coupled] using (returned ending trailing).close)
      whites (TPendingNode.content_offset_pos peek notDoc step)
  exact ⟨⟨gram,actual,column,afterCorr,whites,returned,
      fun c member => original.completed_value comments indent token itemS itemT cover c member (bound c member),
      fun c member => original.surface.completed_value_lines comments indent token itemS cover c member (bound c member)⟩,
    ⟨blockPos,actual,closed,opened,afterState,afterPending,afterCorr,coupled⟩⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
