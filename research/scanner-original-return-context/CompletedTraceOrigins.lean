import SequenceTraceOrigins
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

lemma SequenceTraceOrigins.floor {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : SequenceTraceOrigins start prior sc) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧
      SeqSlotPair start slot prior sc level ∧ SeqTraceRetain start slot prior sc level ∧ ScannerSurfCorr sc slot ∧
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (width sc level+1) := by
  obtain ⟨slot,level,top,col,source,retained,corr⟩ := phase.origin
  obtain ⟨_,old,oldTop,_,_,_,floor⟩ := phase.phase.floor
  have same : old = level := Fin.ext (oldTop.trans top.symm)
  subst old
  exact ⟨slot,level,top,col,source,retained,corr,floor⟩

/-- The real leaf PRODUCES original after-source and preserved trace-return
    provenance, with its reading floor/separation and actual S/T items. -/
lemma SequenceTraceOrigins.actual_leaf {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    (phase : SequenceTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col : Int)) :
    ∃ (slot : SurfPos) (actual : Fin after.indents.size) (gram scan : SurfPos),
      actual.val = after.indents.size-1 ∧ SeqSlotPair start slot prior after actual ∧ SeqTraceRetain start slot prior after actual ∧ ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      (∀ mid, SSLComments gram mid → TBlockIndented (width after actual) .blockIn slot mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockIndented (width after actual) .blockIn slot mid) ∧
      (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width after actual) mid ending → ExplValueLine start column ending) ∧
      (∀ mid, SSLComments gram mid → ∀ ending events,
        TCompactSeqTail (width after actual) mid ending events → TLYamlStream start ending (prior ++ events)) := by
  obtain ⟨slot,old,top,slotColumn,original,retained,corr,oldFloor⟩ := phase.floor
  obtain ⟨value,prepared⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr before slot corr prep ch walk
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeCorr : ScannerSurfCorr active value := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ch := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  obtain ⟨_,scan,_,_,atScan⟩ := ContentBridge.content_leaf_at 0 activeCorr peek activeBlock notDoc
    amp alias tag literal folded step (Nat.zero_le _)
  have gate := slotGateAt_of_offerPred phase.phase.offer bundle.base walk
  have separationAndFloor : SSeparate (width before old+1) .flowOut slot value ∧
      width before old+1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf active := by
    rcases TPendingNode.content_sep_of_preprocess rfl oldFloor (by omega) (by omega) phase.phase.next
        corr prepared atScan walk notDoc activeBlock step gate with separated | dedent
    · exact separated
    · obtain ⟨line,j,_,zero,under,indent⟩ := dedent
      have cols := L4YAML.Proofs.LandingTab.SIndent_col' indent
      have pos := original.surface.nonnegative
      have beforeCurrent := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
      have lastLt : before.indents.size-1 < before.indents.size := by have := bundle.base.size_pos; omega
      have found := congrArg (fun i : Nat => before.indents[i]?) top
      rw [Array.getElem?_eq_getElem old.isLt,Array.getElem?_eq_getElem lastLt] at found
      have current : before.currentIndent = before.indents[old].column :=
        beforeCurrent.trans (congrArg IndentEntry.column (Option.some.inj found).symm)
      have prepCol := prepared.col_eq
      unfold width at under
      omega
  have arrays := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays]; rfl
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  let atActive : Fin active.indents.size := ⟨old.val,by rw [activeRows,arrays]; exact old.isLt⟩
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have sourceActive := (original.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have retainedActive := (retained.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have widths : width active atActive = width before old := by simp only [width,activeRow,prepRow]
  have activeTop : atActive.val = active.indents.size-1 := by
    change old.val = active.indents.size-1
    rw [activeRows,arrays]; exact top
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have activeMono : L4YAML.Proofs.IndentStackMono.Mono active := mono.of_indents_eq activeRows
  obtain ⟨actual,gram,scan,index,source,corr,whites,item,itemS,packet,trace⟩ := sourceActive.content_leaf activeTop activeMono
    activeCorr peek activeBlock notDoc amp alias tag literal folded step
    (by simpa only [widths] using separationAndFloor.1) (by simpa only [widths] using separationAndFloor.2)
  have afterRows := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have topAfter : actual.val = after.indents.size-1 := by
    have size : after.indents.size = active.indents.size := congrArg Array.size afterRows
    omega
  exact ⟨slot,actual,gram,scan,topAfter,source,retainedActive.content step index,corr,whites,item,itemS,packet,trace⟩

/-- Actual completed phase and the SAME original source/retained trace
    certificate and item witnesses. No independent mirrored row stack. -/
structure CompletedTraceOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  phase : CompletedSequenceProduced start prior sc
  origin : ∃ (slot : SurfPos) (level : Fin sc.indents.size) (gram scan : SurfPos),
    level.val = sc.indents.size-1 ∧ SeqSlotPair start slot prior sc level ∧
    SeqTraceRetain start slot prior sc level ∧ ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    (∀ mid, SSLComments gram mid → SBlockIndented (width sc level) .blockIn slot mid) ∧
    (∀ mid, SSLComments gram mid → TBlockIndented (width sc level) .blockIn slot mid [])

lemma SequenceTraceOrigins.actual_leaf_live {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    (phase : SequenceTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col : Int)) : CompletedTraceOrigins start prior after := by
  have completed := phase.phase.actual_leaf_live bundle walk block notDoc amp alias tag literal folded step proper
  obtain ⟨slot,actual,gram,scan,top,source,retained,corr,whites,itemT,itemS,_⟩ :=
    phase.actual_leaf bundle walk block notDoc amp alias tag literal folded step proper
  exact ⟨completed,slot,actual,gram,scan,top,source,retained,corr,whites,itemS,itemT⟩

lemma CompletedTraceOrigins.original_owners {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedTraceOrigins start prior sc) (bundle : ScanBundle sc) :
    ∃ gram scan, ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        Owner start gram sc column ∧ TraceOwner start gram prior sc column := by
  obtain ⟨slot,level,gram,scan,top,source,retained,corr,whites,itemS,itemT⟩ := phase.origin
  have bound := marked_le_top_row bundle.mono top
  have owners := source.surface.owners bound (fun ending comments => ⟨ending,itemS ending comments,.nil _ _⟩)
  refine ⟨gram,scan,corr,whites,?_⟩
  intro column marked
  refine ⟨owners column marked,?_⟩
  have paid := retained gram sc [] (fun _ member _ => member)
    (fun ending comments => ⟨⟨ending,itemS ending comments,.nil _ _⟩,ending,[],[],itemT ending comments,.nil _ _,rfl⟩)
    column marked (bound column marked)
  simpa only [List.append_nil] using paid

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
