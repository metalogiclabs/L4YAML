import ActualQuestionSequence
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual plain/quoted content reader produces the completed item and
    exact second sequence R2 packet from the original pair. No after row,
    after source, finished item or desired future tail is an input. Actual
    separation/floor production by the preceding walk is separate work. -/
lemma SeqSlotPair.content_leaf {start slot value : SurfPos} {prior : List Event}
    {before after : ScannerState} {level : Fin before.indents.size} {ch : Char}
    (original : SeqSlotPair start slot prior before level)
    (top : level.val = before.indents.size-1)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (corr : ScannerSurfCorr before value) (peek : before.peek? = some ch)
    (block : before.inFlow = false)
    (notDoc : before.col = 0 → atDocumentBoundary before = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent before ch = .ok after)
    (separation : SSeparate (width before level+1) .flowOut slot value)
    (floor : width before level+1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf before) :
    ∃ (actual : Fin after.indents.size) (gram scan : SurfPos), actual.val = level.val ∧
      SeqSlotPair start slot prior after actual ∧ ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      (∀ mid, SSLComments gram mid → TBlockIndented (width after actual) .blockIn slot mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockIndented (width after actual) .blockIn slot mid) ∧
      (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width after actual) mid ending → ExplValueLine start column ending) ∧
      (∀ mid, SSLComments gram mid → ∀ ending events,
        TCompactSeqTail (width after actual) mid ending events → TLYamlStream start ending (prior ++ events)) := by
  have arrays := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  let actual : Fin after.indents.size := ⟨level.val,by rw [arrays]; exact level.isLt⟩
  have row : after.indents[actual] = before.indents[level] := by simp only [arrays]; rfl
  have widths : width after actual = width before level := by simp only [width,row]
  have source : SeqSlotPair start slot prior after actual := original.content step rfl
  obtain ⟨gram,scan,content,whites,atScan⟩ := ContentBridge.content_leaf_at (width before level+1)
    corr peek block notDoc amp alias tag literal folded step floor
  have itemT : ∀ mid, SSLComments gram mid → TBlockIndented (width after actual) .blockIn slot mid [] := by
    intro mid comments
    rw [widths]
    exact .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ content) comments)
  have itemS : ∀ mid, SSLComments gram mid → SBlockIndented (width after actual) .blockIn slot mid := by
    intro mid comments
    rw [widths]
    exact .node _ _ _ _ (.flowInBlock _ _ _ _ _ _ separation (.content _ _ _ _ content.to_surface) comments)
  have bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after, column ≤ width after actual := by
    intro column member
    rw [widths]
    exact marked_le_top_row mono top column
      ((L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
        (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)
  refine ⟨actual,gram,scan,rfl,source,atScan,whites,itemT,itemS,source.pending_content_pack bound itemS,?_⟩
  intro mid comments ending events tail
  have fill : TraceSeqFill after actual slot ending events :=
    ⟨mid,[],events,itemT mid comments,tail,by simp⟩
  exact source.trace ending events fill

/-- A real sequence-role park has the content floor at its actual row.
    This is read from current rows/cursor evidence, not a saved mode. -/
lemma QuestionSequenceProduced.floor {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : QuestionSequenceProduced start prior sc) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧
      SeqSlotPair start slot prior sc level ∧ ScannerSurfCorr sc slot ∧
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (width sc level+1) := by
  obtain ⟨slot,level,_,_,_,top,col,source,corr,_⟩ := phase.active
  have positive : 0 < sc.indents.size := by have := level.isLt; omega
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
  have lastLt : sc.indents.size-1 < sc.indents.size := by omega
  have found := congrArg (fun i : Nat => sc.indents[i]?) top
  rw [Array.getElem?_eq_getElem level.isLt,Array.getElem?_eq_getElem lastLt] at found
  have row : sc.indents[level] = sc.indents[sc.indents.size-1] := Option.some.inj found
  have atTop : sc.currentIndent = sc.indents[level].column := current.trans (congrArg IndentEntry.column row.symm)
  have nonnegative := source.surface.nonnegative
  refine ⟨slot,level,top,col,source,corr,phase.nic,?_⟩
  unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf width
  rw [atTop]
  omega

/-- The real proper scalar/quoted leaf transition PRODUCES separation,
    reading floor, selected after row, original source and both return
    continuations. No separator/floor/finished item/after source is supplied.
    Other characters and dedented content are separate source phases. -/
lemma QuestionSequenceProduced.actual_leaf {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    (phase : QuestionSequenceProduced start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col : Int)) :
    ∃ (slot : SurfPos) (actual : Fin after.indents.size) (gram scan : SurfPos),
      actual.val = after.indents.size-1 ∧ SeqSlotPair start slot prior after actual ∧ ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      (∀ mid, SSLComments gram mid → TBlockIndented (width after actual) .blockIn slot mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockIndented (width after actual) .blockIn slot mid) ∧
      (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width after actual) mid ending → ExplValueLine start column ending) ∧
      (∀ mid, SSLComments gram mid → ∀ ending events,
        TCompactSeqTail (width after actual) mid ending events → TLYamlStream start ending (prior ++ events)) := by
  obtain ⟨slot,old,top,slotColumn,original,corr,oldFloor⟩ := phase.floor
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
  have gate := slotGateAt_of_offerPred phase.offer bundle.base walk
  have separationAndFloor : SSeparate (width before old+1) .flowOut slot value ∧
      width before old+1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf active := by
    rcases TPendingNode.content_sep_of_preprocess rfl oldFloor (by omega) (by omega) phase.next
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
  exact ⟨slot,actual,gram,scan,topAfter,source,corr,whites,item,itemS,packet,trace⟩

/-- Plain and quoted scalars do not change assurance events. The real
    content arm and existing trace coupling supply the actual token effect. -/
lemma actual_leaf_silent {before after : ScannerState} {value : SurfPos} {ch : Char}
    (corr : ScannerSurfCorr before value) (peek : before.peek? = some ch)
    (zero : before.flowLevel = 0)
    (notDoc : before.col = 0 → atDocumentBoundary before = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!')
    (step : scanNextToken_dispatchContent before ch = .ok after) :
    ∀ handles, L4YAML.Proofs.Serialization.TokenEvents.goOut after.tokens.toList handles =
      L4YAML.Proofs.Serialization.TokenEvents.goOut before.tokens.toList handles := by
  obtain ⟨scan,arm⟩ := contentArm_of_dispatch before value ch corr peek notDoc (by intro positive; omega) step
  obtain ⟨events,push,split⟩ := ContentBridge.accum_step_content_trace_out arm corr peek zero step
  have nil : events = [] := by
    rcases split with scalar | quoted | block | anchor | tagged | aliased
    · exact scalar.1
    · exact quoted.1
    · exact block.1
    · exact (amp anchor.1).elim
    · exact (tag tagged.1).elim
    · exact (alias aliased.1).elim
  subst events
  intro handles
  simpa only [List.append_nil] using push.goOut_at handles

/-- A completed real sequence item retains BOTH produced item witnesses
    and its ORIGINAL arbitrary-tail continuation in the live T park. -/
structure CompletedSequenceProduced (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  sources : MappingSourcePairs start sc
  active : ∃ (slot : SurfPos) (level : Fin sc.indents.size) (block gram scan : SurfPos) (closed opened : List Event),
    level.val = sc.indents.size-1 ∧ SeqSlotPair start slot prior sc level ∧ ScannerSurfCorr sc scan ∧
    GStar SSWhite gram scan ∧
    (∀ mid, SSLComments gram mid → SBlockIndented (width sc level) .blockIn slot mid) ∧
    (∀ mid, SSLComments gram mid → TBlockIndented (width sc level) .blockIn slot mid []) ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block scan closed opened [] ∧ closed ++ opened = prior

lemma QuestionSequenceProduced.actual_leaf_live {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    (phase : QuestionSequenceProduced start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col : Int)) : CompletedSequenceProduced start prior after := by
  obtain ⟨slot,level,gram,scan,top,source,corr,whites,itemT,itemS,packet,trace⟩ :=
    phase.actual_leaf bundle walk block notDoc amp alias tag literal folded step proper
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have zero : active.flowLevel = 0 := by
    have noPositive : ¬ 0 < active.flowLevel := of_decide_eq_false activeBlock
    omega
  obtain ⟨oldSlot,_,blockPos,closed,opened,_,_,_,oldCorr,state,_,coupled⟩ := phase.active
  obtain ⟨value,prepared⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr before oldSlot oldCorr prep ch walk
  have activeCorr : ScannerSurfCorr active value := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ch := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have silent := actual_leaf_silent activeCorr peek zero notDoc amp alias tag step
  have afterState : DocBridge.TSLYamlStream start after blockPos closed opened [] :=
    ⟨state.stream,(silent []).trans (by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events)⟩
  have afterPending : TPendingNode start after false blockPos scan closed opened [] := by
    apply TPendingNode.pendingBlockContent blockPos scan gram (width after level) closed opened
    · intro mid comments
      have result := trace mid comments mid [] (TCompactSeqTail.nil _ _)
      simpa only [List.append_nil,coupled] using result
    · intro mid comments ending events tail
      simpa only [coupled] using trace mid comments ending events tail
    · exact whites
    · exact TPendingNode.content_offset_pos peek notDoc step
  have familyActive : MappingSourcePairs start active := (phase.sources.preprocess walk).restrict
    (RowsFrom.of_eq activeRows) (by
      intro c member
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have afterRows := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have familyAfter : MappingSourcePairs start after := familyActive.restrict (RowsFrom.of_eq afterRows) (fun _ member =>
    (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member)
  exact ⟨familyAfter,slot,level,blockPos,gram,scan,closed,opened,top,source,corr,whites,itemS,itemT,afterState,afterPending,coupled⟩

lemma CompletedSequenceProduced.pending_content_pack {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedSequenceProduced start prior sc) (bundle : ScanBundle sc) :
    ∃ (gram : SurfPos) (level : Fin sc.indents.size),
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending := by
  obtain ⟨slot,level,_,gram,_,_,_,top,source,_,_,itemS,_⟩ := phase.active
  exact ⟨gram,level,source.pending_content_pack (marked_le_top_row bundle.mono top) itemS⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
