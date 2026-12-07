import OriginalSequenceMapFrames
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual proper plain/quoted reader at OR RIGHT of the row floor.
The before slot remains explicitly linked,including implicit values whose
colon sits right of their saved key. No exact row+1 cursor is assumed.
Only physical before-state observations and dispatch are inputs. Reading,
separation,floor,after rows/marks/events and both grammar sides are produced.
Context is explicit so mapping keys and sequence items use the same reader. -/
lemma actual_proper_block_node_at_or_right {before prep after : ScannerState} {entry : SurfPos}
    {row : Fin before.indents.size} {ch : Char} (context : YamlContext)
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before entry)
    (top : row.val = before.indents.size-1) (column : width before row+1 ≤ entry.col)
    (nonnegative : 0 ≤ before.indents[row].column)
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (offer : OfferPred before.tokens)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int)) :
    ∃ gram scan, ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      after.indents = before.indents ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) ∧
      goOut after.tokens.toList [] = goOut before.tokens.toList [] ∧ 0 < after.offset ∧
      (∀ mid, SSLComments gram mid → TBlockNode (width before row+1) context entry mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockNode (width before row+1) context entry mid) := by
  have current : before.currentIndent = before.indents[row].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent = before.indents[row.val].column
    simpa only [top] using last
  have oldFloor : IndentFloor before (width before row+1) := by
    refine ⟨nic,?_⟩
    unfold minContentIndentOf width
    rw [current]
    omega
  obtain ⟨value,prepared⟩ := scanNextToken_preprocess_corr before entry corr prep ch walk
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeCorr : ScannerSurfCorr active value := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ch := by
    have observed := preprocess_some_peek walk
    dsimp [active]; split <;> exact observed
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  obtain ⟨_,_,_,_,atScan0⟩ := ContentBridge.content_leaf_at 0 activeCorr peek activeBlock notDoc
    amp alias tag literal folded step (Nat.zero_le _)
  have gate := slotGateAt_of_offerPred offer bundle.base walk
  have separationAndFloor : SSeparate (width before row+1) .flowOut entry value ∧
      width before row+1 ≤ minContentIndentOf active := by
    rcases TPendingNode.content_sep_of_preprocess rfl oldFloor (by omega) (by omega) next
      corr prepared atScan0 walk notDoc activeBlock step gate with separated | dedent
    · exact separated
    · obtain ⟨line,j,_,zero,under,indent⟩ := dedent
      have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
      have actualCol := prepared.col_eq
      unfold width at under
      omega
  obtain ⟨gram,scan,content,whites,atScan⟩ := ContentBridge.content_leaf_at (width before row+1)
    activeCorr peek activeBlock notDoc amp alias tag literal folded step separationAndFloor.2
  have grammarT : ∀ mid, SSLComments gram mid → TBlockNode (width before row+1) context entry mid [] := by
    intro mid comments
    exact .flowInBlock _ _ _ _ _ _ _ separationAndFloor.1 (.content _ _ _ _ _ content) comments
  have grammarS : ∀ mid, SSLComments gram mid → SBlockNode (width before row+1) context entry mid := by
    intro mid comments
    exact .flowInBlock _ _ _ _ _ _ separationAndFloor.1 (.content _ _ _ _ content.to_surface) comments
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have afterRows := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMember := (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member
    have prepMember : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using activeMember
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMember
  have zero : active.flowLevel = 0 := by
    have noPositive : ¬ 0 < active.flowLevel := of_decide_eq_false activeBlock
    omega
  have silent := actual_leaf_silent activeCorr peek zero notDoc amp alias tag step
  have events : goOut after.tokens.toList [] = goOut before.tokens.toList [] := by
    rw [silent [],activeTokens]
    exact preprocess_goOut walk
  exact ⟨gram,scan,atScan,whites,afterRows.trans (activeRows.trans prepRows),cover,events,
    TPendingNode.content_offset_pos peek notDoc step,grammarT,grammarS⟩

/-- Existing indented-node API retained as the wrapper of the actual node producer. -/
lemma actual_proper_block_leaf_at_or_right {before prep after : ScannerState} {entry : SurfPos}
    {row : Fin before.indents.size} {ch : Char} (context : YamlContext)
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before entry)
    (top : row.val = before.indents.size-1) (column : width before row+1 ≤ entry.col)
    (nonnegative : 0 ≤ before.indents[row].column)
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (offer : OfferPred before.tokens)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int)) :
    ∃ gram scan, ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      after.indents = before.indents ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) ∧
      goOut after.tokens.toList [] = goOut before.tokens.toList [] ∧ 0 < after.offset ∧
      (∀ mid, SSLComments gram mid → TBlockIndented (width before row) context entry mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockIndented (width before row) context entry mid) := by
  obtain ⟨gram,scan,corrAfter,whites,rows,cover,events,positive,nodeT,nodeS⟩ :=
    actual_proper_block_node_at_or_right context bundle corr top column nonnegative next nic offer
      walk block notDoc amp alias tag literal folded step proper
  exact ⟨gram,scan,corrAfter,whites,rows,cover,events,positive,
    fun mid comments => .node _ _ _ _ _ (nodeT mid comments),
    fun mid comments => .node _ _ _ _ (nodeS mid comments)⟩

/-- Preserve the exact existing public reader contract. Its stronger
row+1 premise is a special case of the general actual-reader producer. -/
lemma actual_proper_block_leaf {before prep after : ScannerState} {entry : SurfPos}
    {row : Fin before.indents.size} {ch : Char} (context : YamlContext)
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before entry)
    (top : row.val = before.indents.size-1) (column : entry.col = width before row+1)
    (nonnegative : 0 ≤ before.indents[row].column)
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (offer : OfferPred before.tokens)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int)) :
    ∃ gram scan, ScannerSurfCorr after scan ∧ GStar SSWhite gram scan ∧
      after.indents = before.indents ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) ∧
      goOut after.tokens.toList [] = goOut before.tokens.toList [] ∧ 0 < after.offset ∧
      (∀ mid, SSLComments gram mid → TBlockIndented (width before row) context entry mid []) ∧
      (∀ mid, SSLComments gram mid → SBlockIndented (width before row) context entry mid) := by
  exact actual_proper_block_leaf_at_or_right context bundle corr top (Nat.le_of_eq column.symm)
    nonnegative next nic offer walk block notDoc amp alias tag literal folded step proper

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
