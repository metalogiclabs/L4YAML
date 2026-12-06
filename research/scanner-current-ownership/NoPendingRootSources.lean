module
public import RootQuestionMappingSources
public import MapQuestionFrame
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.EntryBoundaryLayout

/-- Joint S/T source data for the real root question, with one shared
    source position and an actual current top-row selector. -/
abbrev RootQuestionProduced (start : SurfPos) (sc : ScannerState) : Prop :=
  MapQuestionFrame start sc ∧ MappingSources start sc ∧
    ∃ (question slot : SurfPos) (child : Fin sc.indents.size),
      child.val = sc.indents.size-1 ∧ question.col = width sc child ∧
      GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
      MapSource start question sc child ∧ ParentSlot start slot sc child ∧
      (∀ e events, TCompactMap (width sc child) question e events → TLYamlStream start e events) ∧
      TMapPrefix (width sc child) question question [] ∧
      ∃ block, DocBridge.TSLYamlStream start sc block [] [] [] ∧
        StreamBridge.TPendingNode start sc false block slot [] [] []

lemma question_frame_kind {start : SurfPos} {sc : ScannerState} {level : Fin sc.indents.size}
    (frame : MapQuestionFrame start sc) (top : level.val = sc.indents.size-1) :
    sc.indents[level].isSequence = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,mapping,_⟩ := frame
  have back : sc.indents.back? = some sc.indents[level] := by
    rw [Array.back?_eq_getElem?]
    exact (congrArg (fun i => sc.indents[i]?) top.symm).trans (Array.getElem?_eq_getElem level.isLt)
  rw [back] at mapping
  exact Option.some.inj mapping

lemma question_frame_mark {start : SurfPos} {sc : ScannerState} {level : Fin sc.indents.size}
    (frame : MapQuestionFrame start sc) (top : level.val = sc.indents.size-1) :
    width sc level ∈ L4YAML.Proofs.RegisterWitness.markedCols sc := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,present,_,marked,_⟩ := frame
  cases line : sc.explicitKeyLine with
  | none => simp [line] at present
  | some l =>
    have current : sc.pendingKeys[level.val]? = some (some l) := by
      exact (congrArg (fun i => sc.pendingKeys[i]?) top).trans (by simpa only [line] using marked)
    have column : sc.indentColumns[level.val]? = some sc.indents[level].column := by
      rw [L4YAML.Proofs.PendingKeySound.indentColumns_getElem?,Array.getElem?_eq_getElem level.isLt]
      rfl
    exact L4YAML.Proofs.RegisterWitness.markedCols_mem.mpr
      ⟨level.val,l,sc.indents[level].column,current,column,rfl⟩

lemma question_frame_depth0 {start : SurfPos} {sc : ScannerState}
    (frame : MapQuestionFrame start sc) : StreamBridge.TDepth0 start sc := by
  obtain ⟨_,_,slot,block,closed,openEvents,_,_,_,_,_,_,_,_,_,corr,_,_,_,state,pending⟩ := frame
  exact ⟨false,block,slot,closed,openEvents,[],state,pending,corr,nofun⟩

/-- The existing virgin/no-pending negative-top fact and real cursor/base
    invariants force the stack to be exactly its sentinel. -/
lemma root_indents_of_negative {sc : ScannerState} {position : SurfPos}
    (corr : ScannerSurfCorr sc position) (negative : sc.currentIndent < 0)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase sc) :
    sc.indents = #[{column := -1,isSequence := false}] := by
  have positive := base.size_pos
  have one : sc.indents.size = 1 := by
    by_cases large : 1 < sc.indents.size
    · have bounded : sc.indents.size-1 < sc.indents.size := by omega
      have column := corr.indent_cols_nonneg (sc.indents.size-1) bounded (by omega)
      have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
      omega
    · omega
  apply Array.ext
  · simpa using one
  · intro i hi _
    have index : i = 0 := by omega
    subst i
    have actual := base
    rw [L4YAML.Proofs.IndentStackBase.SentinelBase,Array.getElem?_eq_getElem hi] at actual
    simpa using Option.some.inj actual

lemma root_pending_of_slots {sc : ScannerState}
    (indents : sc.indents = #[{column := -1,isSequence := false}])
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk sc) : sc.pendingKeys = #[none] := by
  have one : sc.pendingKeys.size = 1 := by rw [slots.1,indents]; rfl
  have bounded : 0 < sc.pendingKeys.size := by omega
  have none : sc.pendingKeys[0] = none := by
    cases key : sc.pendingKeys[0] with
    | none => rfl
    | some line =>
      have marked : sc.pendingKeys[0]? = some (some line) := by
        rw [Array.getElem?_eq_getElem bounded,key]
      obtain ⟨column,atColumn,nonnegative⟩ := slots.2 0 line marked
      simp [ScannerState.indentColumns,indents] at atColumn
      omega
  apply Array.ext
  · simpa using one
  · intro i hi _
    have index : i = 0 := by omega
    subst i
    simpa using none

lemma preprocess_root_indents {before after : ScannerState} {c : Char}
    (step : scanNextToken_preprocess before = .ok (some (after,c)))
    (size : before.indents.size ≤ 1) : after.indents = before.indents := by
  obtain ⟨u,skipped,skip,final,cases⟩ := preprocess_save_elim step
  have prior := skipToContent_preserves_indents before skipped skip
  have same : u.indents = before.indents := by
    rcases cases with rfl | rfl
    · exact prior
    · have identity : unwindIndents skipped skipped.col = skipped :=
        unwindIndents_of_size_le_one (by rw [prior]; exact size)
      change (unwindIndents skipped skipped.col).indents = before.indents
      rw [identity]; exact prior
  rw [final,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
  exact same

/-- Produce the actual bare prefix and space indentation from a successful
    no-pending question walk. Tabs are refuted by the real block dispatch,
    rather than excluded by a new caller premise. -/
lemma root_prefix_of_preprocess {start position : SurfPos} {sc prep after : ScannerState}
    (corr : ScannerSurfCorr sc position) (zero : position.col = 0)
    (prefixes : GStar SLDocumentPrefix start position)
    (step : scanNextToken_preprocess sc = .ok (some (prep,'?')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) :
    ∃ land question, GStar SLDocumentPrefix start land ∧ land.col = 0 ∧
      SIndent prep.col land question ∧ ScannerSurfCorr prep question := by
  obtain ⟨land,whites,question,comments,landZero,white,_,atQuestion,ending⟩ :=
    preprocess_some_ssl_comments_col0 sc position prep '?' corr zero step
  have same : question = whites := ending.resolve_right (by rw [preprocess_some_peek step]; simp)
  subst question
  rcases gstar_white_sIndent_or_tab white with ⟨n,indent⟩ | tab
  · have col := SIndent_col indent
    have width : n = prep.col := by have := atQuestion.col_eq; omega
    subst n
    exact ⟨land,whites,ssl_comments_extend_prefixes prefixes zero comments,landZero,indent,atQuestion⟩
  · exact (tab_refutes_dispatch block corr (SurfaceSpan.sslComments_suffix comments) landZero
      atQuestion white tab step dispatch).elim

/-- The no-pending root branch produces its post-walk source inputs from
    actual execution and existing park facts. No post-prefix, indentation,
    singleton stack, new source or output trace premise is supplied. -/
lemma noPending_question_sources {start position : SurfPos} {sc prep after : ScannerState}
    (state : DocBridge.TSLYamlStream start sc position [] [] [])
    (corr : ScannerSurfCorr sc position) (zero : position.col = 0)
    (prefixes : GStar SLDocumentPrefix start position)
    (negative : sc.currentIndent < 0) (block : sc.inFlow = false)
    (bundle : StreamBridge.ScanBundle sc)
    (step : scanNextToken_preprocess sc = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) :
    RootQuestionProduced start after := by
  have beforeIndents := root_indents_of_negative corr negative bundle.base
  have beforeSize : sc.indents.size ≤ 1 := by rw [beforeIndents]; simp
  have prepIndents : prep.indents = #[{column := -1,isSequence := false}] :=
    (preprocess_root_indents step beforeSize).trans beforeIndents
  have prepSound := L4YAML.Proofs.PendingKeySound.preprocess_sound step bundle.sound bundle.mono
  have prepMarks := root_pending_of_slots prepIndents prepSound.slots
  have flow := preprocess_preserves_flowLevel sc prep '?' step
  have prepBlock : prep.inFlow = false := by
    simpa only [ScannerState.inFlow,flow] using block
  obtain ⟨land,question,prefixAtLand,landZero,indent,atQuestion⟩ :=
    root_prefix_of_preprocess corr zero prefixes step prepBlock dispatch
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeIndents : active.indents = #[{column := -1,isSequence := false}] := by
    dsimp [active]; split <;> exact prepIndents
  have activeMarks : active.pendingKeys = #[none] := by
    dsimp [active]; split <;> exact prepMarks
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact prepBlock
  have activeCorr : ScannerSurfCorr active question := corr_of_allowDirectives_update atQuestion
  have activePeek : active.peek? = some '?' := by
    have actual := preprocess_some_peek step
    dsimp [active]; split <;> exact actual
  have current : active.currentIndent = -1 := by simp [ScannerState.currentIndent,activeIndents]
  have push : active.currentIndent < (active.col : Int) := by omega
  have raw := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size activeBlock raw push
  have activeSize : active.indents.size = 1 := by rw [activeIndents]; rfl
  have childBound : 1 < after.indents.size := by omega
  let child : Fin after.indents.size := ⟨1,childBound⟩
  obtain ⟨family,slot,token,atSlot,smap,parent⟩ := root_question_sources activeIndents activeMarks
    activeCorr activePeek activeBlock dispatch landZero prefixAtLand
    (by simpa only [activeCol] using indent) (show child.val = 1 from rfl)
  have actualRow : after.indents[child] = {column := (active.col : Int),isSequence := false} := by
    have found : after.indents[1]? = some {column := (active.col : Int),isSequence := false} := by
      rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents activeBlock raw]
      unfold pushMappingIndent
      simp [push,ScannerState.emit,activeIndents]
    rw [Array.getElem?_eq_getElem childBound] at found
    exact Option.some.inj found
  have widthEq : width after child = prep.col := by simp only [width,actualRow,Int.toNat_natCast,activeCol]
  have original : ∀ e events, TCompactMap prep.col question e events → TLYamlStream start e events := by
    intro e events body
    have node : TBlockNode 0 .blockIn land e events := compactMap_to_blockNode (by omega)
      (sslComments_refl_of_col0 landZero) indent body
    simpa using TLYamlStream.single start land e e events [] prefixAtLand
      (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ node))) (TStar.nil _)
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeState : DocBridge.TSLYamlStream start active position [] [] [] :=
    ⟨state.stream,by rw [activeTokens,StreamBridge.preprocess_goOut step]; exact state.events⟩
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by
    dsimp [active]; split <;> exact prepSound.slots
  have activeBase : L4YAML.Proofs.IndentStackBase.SentinelBase active := by
    simp [L4YAML.Proofs.IndentStackBase.SentinelBase,activeIndents]
  have floor := indicator_floor_question_at_col atQuestion.col_eq atQuestion activeBlock step dispatch
  have next := dispatchBlock_question_next activeBlock activePeek dispatch
  have frame : MapQuestionFrame start after :=
    mapQuestionFrame_of_step activeState activeCorr activePeek activeBlock activeSlots activeBase
      (by omega) dispatch (prior := []) (past := [])
      (fun e events body => by simpa only [List.nil_append] using original e events (atQuestion.col_eq ▸ body))
      (TStar.nil question) rfl (by simpa only [atQuestion.col_eq] using floor) next
  obtain ⟨traceSlot,_,traceCorr,traceState,tracePending⟩ :=
    question_step_from_history activeState activeCorr activePeek dispatch
      (prior := []) (past := [])
      (fun e events body => by simpa only [List.nil_append] using original e events (atQuestion.col_eq ▸ body))
      (TStar.nil question) rfl (by simpa only [atQuestion.col_eq] using floor) next
  have sameSlot : traceSlot = slot := ScannerSurfCorr_unique traceCorr atSlot
  subst traceSlot
  exact ⟨frame,family,question,slot,child,(by dsimp [child]; omega),atQuestion.col_eq.trans widthEq.symm,
    token,atSlot,smap,parent,
    (fun e events body => original e events (widthEq ▸ body)),TStar.nil _,position,traceState,tracePending⟩

/-- Every actual first-question walk from scanSeed supplies the root phase
    itself, including BOM/document-prefix syntax and exact scanner facts.
    There is no caller source/prefix/indentation/owner premise. -/
lemma seed_question_sources (input : String) {prep after : ScannerState}
    (step : scanNextToken_preprocess (StreamBridge.scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) : RootQuestionProduced ⟨input.toList,0⟩ after := by
  obtain ⟨position,_,corr,zero,prefixes⟩ := initial_stream_and_prefix input
  have indents : (StreamBridge.scanSeed input).indents = #[{column := -1,isSequence := false}] := by
    unfold StreamBridge.scanSeed
    split
    · rw [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents]; rfl
    · rfl
  have negative : (StreamBridge.scanSeed input).currentIndent < 0 := by
    simp [ScannerState.currentIndent,indents]
  have onlyStart : ∀ t ∈ (StreamBridge.scanSeed input).tokens.toList, t.val = .streamStart := by
    unfold StreamBridge.scanSeed
    split
    · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]
      simp [ScannerState.emit,ScannerState.mk']
    · simp [ScannerState.emit,ScannerState.mk']
  have prefixStream : TLYamlStream ⟨input.toList,0⟩ position [] := by
    simpa using TLYamlStream.single ⟨input.toList,0⟩ position position position [] []
      prefixes (.none _) (.nil _)
  have state : DocBridge.TSLYamlStream ⟨input.toList,0⟩ (StreamBridge.scanSeed input) position [] [] [] :=
    ⟨prefixStream,(DocBridge.TSLYamlStream.seed input.toList (StreamBridge.scanSeed input) onlyStart).events⟩
  have seeded := StreamBridge.scanSeed_depth0 input
  have block : (StreamBridge.scanSeed input).inFlow = false := by
    simp [ScannerState.inFlow,seeded.1]
  exact noPending_question_sources state corr zero prefixes negative block seeded.2.2.2 step dispatch

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
