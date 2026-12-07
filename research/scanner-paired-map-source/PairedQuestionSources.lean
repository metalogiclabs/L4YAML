import RootSourcePairs
import ParentSourcePairs
import PrefixedQuestionSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A current question phase: the existing traced park, all paired map
    sources, and the scanner facts the next real transition consumes.
    There is no copied phase register, old state or independent stack. -/
structure QuestionSourcePairs (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  produced : PrefixedQuestionProduced start prior sc
  sources : MappingSourcePairs start sc
  next : NextIsSep sc
  offer : OfferPred sc.tokens
  nic : sc.needIndentCheck = false

lemma QuestionSourcePairs.parent {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : QuestionSourcePairs start prior sc) :
    ∃ (question slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
      GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
      MapSourcePair start question prior sc level ∧ ParentSlotPair start slot prior sc level := by
  obtain ⟨frame,_,question,slot,level,top,col,token,corr,surface,_,trace,history,_⟩ := phase.produced
  have source : MapSourcePair start question prior sc level := ⟨surface,trace⟩
  have mapping := question_frame_kind frame top
  have parent := source.question_parent_pair mapping (GStar.nil _) history token
  exact ⟨question,slot,level,top,col,token,corr,source,by simpa only [List.append_nil] using parent⟩

/-- A real pushed question creates its own S/T map source from the SAME
    paired active parent and preserves every existing map pair. It also
    produces the current trace park. After sources/trace are not premises.
    Universal active-parent/opening production remains a B phase. -/
lemma paired_question_push {start slot question blockPos : SurfPos} {prior closed opened : List Event}
    {before after : ScannerState} {oldParent : Fin before.indents.size}
    {parent child : Fin after.indents.size}
    (sources : MappingSourcePairs start before)
    (original : ParentSlotPair start slot prior before oldParent)
    (state : DocBridge.TSLYamlStream start before blockPos closed opened [])
    (coupled : closed ++ opened = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (nic : before.needIndentCheck = false)
    (push : before.currentIndent < (before.col : Int))
    (sameParent : parent.val = oldParent.val) (newChild : child.val = before.indents.size)
    (adjacent : child.val = parent.val+1)
    (opening : MapOpening after parent child slot question) :
    QuestionSourcePairs start prior after := by
  have step := dispatchBlock_question_scanKey dispatch
  have afterMono := L4YAML.Proofs.IndentStackMono.scanKey_mono block step mono base
  have lower := row_le_top mono base oldParent
  have positive := original.surface.nonnegative
  have proper : width before oldParent < before.col := by unfold width; omega
  have source := MapSourcePair.of_parent
    (original.scanKey block step slots base (Int.le_of_lt push) sameParent proper)
    opening afterMono adjacent
  have size := scanKey_push_size block step push
  have row : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? = some {column := (before.col : Int),isSequence := false} := by
      rw [newChild,L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
      unfold pushMappingIndent
      simp [push,ScannerState.emit]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have kind : after.indents[child].isSequence = false := by rw [row]
  have widths : width after child = question.col := by
    simp only [width,row,Int.toNat_natCast]
    exact corr.col_eq.symm
  have family : MappingSourcePairs start after := by
    intro level nonnegative mapping
    by_cases old : level.val < before.indents.size
    · exact sources.scanKey_old block step slots base mono (Int.le_of_lt push) level old nonnegative mapping
    · have same : level = child := Fin.ext (by have := level.isLt; omega)
      subst level
      exact ⟨question,prior,source⟩
  obtain ⟨value,token,afterCorr⟩ := dispatchBlockKey_full_prod before question corr peek dispatch
  have parentSource := source.surface.question kind (GStar.nil _) token
  have context : ∀ e events, TCompactMap question.col question e events →
      TLYamlStream start e (prior ++ events) :=
    fun e events body => source.trace e events (widths.symm ▸ body)
  have floor : IndentFloor after (question.col+1) := by
    refine ⟨(scanKey_needIndentCheck block step).trans nic,?_⟩
    have bound := scanKey_col_le_currentIndent block step
    have column := corr.col_eq
    unfold minContentIndentOf
    omega
  have next := dispatchBlock_question_next block peek dispatch
  have frame := mapQuestionFrame_of_step state corr peek block slots base (Int.le_of_lt push)
    dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain ⟨traceValue,_,traceCorr,traceState,tracePending⟩ := question_step_from_history
    state corr peek dispatch context (TStar.nil question) (by simpa using coupled) floor next
  have same : traceValue = value := ScannerSurfCorr_unique traceCorr afterCorr
  subst traceValue
  exact ⟨⟨frame,family.surface,question,value,child,(by omega),widths.symm,token,afterCorr,
    source.surface,parentSource,source.trace,TStar.nil _,blockPos,closed,opened,traceState,tracePending,coupled⟩,
    family,next,scanKey_offerPred step,(scanKey_needIndentCheck block step).trans nic⟩

/-- The first actual question produces the complete current paired phase,
    not just existential sources detached from the live trace park. -/
lemma seed_question_phase (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) : QuestionSourcePairs ⟨input.toList,0⟩ [] after := by
  obtain ⟨root,sources⟩ := seed_question_produces_pairs input walk dispatch
  obtain ⟨frame,family,question,value,child,top,col,token,corr,surface,parent,trace,history,
    blockPos,state,pending⟩ := root
  have produced : PrefixedQuestionProduced ⟨input.toList,0⟩ [] after := by
    refine ⟨frame,family,question,value,child,top,col,token,corr,surface,parent,?_,history,
      blockPos,[],[],state,pending,rfl⟩
    intro e events body
    simpa only [List.nil_append] using trace e events body
  have prepZero : prep.flowLevel = 0 :=
    (preprocess_preserves_flowLevel (scanSeed input) prep '?' walk).trans (scanSeed_depth0 input).1
  have prepBlock : prep.inFlow = false := by unfold ScannerState.inFlow; rw [prepZero]; rfl
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact prepBlock
  have activePeek : active.peek? = some '?' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have prepNic := preprocess_nic_false_of_noflow (scanSeed input) prep '?' walk prepBlock
  have activeNic : active.needIndentCheck = false := by dsimp [active]; split <;> exact prepNic
  have step : scanKey active = .ok after := dispatchBlock_question_scanKey dispatch
  exact ⟨produced,sources,dispatchBlock_question_next activeBlock activePeek dispatch,
    scanKey_offerPred step,(scanKey_needIndentCheck activeBlock step).trans activeNic⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
