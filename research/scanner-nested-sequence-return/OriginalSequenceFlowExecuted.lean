import OriginalSequenceFlowOpening
import ImplicitFlowEventBoundary
import RebuiltNestedFixture
import OriginalSequencePush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace OriginalSequenceFlowExecuted
open ImplicitFlowEventBoundary (input seed stage)
open RebuiltNestedFixture (result_default_eq ok_of_toOption)
def start : SurfPos := ⟨input.toList,0⟩
def pair (k : Nat) := (scanNextToken_preprocess (stage k)).toOption.join.getD (seed,'?')
abbrev prep (k : Nat) := (pair k).1
lemma stepsFound : ∀ k : Fin 7,(scanNextToken (stage k.val)).toOption.join.isSome := by native_decide
lemma prepsFound : ∀ k : Fin 3,(scanNextToken_preprocess (stage k.val)).toOption.join.isSome := by native_decide
lemma step (k : Nat) (bound : k<7) : scanNextToken (stage k)=.ok (some (stage (k+1))) :=
  result_default_eq _ (stepsFound ⟨k,bound⟩) seed
lemma walk (k : Nat) (bound : k<3) : scanNextToken_preprocess (stage k)=.ok (some (prep k,(pair k).2)) :=
  result_default_eq _ (prepsFound ⟨k,bound⟩) (seed,'?')
lemma bundleAt (k : Nat) (bound : k≤7) : ScanBundle (stage k) := by
  induction k with
  | zero => exact (scanSeed_depth0 input).2.2.2
  | succ k ih => exact (ih (by omega)).step (step k (by omega))
lemma flags : (pair 0).2='?' ∧ (prep 0).inFlow=false ∧
    isKeyCandidate (if (prep 0).allowDirectives then {prep 0 with allowDirectives:=false,documentEverStarted:=true} else prep 0)=true ∧
    (pair 1).2='-' ∧ (prep 1).inFlow=false ∧ (stage 1).currentIndent≤((prep 1).col:Int) ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prep 1).allowDirectives then {prep 1 with allowDirectives:=false,documentEverStarted:=true} else prep 1) '-').toOption=some (some (stage 2)) ∧
    (pair 2).2='[' ∧ (stage 2).currentIndent<((prep 2).col:Int) ∧
    (scanNextToken_dispatchFlowIndicators
      (if (prep 2).allowDirectives then {prep 2 with allowDirectives:=false,documentEverStarted:=true} else prep 2) '[').toOption=some (some (stage 3)) ∧
    (stage 0).flowLevel=0 ∧ (stage 1).flowLevel=0 ∧ (stage 2).flowLevel=0 ∧
    1≤(stage 3).flowLevel ∧ 1≤(stage 4).flowLevel ∧ 1≤(stage 5).flowLevel ∧ (stage 6).flowLevel=0 := by native_decide
lemma original : ∃ (root : Fin (stage 2).indents.size) (slot : SurfPos),
    root.val=(stage 2).indents.size-1 ∧ OriginalSequencePending start [] [] (stage 2) root slot := by
  obtain ⟨rootChar,rootBlock,key,dashChar,dashBlock,right,dashRaw,_⟩ := flags
  have firstWalk := walk 0 (by decide)
  rw [rootChar] at firstWalk
  have origin := seed_question_trace_origins input firstWalk
    (question_dispatch_of_next firstWalk rootBlock key (step 0 (by decide))) (step 0 (by decide))
  have dashWalk := walk 1 (by decide)
  rw [dashChar] at dashWalk
  exact (origin.actual_dash (bundleAt 1 (by decide)) dashWalk dashBlock (ok_of_toOption dashRaw) right).original_frames_at (bundleAt 2 (by decide))
lemma surface : SDepth0 start (stage 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,z0,z1,z2,_⟩ := flags
  have first := (scanSeed_depth0 input).2.2.1.step (step 0 (by decide)) z0 z1 (bundleAt 0 (by decide))
  exact first.step (step 1 (by decide)) z1 z2 (bundleAt 1 (by decide))
lemma opening : ∃ (root : Fin (stage 3).indents.size) (rootSlot : SurfPos),
    root.val=(stage 2).indents.size-1 ∧ FrozenOriginalSequence start rootSlot [] [] (stage 3) root ∧
    ∃ (slot base : SurfPos) (parent : Fin (stage 3).indents.size),
      parent.val=(stage 3).indents.size-1 ∧ slot.col=width (stage 3) parent+1 ∧
      SeqSlotPair start slot [] (stage 3) parent ∧ SeqTraceRetain start slot [] (stage 3) parent ∧
      ScalarKeyLayout slot base ∧ SSeparate (width (stage 3) parent+1) .flowOut slot base ∧
      FlowAt start base (width (stage 3) parent+1) [] (stage 3) ∧
      (∀ ending,SBlockIndented (width (stage 3) parent) .blockIn slot ending →
        KeyFrames (SeqFill (stage 3) root rootSlot) (sequenceFramePath (stage 3) root) ending) ∧
      (∀ ending future,TBlockIndented (width (stage 3) parent) .blockIn slot ending future →
        TResumeFrames (TraceSeqFill (stage 3) root rootSlot) (sequenceFramePath (stage 3) root) ending future) := by
  obtain ⟨root,rootSlot,index,current⟩ := original
  obtain ⟨_,_,_,_,_,_,_,character,proper,raw,_,_,zero,positive,_⟩ := flags
  have walking := walk 2 (by decide)
  rw [character] at walking
  obtain ⟨returned,same,linked⟩ := current.actual_flow_source surface (bundleAt 2 (by decide)) zero walking (ok_of_toOption raw) (step 2 (by decide)) positive proper
  exact ⟨returned,rootSlot,same.trans index,by simpa only [List.append_nil,List.nil_append] using linked⟩
lemma path : FlowClosePath (stage 3) (stage 6) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p4,p5,zero⟩ := flags
  exact .step (step 3 (by decide)) p4 (.step (step 4 (by decide)) p5 (.close (step 5 (by decide)) zero))
lemma closed : ∃ (root : Fin (stage 6).indents.size) (rootSlot base : SurfPos),
    root.val=(stage 2).indents.size-1 ∧ FrozenOriginalSequence start rootSlot [] [] (stage 6) root ∧
    Depth0 start (stage 6) ∧ ClosedFlowAt base [] (stage 6) ∧
    goOut (stage 6).tokens.toList []=([.defineAnchor "a"],[]) := by
  obtain ⟨root,rootSlot,index,frozen,slot,base,parent,_,_,_,_,_,_,aligned,_,_⟩ := opening
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,p3,p4,p5,zero⟩ := flags
  obtain ⟨returned,same,retained⟩ := frozen.flow_path p3 aligned.motion.noDirectives path
  have middle := (aligned.step (step 3 (by decide)) p3).1 p4
  have last := (middle.step (step 4 (by decide)) p4).1 p5
  obtain ⟨depth,content⟩ := (last.step (step 5 (by decide)) p5).2 zero
  exact ⟨returned,rootSlot,base,same.trans index,retained,depth,content,ImplicitFlowEventBoundary.observed.1⟩
end OriginalSequenceFlowExecuted
