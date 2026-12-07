import ActualImplicitScalarColon
import OriginalSequenceCompleted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.TabIndentBridge
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CursorSpan
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual separation before a potential implicit key. Tabs are not yet
refused here:only the later actual colon commits a mapping entry. -/
def ScalarKeyLayout (slot first : SurfPos) : Prop :=
  GStar SSWhite slot first ∨ ∃ line, SSLComments slot line ∧ line.col=0 ∧ GStar SSWhite line first

lemma actual_scalar_key_layout {before prep : ScannerState} {slot first : SurfPos} {ch : Char}
    (corr : ScannerSurfCorr before slot) (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (prepared : ScannerSurfCorr prep first) :
    ScalarKeyLayout slot first := by
  obtain ⟨line,whiteEnd,actual,split,white,_,atActual,stopped,_⟩ :=
    preprocess_some_ssl_comments_landing before slot prep ch corr walk (.nil _) (fun _ _ => next.gate)
  have same : actual=first := ScannerSurfCorr_unique atActual prepared
  subst actual
  have whiteSame : whiteEnd=first := by
    rcases stopped with equal | eof
    · exact equal.symm
    · rw [preprocess_some_peek walk] at eof
      cases eof
  subst whiteEnd
  rcases split with landed | inline
  · exact Or.inr ⟨line,landed.1,landed.2.1,white⟩
  · exact Or.inl (inline.1 ▸ white)

/-- SAME original root with BOTH alternatives:the actual completed scalar
item,and the original OPEN item hole if a real ':' makes it a map key.
The saved reading and hole's slot/current actual row stay linked together. -/
structure OriginalSequenceImplicitRead (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  completed : OriginalSequenceCompleted start prior events sc root rootSlot
  focus : ∃ (slot first : SurfPos) (parent : Fin sc.indents.size),
    parent.val=sc.indents.size-1 ∧ slot.col=width sc parent+1 ∧ width sc parent<first.col ∧
    SavedScalarRead sc first ∧ SeqSlotPair start slot (prior++events) sc parent ∧
    SeqTraceRetain start slot (prior++events) sc parent ∧ ScalarKeyLayout slot first ∧
    slot.chars <:+ sc.input.toList ∧
    (∀ ending, SBlockIndented (width sc parent) .blockIn slot ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) ending) ∧
    (∀ ending actual, TBlockIndented (width sc parent) .blockIn slot ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) ending (events++actual))

/-- Actual fresh proper plain/quoted reading preserves original ownership
AND its open item/key alternative. No after source/route,key,no-break or
mapping opening is a caller premise. Freshness is a BEFORE projection. -/
lemma OriginalSequencePending.actual_implicit_read {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (raw : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int))
    (live : prep.simpleKey.possible=true) (fresh : prep.simpleKey.pos=prep.currentPos) :
    ∃ returned : Fin after.indents.size, returned.val=root.val ∧
      OriginalSequenceImplicitRead start prior events after returned rootSlot := by
  obtain ⟨slot,parent,top,column,corr,source,retained⟩ := current.original_source bundle
  obtain ⟨first,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep ch walk
  have currentIndent : before.currentIndent=before.indents[parent].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using last
  have nonnegative := source.surface.nonnegative
  have positive : 0<prep.col := by rw [currentIndent] at proper; omega
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have notDoc : active.col=0 → atDocumentBoundary active=false := by
    have actualCol : active.col=prep.col := by dsimp [active]; split <;> rfl
    intro zero
    omega
  have activeBlock : active.inFlow=false := by dsimp [active]; split <;> exact block
  have peek : active.peek?=some ch := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  have activeLive : active.simpleKey.possible=true := by dsimp [active]; split <;> exact live
  have activeFresh : active.simpleKey.pos=active.currentPos := by dsimp [active]; split <;> exact fresh
  have key := actual_saved_scalar_read (corr_of_allowDirectives_update prepared) peek activeBlock notDoc
    amp alias tag literal folded raw activeLive activeFresh
  obtain ⟨returned,same,completed⟩ := current.actual_leaf bundle walk block notDoc amp alias tag literal folded raw proper
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  have activeRows : active.indents=prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys=prep.pendingKeys := by dsimp [active]; split <;> rfl
  have rows : after.indents=before.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents raw).trans (activeRows.trans prepRows)
  let actualParent : Fin after.indents.size := ⟨parent.val,by rw [rows]; exact parent.isLt⟩
  have parentRow : after.indents[actualParent]=before.indents[parent] := by simp only [rows]; rfl
  have parentWidths : width after actualParent=width before parent := by simp only [width,parentRow]
  have rootFound : after.indents[returned.val]?=some before.indents[root] := by
    rw [same,rows]
    exact Array.getElem?_eq_getElem root.isLt
  rw [Array.getElem?_eq_getElem returned.isLt] at rootFound
  have rootRow : after.indents[returned]=before.indents[root] := Option.some.inj rootFound
  have rootWidths : width after returned=width before root := by simp only [width,rootRow]
  have topAfter : actualParent.val=after.indents.size-1 := by change parent.val=after.indents.size-1; simpa only [rows] using top
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have actual := (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member
    have atPrep : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using actual
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem atPrep
  obtain ⟨routeSlot,routeParent,_,_,_,routeTop,_,routeCorr,_,_,_,surface,trace⟩ := current.route
  have sameSlot : routeSlot=slot := ScannerSurfCorr_unique routeCorr corr
  have sameParent : routeParent=parent := Fin.ext (routeTop.trans top.symm)
  subst routeSlot
  subst routeParent
  have path := sequenceFramePath_reindex rows same rootRow
  have surfaceTarget : SeqFill after returned rootSlot=SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot=TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidths]
  have moved := (scalar_dispatch_key_motion amp alias tag literal folded raw).1
  have activeInput : active.input=prep.input := by dsimp [active]; split <;> rfl
  have input : after.input=before.input := moved.1.symm.trans (activeInput.trans (preprocess_input walk))
  refine ⟨returned,same,completed,slot,first,actualParent,topAfter,?_,?_,key,
    source.reindex parentRow (fun c member _ => cover c member),retained.reindex parentRow (fun c member _ => cover c member),
    actual_scalar_key_layout corr current.next walk prepared,?_,?_,?_⟩
  · rw [parentWidths]
    exact column
  · have actualCol := prepared.col_eq
    rw [parentWidths]
    unfold width
    omega
  · rw [input]
    exact corr_chars_suffix corr
  · intro ending body
    rw [surfaceTarget,path]
    exact surface ending (parentWidths ▸ body)
  · intro ending actual body
    rw [traceTarget,path]
    exact trace ending actual (parentWidths ▸ body)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
