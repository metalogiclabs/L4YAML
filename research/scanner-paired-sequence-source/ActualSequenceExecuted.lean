import SequenceLeafSource
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace ActualSequenceExecuted
open RebuiltNestedFixture (result_default_eq)
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
def input (landed : Bool) : String := if landed then "?\n- a\n: b\n" else "? - a\n: b\n"
def start (landed : Bool) : SurfPos := ⟨(input landed).toList,0⟩
def seed (landed : Bool) := scanSeed (input landed)
lemma firstFound (b : Bool) : (scanNextToken_preprocess (seed b)).toOption.join.isSome := by cases b <;> native_decide
def first (b : Bool) := (scanNextToken_preprocess (seed b)).toOption.join.getD (seed b,'?')
lemma firstChar (b : Bool) : (first b).2 = '?' := by cases b <;> native_decide
lemma firstWalk (b : Bool) : scanNextToken_preprocess (seed b) = .ok (some ((first b).1,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (seed b)) (firstFound b) (seed b,'?')
  change scanNextToken_preprocess (seed b) = .ok (some ((first b).1,(first b).2)) at h
  rwa [firstChar] at h
lemma rootFound (b : Bool) : (scanNextToken (seed b)).toOption.join.isSome := by cases b <;> native_decide
def root (b : Bool) := (scanNextToken (seed b)).toOption.join.getD (seed b)
lemma rootStep (b : Bool) : scanNextToken (seed b) = .ok (some (root b)) := result_default_eq _ (rootFound b) (seed b)
lemma rootFlags (b : Bool) : (first b).1.inFlow = false ∧ isKeyCandidate
    (if (first b).1.allowDirectives then {(first b).1 with allowDirectives := false,documentEverStarted := true} else (first b).1) = true := by
  cases b <;> native_decide
lemma rootRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (first b).1.allowDirectives then {(first b).1 with allowDirectives := false,documentEverStarted := true} else (first b).1)
    '?' = .ok (some (root b)) := question_dispatch_of_next (firstWalk b) (rootFlags b).1 (rootFlags b).2 (rootStep b)
lemma rootPhase (b : Bool) : QuestionSourcePairs (start b) [] (root b) := seed_question_phase (input b) (firstWalk b) (rootRaw b)
lemma prepFound (b : Bool) : (scanNextToken_preprocess (root b)).toOption.join.isSome := by cases b <;> native_decide
def prepPair (b : Bool) := (scanNextToken_preprocess (root b)).toOption.join.getD (seed b,'-')
abbrev prep (b : Bool) := (prepPair b).1
lemma prepChar (b : Bool) : (prepPair b).2 = '-' := by cases b <;> native_decide
lemma walk (b : Bool) : scanNextToken_preprocess (root b) = .ok (some (prep b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (root b)) (prepFound b) (seed b,'-')
  change scanNextToken_preprocess (root b) = .ok (some (prep b,(prepPair b).2)) at h
  rwa [prepChar] at h
lemma dashFound (b : Bool) : (scanNextToken (root b)).toOption.join.isSome := by cases b <;> native_decide
def dash (b : Bool) := (scanNextToken (root b)).toOption.join.getD (seed b)
lemma dashStep (b : Bool) : scanNextToken (root b) = .ok (some (dash b)) := result_default_eq _ (dashFound b) (seed b)
lemma dashRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (prep b).allowDirectives then {prep b with allowDirectives := false,documentEverStarted := true} else prep b)
    '-' = .ok (some (dash b)) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases b <;> native_decide
lemma block (b : Bool) : (prep b).inFlow = false := by cases b <;> native_decide
lemma right (b : Bool) : (root b).currentIndent ≤ ((prep b).col : Int) := by cases b <;> native_decide
lemma produced (b : Bool) : QuestionSequenceProduced (start b) [] (dash b) :=
  (rootPhase b).actual_dash ((scanSeed_depth0 (input b)).2.2.2.step (rootStep b)) (walk b) (block b) (dashRaw b) (right b)
lemma marked (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (dash b) = [0] := by cases b <;> native_decide
lemma accepted (b : Bool) : (L4YAML.Scanner.scan (input b)).isOk = true := by cases b <;> native_decide
lemma sizes (b : Bool) : (dash b).indents.size = if b then 2 else 3 := by cases b <;> native_decide
def child (b : Bool) : Fin (dash b).indents.size := ⟨if b then 1 else 2,by cases b <;> simp [sizes]⟩
lemma childTop (b : Bool) : (child b).val = (dash b).indents.size-1 := by cases b <;> simp [child,sizes]
def slotAt (b : Bool) : SurfPos := ⟨[' ','a','\n',':',' ','b','\n'],if b then 1 else 3⟩
lemma slotCursor (b : Bool) : TracePrefixRuntimeFixture.cursor (dash b) = slotAt b := by cases b <;> native_decide
lemma original (b : Bool) : SeqSlotPair (start b) (slotAt b) [] (dash b) (child b) := by
  obtain ⟨slot,level,_,_,_,top,_,source,corr,_⟩ := (produced b).active
  have rowEq : level = child b := Fin.ext (top.trans (childTop b).symm)
  have slotEq : slot = slotAt b := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans (slotCursor b)
  exact slotEq ▸ rowEq ▸ source
lemma rowRole (b : Bool) : ((dash b).indents[if b then 1 else 2]?).map (fun row => row.isSequence) = some (!b) := by
  cases b <;> native_decide
lemma mappingRole (b : Bool) : (dash b).indents[child b].isSequence = !b := by
  have observed := rowRole b
  change ((dash b).indents[(child b).val]?).map (fun row => row.isSequence) = some (!b) at observed
  rw [Array.getElem?_eq_getElem (child b).isLt] at observed
  exact Option.some.inj observed
lemma strictPendingBlock (b : Bool) : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (dash b),
    ∀ mid, SBlockIndented (width (dash b) (child b)) .blockIn (slotAt b) mid →
      ∀ ending, SCompactSeqTail (width (dash b) (child b)) mid ending → ExplValueLine (start b) column ending := by
  have bundle := ((scanSeed_depth0 (input b)).2.2.2.step (rootStep b)).step (dashStep b)
  exact (original b).pending_block_pack (marked_le_top_row bundle.mono (childTop b))

lemma valueFound (b : Bool) : (scanNextToken_preprocess (dash b)).toOption.join.isSome := by cases b <;> native_decide
def valuePair (b : Bool) := (scanNextToken_preprocess (dash b)).toOption.join.getD (seed b,'a')
abbrev valuePrep (b : Bool) := (valuePair b).1
lemma valueChar (b : Bool) : (valuePair b).2 = 'a' := by cases b <;> native_decide
lemma valueWalk (b : Bool) : scanNextToken_preprocess (dash b) = .ok (some (valuePrep b,'a')) := by
  have h := result_default_eq (scanNextToken_preprocess (dash b)) (valueFound b) (seed b,'a')
  change scanNextToken_preprocess (dash b) = .ok (some (valuePrep b,(valuePair b).2)) at h
  rwa [valueChar] at h
lemma contentFound (b : Bool) : (scanNextToken (dash b)).toOption.join.isSome := by cases b <;> native_decide
def content (b : Bool) := (scanNextToken (dash b)).toOption.join.getD (seed b)
lemma contentStep (b : Bool) : scanNextToken (dash b) = .ok (some (content b)) := result_default_eq _ (contentFound b) (seed b)
lemma valueRaw (b : Bool) : scanNextToken_dispatchContent (valuePrep b) 'a' = .ok (content b) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases b <;> native_decide
lemma leafFlags (b : Bool) : (valuePrep b).inFlow = false ∧ (valuePrep b).allowDirectives = false ∧
    (dash b).currentIndent < ((valuePrep b).col : Int) ∧
    ((valuePrep b).col = 0 → atDocumentBoundary (valuePrep b) = false) := by cases b <;> native_decide
lemma completed (b : Bool) : CompletedSequenceProduced (start b) [] (content b) := by
  have bundle := ((scanSeed_depth0 (input b)).2.2.2.step (rootStep b)).step (dashStep b)
  apply (produced b).actual_leaf_live bundle (valueWalk b) (leafFlags b).1
  · simpa only [(leafFlags b).2.1,Bool.false_eq_true,↓reduceIte] using (leafFlags b).2.2.2
  · decide
  · decide
  · decide
  · decide
  · decide
  · simpa only [(leafFlags b).2.1,Bool.false_eq_true,↓reduceIte] using valueRaw b
  · exact (leafFlags b).2.2.1
lemma valueMarked (b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (content b) = [0] := by cases b <;> native_decide
lemma strictPendingContent (b : Bool) : ∃ (level : Fin (content b).indents.size) (gram scan : SurfPos),
    ScannerSurfCorr (content b) scan ∧ GStar SSWhite gram scan ∧
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (content b),
      ∀ mid, SSLComments gram mid → ∀ ending, SCompactSeqTail (width (content b) level) mid ending →
        ExplValueLine (start b) column ending) ∧
    (∀ mid, SSLComments gram mid → ∀ ending events,
      TCompactSeqTail (width (content b) level) mid ending events → TLYamlStream (start b) ending events) := by
  obtain ⟨slot,level,_,gram,scan,_,_,top,source,corr,whites,itemS,itemT,_⟩ := (completed b).active
  have bundle := (((scanSeed_depth0 (input b)).2.2.2.step (rootStep b)).step (dashStep b)).step (contentStep b)
  have packet := source.pending_content_pack (marked_le_top_row bundle.mono top) itemS
  refine ⟨level,gram,scan,corr,whites,packet,?_⟩
  intro mid comments ending events tail
  have fill : TraceSeqFill (content b) level slot ending events :=
    ⟨mid,[],events,itemT mid comments,tail,by simp⟩
  simpa only [List.nil_append] using source.trace ending events fill
/-- One connected receipt includes real seed/question/dash/item steps,
    nonempty owner domains, both exact S return packets and the T tail. -/
lemma connected (b : Bool) : ∃ (level : Fin (content b).indents.size) (gram scan : SurfPos),
    scanNextToken (seed b) = .ok (some (root b)) ∧
    scanNextToken (root b) = .ok (some (dash b)) ∧
    scanNextToken (dash b) = .ok (some (content b)) ∧
    QuestionSequenceProduced (start b) [] (dash b) ∧ CompletedSequenceProduced (start b) [] (content b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (dash b) = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (content b) = [0] ∧
    (dash b).indents[child b].isSequence = !b ∧ (L4YAML.Scanner.scan (input b)).isOk = true ∧
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (dash b),
      ∀ mid, SBlockIndented (width (dash b) (child b)) .blockIn (slotAt b) mid →
        ∀ ending, SCompactSeqTail (width (dash b) (child b)) mid ending → ExplValueLine (start b) column ending) ∧
    ScannerSurfCorr (content b) scan ∧ GStar SSWhite gram scan ∧
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (content b),
      ∀ mid, SSLComments gram mid → ∀ ending, SCompactSeqTail (width (content b) level) mid ending →
        ExplValueLine (start b) column ending) ∧
    (∀ mid, SSLComments gram mid → ∀ ending events,
      TCompactSeqTail (width (content b) level) mid ending events → TLYamlStream (start b) ending events) := by
  obtain ⟨level,gram,scan,corr,whites,packet,trace⟩ := strictPendingContent b
  exact ⟨level,gram,scan,rootStep b,dashStep b,contentStep b,produced b,completed b,marked b,valueMarked b,
    mappingRole b,accepted b,strictPendingBlock b,corr,whites,packet,trace⟩
end ActualSequenceExecuted
