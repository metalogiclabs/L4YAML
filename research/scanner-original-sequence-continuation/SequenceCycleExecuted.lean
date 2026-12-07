import ActualSequenceContinue
import CompletedOwnerFamily
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace SequenceCycleExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n  - a\n  - 'b'\n  - \"c\"\n  : d\n: e\n" else "? ? - a\n    - 'b'\n    - \"c\"\n  : d\n: e\n"
  else if landed then "?\n- a\n- 'b'\n- \"c\"\n: d\n" else "? - a\n  - 'b'\n  - \"c\"\n: d\n"
def start (n b : Bool) : SurfPos := ⟨(input n b).toList,0⟩
def seed (n b : Bool) := scanSeed (input n b)
lemma firstFound (n b : Bool) : (scanNextToken_preprocess (seed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def first (n b : Bool) := (scanNextToken_preprocess (seed n b)).toOption.join.getD (seed n b,'?')
lemma firstChar (n b : Bool) : (first n b).2 = '?' := by cases n <;> cases b <;> native_decide
lemma firstWalk (n b : Bool) : scanNextToken_preprocess (seed n b) = .ok (some ((first n b).1,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (seed n b)) (firstFound n b) (seed n b,'?')
  change scanNextToken_preprocess (seed n b) = .ok (some ((first n b).1,(first n b).2)) at h
  rwa [firstChar] at h
lemma rootFound (n b : Bool) : (scanNextToken (seed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def root (n b : Bool) := (scanNextToken (seed n b)).toOption.join.getD (seed n b)
lemma rootStep (n b : Bool) : scanNextToken (seed n b) = .ok (some (root n b)) := result_default_eq _ (rootFound n b) (seed n b)
lemma rootFlags (n b : Bool) : (first n b).1.inFlow = false ∧ isKeyCandidate
    (if (first n b).1.allowDirectives then {(first n b).1 with allowDirectives := false,documentEverStarted := true} else (first n b).1) = true := by
  cases n <;> cases b <;> native_decide
lemma rootRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (first n b).1.allowDirectives then {(first n b).1 with allowDirectives := false,documentEverStarted := true} else (first n b).1)
    '?' = .ok (some (root n b)) := question_dispatch_of_next (firstWalk n b) (rootFlags n b).1 (rootFlags n b).2 (rootStep n b)
lemma rootOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (root n b) :=
  seed_question_trace_origins (input n b) (firstWalk n b) (rootRaw n b) (rootStep n b)
lemma rootBundle (n b : Bool) : ScanBundle (root n b) := (scanSeed_depth0 (input n b)).2.2.2.step (rootStep n b)
lemma innerPrepFound (b : Bool) : (scanNextToken_preprocess (root true b)).toOption.join.isSome := by cases b <;> native_decide
def innerPrepPair (b : Bool) := (scanNextToken_preprocess (root true b)).toOption.join.getD (seed true b,'?')
abbrev innerPrep (b : Bool) := (innerPrepPair b).1
lemma innerChar (b : Bool) : (innerPrepPair b).2 = '?' := by cases b <;> native_decide
lemma innerWalk (b : Bool) : scanNextToken_preprocess (root true b) = .ok (some (innerPrep b,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (root true b)) (innerPrepFound b) (seed true b,'?')
  change scanNextToken_preprocess (root true b) = .ok (some (innerPrep b,(innerPrepPair b).2)) at h
  rwa [innerChar] at h
lemma innerFound (b : Bool) : (scanNextToken (root true b)).toOption.join.isSome := by cases b <;> native_decide
def middle (b : Bool) := (scanNextToken (root true b)).toOption.join.getD (seed true b)
lemma innerStep (b : Bool) : scanNextToken (root true b) = .ok (some (middle b)) := result_default_eq _ (innerFound b) (seed true b)
lemma innerFlags (b : Bool) : (innerPrep b).inFlow = false ∧ (root true b).currentIndent < ((innerPrep b).col : Int) := by cases b <;> native_decide
lemma innerRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (innerPrep b).allowDirectives then {innerPrep b with allowDirectives := false,documentEverStarted := true} else innerPrep b)
    '?' = .ok (some (middle b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases b <;> native_decide
abbrev active (n b : Bool) := if n then middle b else root false b
lemma activeOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (active n b) := by
  cases n with
  | false => exact rootOrigins false b
  | true => exact (rootOrigins true b).actual_question_push (rootBundle true b) (innerWalk b) (innerFlags b).1 (innerRaw b) (innerFlags b).2
lemma activeBundle (n b : Bool) : ScanBundle (active n b) := by
  cases n with
  | false => exact rootBundle false b
  | true => exact (rootBundle true b).step (innerStep b)
lemma dashPrepFound (n b : Bool) : (scanNextToken_preprocess (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def dashPrepPair (n b : Bool) := (scanNextToken_preprocess (active n b)).toOption.join.getD (seed n b,'-')
abbrev dashPrep (n b : Bool) := (dashPrepPair n b).1
lemma dashChar (n b : Bool) : (dashPrepPair n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma dashWalk (n b : Bool) : scanNextToken_preprocess (active n b) = .ok (some (dashPrep n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (active n b)) (dashPrepFound n b) (seed n b,'-')
  change scanNextToken_preprocess (active n b) = .ok (some (dashPrep n b,(dashPrepPair n b).2)) at h
  rwa [dashChar] at h
lemma dashFound (n b : Bool) : (scanNextToken (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def dash (n b : Bool) := (scanNextToken (active n b)).toOption.join.getD (seed n b)
lemma dashStep (n b : Bool) : scanNextToken (active n b) = .ok (some (dash n b)) := result_default_eq _ (dashFound n b) (seed n b)
lemma dashFlags (n b : Bool) : (dashPrep n b).inFlow = false ∧ (active n b).currentIndent ≤ ((dashPrep n b).col : Int) := by cases n <;> cases b <;> native_decide
lemma dashRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (dashPrep n b).allowDirectives then {dashPrep n b with allowDirectives := false,documentEverStarted := true} else dashPrep n b)
    '-' = .ok (some (dash n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma dashOrigins (n b : Bool) : SequenceTraceOrigins (start n b) [] (dash n b) :=
  (activeOrigins n b).actual_dash (activeBundle n b) (dashWalk n b) (dashFlags n b).1 (dashRaw n b) (dashFlags n b).2
lemma leafPrepFound (n b : Bool) : (scanNextToken_preprocess (dash n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def leafPrepPair (n b : Bool) := (scanNextToken_preprocess (dash n b)).toOption.join.getD (seed n b,'a')
abbrev leafPrep (n b : Bool) := (leafPrepPair n b).1
lemma leafChar (n b : Bool) : (leafPrepPair n b).2 = 'a' := by cases n <;> cases b <;> native_decide
lemma leafWalk (n b : Bool) : scanNextToken_preprocess (dash n b) = .ok (some (leafPrep n b,'a')) := by
  have h := result_default_eq (scanNextToken_preprocess (dash n b)) (leafPrepFound n b) (seed n b,'a')
  change scanNextToken_preprocess (dash n b) = .ok (some (leafPrep n b,(leafPrepPair n b).2)) at h
  rwa [leafChar] at h
lemma contentFound (n b : Bool) : (scanNextToken (dash n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def content (n b : Bool) := (scanNextToken (dash n b)).toOption.join.getD (seed n b)
lemma contentStep (n b : Bool) : scanNextToken (dash n b) = .ok (some (content n b)) := result_default_eq _ (contentFound n b) (seed n b)
lemma leafRaw (n b : Bool) : scanNextToken_dispatchContent (leafPrep n b) 'a' = .ok (content n b) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma leafFlags (n b : Bool) : (leafPrep n b).inFlow = false ∧ (leafPrep n b).allowDirectives = false ∧
    (dash n b).currentIndent < ((leafPrep n b).col : Int) ∧
    ((leafPrep n b).col = 0 → atDocumentBoundary (leafPrep n b) = false) := by cases n <;> cases b <;> native_decide
lemma completed (n b : Bool) : CompletedTraceOrigins (start n b) [] (content n b) := by
  apply (dashOrigins n b).actual_leaf_live ((activeBundle n b).step (dashStep n b)) (leafWalk n b) (leafFlags n b).1
  · simpa only [(leafFlags n b).2.1,Bool.false_eq_true,↓reduceIte] using (leafFlags n b).2.2.2
  · decide
  · decide
  · decide
  · decide
  · decide
  · simpa only [(leafFlags n b).2.1,Bool.false_eq_true,↓reduceIte] using leafRaw n b
  · exact (leafFlags n b).2.2.1
lemma completedBundle (n b : Bool) : ScanBundle (content n b) := ((activeBundle n b).step (dashStep n b)).step (contentStep n b)
local instance (t : YamlToken) : Decidable (t = .placeholder) := by
  cases t <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

lemma prepFound1 (n b : Bool) : (scanNextToken_preprocess (content n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def pair1 (n b : Bool) := (scanNextToken_preprocess (content n b)).toOption.join.getD (seed n b,'-')
abbrev prep1 (n b : Bool) := (pair1 n b).1
lemma char1 (n b : Bool) : (pair1 n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma walk1 (n b : Bool) : scanNextToken_preprocess (content n b) = .ok (some (prep1 n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (content n b)) (prepFound1 n b) (seed n b,'-')
  change scanNextToken_preprocess (content n b) = .ok (some (prep1 n b,(pair1 n b).2)) at h
  rwa [char1] at h
lemma found1 (n b : Bool) : (scanNextToken (content n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterDash1 (n b : Bool) := (scanNextToken (content n b)).toOption.join.getD (seed n b)
lemma step1 (n b : Bool) : scanNextToken (content n b) = .ok (some (afterDash1 n b)) := result_default_eq _ (found1 n b) (seed n b)
lemma raw1 (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (prep1 n b).allowDirectives then {prep1 n b with allowDirectives := false,documentEverStarted := true} else prep1 n b)
    '-' = .ok (some (afterDash1 n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma peek1 (n b : Bool) : (content n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma physical1 (n b : Bool) : (prep1 n b).inFlow = false ∧ NextIsSep (content n b) ∧
    (content n b).needIndentCheck = false ∧ L4YAML.Proofs.FlowAdjacency.LastTokenReal (content n b).tokens ∧
    (content n b).line < (prep1 n b).line ∧ (content n b).currentIndent = ((prep1 n b).col : Int) := by
  have next : NextIsSep (content n b) := by unfold NextIsSep; rw [peek1]; decide
  refine ⟨?_,next,?_,?_,?_,?_⟩
  all_goals try unfold L4YAML.Proofs.FlowAdjacency.LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma produced1 (n b : Bool) : SequenceTraceOrigins (start n b) [] (afterDash1 n b) :=
  (completed n b).actual_sequence_continue (completedBundle n b) (walk1 n b) (physical1 n b).1 (raw1 n b)
    (physical1 n b).2.1 (physical1 n b).2.2.1 (physical1 n b).2.2.2.1
    (physical1 n b).2.2.2.2.1 (physical1 n b).2.2.2.2.2
lemma dashBundle1 (n b : Bool) : ScanBundle (afterDash1 n b) := (completedBundle n b).step (step1 n b)
lemma itemPrepFound1 (n b : Bool) : (scanNextToken_preprocess (afterDash1 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def itemPair1 (n b : Bool) := (scanNextToken_preprocess (afterDash1 n b)).toOption.join.getD (seed n b,'\'')
abbrev itemPrep1 (n b : Bool) := (itemPair1 n b).1
lemma itemChar1 (n b : Bool) : (itemPair1 n b).2 = '\'' := by cases n <;> cases b <;> native_decide
lemma itemWalk1 (n b : Bool) : scanNextToken_preprocess (afterDash1 n b) = .ok (some (itemPrep1 n b,'\'')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterDash1 n b)) (itemPrepFound1 n b) (seed n b,'\'')
  change scanNextToken_preprocess (afterDash1 n b) = .ok (some (itemPrep1 n b,(itemPair1 n b).2)) at h
  rwa [itemChar1] at h
lemma itemFound1 (n b : Bool) : (scanNextToken (afterDash1 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterItem1 (n b : Bool) := (scanNextToken (afterDash1 n b)).toOption.join.getD (seed n b)
lemma itemStep1 (n b : Bool) : scanNextToken (afterDash1 n b) = .ok (some (afterItem1 n b)) := result_default_eq _ (itemFound1 n b) (seed n b)
lemma itemRaw1 (n b : Bool) : scanNextToken_dispatchContent
    (if (itemPrep1 n b).allowDirectives then {itemPrep1 n b with allowDirectives := false,documentEverStarted := true} else itemPrep1 n b)
    '\'' = .ok (afterItem1 n b) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma itemFlags1 (n b : Bool) : (itemPrep1 n b).inFlow = false ∧
    ((if (itemPrep1 n b).allowDirectives then {itemPrep1 n b with allowDirectives := false,documentEverStarted := true} else itemPrep1 n b).col = 0 →
      atDocumentBoundary (if (itemPrep1 n b).allowDirectives then {itemPrep1 n b with allowDirectives := false,documentEverStarted := true} else itemPrep1 n b) = false) ∧
    (afterDash1 n b).currentIndent < ((itemPrep1 n b).col : Int) := by cases n <;> cases b <;> native_decide
lemma completed1 (n b : Bool) : CompletedTraceOrigins (start n b) [] (afterItem1 n b) := by
  apply (produced1 n b).actual_leaf_live (dashBundle1 n b) (itemWalk1 n b)
    (itemFlags1 n b).1 (itemFlags1 n b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact itemRaw1 n b
  · exact (itemFlags1 n b).2.2
lemma completedBundle1 (n b : Bool) : ScanBundle (afterItem1 n b) := (dashBundle1 n b).step (itemStep1 n b)

lemma prepFound2 (n b : Bool) : (scanNextToken_preprocess (afterItem1 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def pair2 (n b : Bool) := (scanNextToken_preprocess (afterItem1 n b)).toOption.join.getD (seed n b,'-')
abbrev prep2 (n b : Bool) := (pair2 n b).1
lemma char2 (n b : Bool) : (pair2 n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma walk2 (n b : Bool) : scanNextToken_preprocess (afterItem1 n b) = .ok (some (prep2 n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterItem1 n b)) (prepFound2 n b) (seed n b,'-')
  change scanNextToken_preprocess (afterItem1 n b) = .ok (some (prep2 n b,(pair2 n b).2)) at h
  rwa [char2] at h
lemma found2 (n b : Bool) : (scanNextToken (afterItem1 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterDash2 (n b : Bool) := (scanNextToken (afterItem1 n b)).toOption.join.getD (seed n b)
lemma step2 (n b : Bool) : scanNextToken (afterItem1 n b) = .ok (some (afterDash2 n b)) := result_default_eq _ (found2 n b) (seed n b)
lemma raw2 (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (prep2 n b).allowDirectives then {prep2 n b with allowDirectives := false,documentEverStarted := true} else prep2 n b)
    '-' = .ok (some (afterDash2 n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma peek2 (n b : Bool) : (afterItem1 n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma physical2 (n b : Bool) : (prep2 n b).inFlow = false ∧ NextIsSep (afterItem1 n b) ∧
    (afterItem1 n b).needIndentCheck = false ∧ L4YAML.Proofs.FlowAdjacency.LastTokenReal (afterItem1 n b).tokens ∧
    (afterItem1 n b).line < (prep2 n b).line ∧ (afterItem1 n b).currentIndent = ((prep2 n b).col : Int) := by
  have next : NextIsSep (afterItem1 n b) := by unfold NextIsSep; rw [peek2]; decide
  refine ⟨?_,next,?_,?_,?_,?_⟩
  all_goals try unfold L4YAML.Proofs.FlowAdjacency.LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma produced2 (n b : Bool) : SequenceTraceOrigins (start n b) [] (afterDash2 n b) :=
  (completed1 n b).actual_sequence_continue (completedBundle1 n b) (walk2 n b) (physical2 n b).1 (raw2 n b)
    (physical2 n b).2.1 (physical2 n b).2.2.1 (physical2 n b).2.2.2.1
    (physical2 n b).2.2.2.2.1 (physical2 n b).2.2.2.2.2
lemma dashBundle2 (n b : Bool) : ScanBundle (afterDash2 n b) := (completedBundle1 n b).step (step2 n b)
lemma itemPrepFound2 (n b : Bool) : (scanNextToken_preprocess (afterDash2 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def itemPair2 (n b : Bool) := (scanNextToken_preprocess (afterDash2 n b)).toOption.join.getD (seed n b,'"')
abbrev itemPrep2 (n b : Bool) := (itemPair2 n b).1
lemma itemChar2 (n b : Bool) : (itemPair2 n b).2 = '"' := by cases n <;> cases b <;> native_decide
lemma itemWalk2 (n b : Bool) : scanNextToken_preprocess (afterDash2 n b) = .ok (some (itemPrep2 n b,'"')) := by
  have h := result_default_eq (scanNextToken_preprocess (afterDash2 n b)) (itemPrepFound2 n b) (seed n b,'"')
  change scanNextToken_preprocess (afterDash2 n b) = .ok (some (itemPrep2 n b,(itemPair2 n b).2)) at h
  rwa [itemChar2] at h
lemma itemFound2 (n b : Bool) : (scanNextToken (afterDash2 n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterItem2 (n b : Bool) := (scanNextToken (afterDash2 n b)).toOption.join.getD (seed n b)
lemma itemStep2 (n b : Bool) : scanNextToken (afterDash2 n b) = .ok (some (afterItem2 n b)) := result_default_eq _ (itemFound2 n b) (seed n b)
lemma itemRaw2 (n b : Bool) : scanNextToken_dispatchContent
    (if (itemPrep2 n b).allowDirectives then {itemPrep2 n b with allowDirectives := false,documentEverStarted := true} else itemPrep2 n b)
    '"' = .ok (afterItem2 n b) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma itemFlags2 (n b : Bool) : (itemPrep2 n b).inFlow = false ∧
    ((if (itemPrep2 n b).allowDirectives then {itemPrep2 n b with allowDirectives := false,documentEverStarted := true} else itemPrep2 n b).col = 0 →
      atDocumentBoundary (if (itemPrep2 n b).allowDirectives then {itemPrep2 n b with allowDirectives := false,documentEverStarted := true} else itemPrep2 n b) = false) ∧
    (afterDash2 n b).currentIndent < ((itemPrep2 n b).col : Int) := by cases n <;> cases b <;> native_decide
lemma completed2 (n b : Bool) : CompletedTraceOrigins (start n b) [] (afterItem2 n b) := by
  apply (produced2 n b).actual_leaf_live (dashBundle2 n b) (itemWalk2 n b)
    (itemFlags2 n b).1 (itemFlags2 n b).2.1
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact itemRaw2 n b
  · exact (itemFlags2 n b).2.2
lemma completedBundle2 (n b : Bool) : ScanBundle (afterItem2 n b) := (dashBundle2 n b).step (itemStep2 n b)

lemma marksAfterTwo (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterItem1 n b) = (if n then [0,2] else [0]) := by cases n <;> cases b <;> native_decide
lemma marksAfterThree (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterItem2 n b) = (if n then [0,2] else [0]) := by cases n <;> cases b <;> native_decide
lemma finalFamily (n b : Bool) : CompletedOwnerFamily (start n b) [] (afterItem2 n b) := (completed2 n b).owner_family (completedBundle2 n b)
lemma accepted (n b : Bool) : (scan (input n b)).isOk = true := by cases n <;> cases b <;> native_decide
lemma strictPending (n b : Bool) : ∃ (slot : SurfPos) (level : Fin (afterDash2 n b).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (afterDash2 n b),
      ∀ mid, SBlockIndented (width (afterDash2 n b) level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width (afterDash2 n b) level) mid ending → ExplValueLine (start n b) column ending :=
  (produced2 n b).phase.pending_block_pack (dashBundle2 n b)
lemma strictCompleted (n b : Bool) : ∃ (_slot gram scan : SurfPos) (level : Fin (afterItem2 n b).indents.size),
    ScannerSurfCorr (afterItem2 n b) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (afterItem2 n b),
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width (afterItem2 n b) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨slot,level,gram,scan,top,source,_,corr,whites,itemS,_⟩ := (completed2 n b).origin
  exact ⟨slot,gram,scan,level,corr,whites,source.pending_content_pack (marked_le_top_row (completedBundle2 n b).mono top) itemS⟩
lemma connected (n b : Bool) :
    SequenceTraceOrigins (start n b) [] (afterDash1 n b) ∧ CompletedTraceOrigins (start n b) [] (afterItem1 n b) ∧
    SequenceTraceOrigins (start n b) [] (afterDash2 n b) ∧ CompletedTraceOrigins (start n b) [] (afterItem2 n b) ∧
    CompletedOwnerFamily (start n b) [] (afterItem2 n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterItem1 n b) = (if n then [0,2] else [0]) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterItem2 n b) = (if n then [0,2] else [0]) ∧ (scan (input n b)).isOk = true :=
  ⟨produced1 n b,completed1 n b,produced2 n b,completed2 n b,finalFamily n b,marksAfterTwo n b,marksAfterThree n b,accepted n b⟩
end SequenceCycleExecuted
