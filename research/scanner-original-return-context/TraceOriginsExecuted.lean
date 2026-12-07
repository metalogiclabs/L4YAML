import CompletedTraceOrigins
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace TraceOriginsExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n  - a\n  : b\n: c\n" else "? ? - a\n  : b\n: c\n"
  else if landed then "?\n- a\n: b\n" else "? - a\n: b\n"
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
lemma marked (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (content n b) = if n then [0,2] else [0] := by cases n <;> cases b <;> native_decide
lemma accepted (n b : Bool) : (L4YAML.Scanner.scan (input n b)).isOk = true := by cases n <;> cases b <;> native_decide
lemma ownerReturns (n b : Bool) : ∃ gram scan, ScannerSurfCorr (content n b) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (content n b),
      Owner (start n b) gram (content n b) column ∧ TraceOwner (start n b) gram [] (content n b) column ∧
      (∀ line, SSLComments gram line → ExplValueLine (start n b) column line) ∧
      (∀ line colon value, SSLComments gram line → SIndent column line colon → GLit ':' colon value →
        ∀ ending events, TBlockIndented column .blockOut value ending events →
          TResumeFrames (TLYamlStream (start n b)) [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending events) ∧
      (∀ (after : ScannerState) (level : Fin after.indents.size) (line colon value : SurfPos),
        SSLComments gram line → SIndent column line colon → GLit ':' colon value →
        width after level = column → after.indents[level].isSequence = false →
        column ∉ L4YAML.Proofs.RegisterWitness.markedCols after →
        (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ≤ column →
          c ∈ L4YAML.Proofs.RegisterWitness.markedCols (content n b)) →
        TraceRetain (start n b) [] after (fun c => c ≤ column) (Fill after level value) (TraceFill after level value)) := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (completed n b).original_owners
    (((activeBundle n b).step (dashStep n b)).step (contentStep n b))
  refine ⟨gram,scan,corr,whites,?_⟩
  intro column marked
  have own := owners column marked
  refine ⟨own.1,own.2,own.1.own_value_line,?_,?_⟩
  · intro line colon value comments indent token ending events node
    simpa only [List.nil_append] using own.2.colon_return comments indent token ending events node
  · intro after level line colon value comments indent token widthAt mapping consumed survives
    exact own.2.value_parent comments indent token widthAt mapping consumed survives
/-- One connected execution keeps all marked original owners, including
    the TWO nonempty nested columns, after actual item production. -/
lemma connected (n b : Bool) :
    scanNextToken (seed n b) = .ok (some (root n b)) ∧
    (n = true → scanNextToken (root true b) = .ok (some (middle b))) ∧
    scanNextToken (active n b) = .ok (some (dash n b)) ∧
    scanNextToken (dash n b) = .ok (some (content n b)) ∧
    CompletedTraceOrigins (start n b) [] (content n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (content n b) = (if n then [0,2] else [0]) ∧
    (L4YAML.Scanner.scan (input n b)).isOk = true ∧
    ∃ gram scan, ScannerSurfCorr (content n b) scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (content n b),
        Owner (start n b) gram (content n b) column ∧ TraceOwner (start n b) gram [] (content n b) column := by
  obtain ⟨gram,scan,corr,whites,returns⟩ := ownerReturns n b
  exact ⟨rootStep n b,fun _ => innerStep b,dashStep n b,contentStep n b,completed n b,marked n b,accepted n b,
    gram,scan,corr,whites,fun column marked => ⟨(returns column marked).1,(returns column marked).2.1⟩⟩

end TraceOriginsExecuted
