import ActualColonPhase
import TraceOriginsExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace ActualColonExecuted
open TraceOriginsExecuted
open RebuiltNestedFixture (result_default_eq)
lemma prepFound (n b : Bool) : (scanNextToken_preprocess (content n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def prepPair (n b : Bool) := (scanNextToken_preprocess (content n b)).toOption.join.getD (seed n b,':')
abbrev prep (n b : Bool) := (prepPair n b).1
lemma prepChar (n b : Bool) : (prepPair n b).2 = ':' := by cases n <;> cases b <;> native_decide
lemma walk (n b : Bool) : scanNextToken_preprocess (content n b) = .ok (some (prep n b,':')) := by
  have h := result_default_eq (scanNextToken_preprocess (content n b)) (prepFound n b) (seed n b,':')
  change scanNextToken_preprocess (content n b) = .ok (some (prep n b,(prepPair n b).2)) at h
  rwa [prepChar] at h
lemma found (n b : Bool) : (scanNextToken (content n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def afterColon (n b : Bool) := (scanNextToken (content n b)).toOption.join.getD (seed n b)
lemma step (n b : Bool) : scanNextToken (content n b) = .ok (some (afterColon n b)) := result_default_eq _ (found n b) (seed n b)
lemma raw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (prep n b).allowDirectives then {prep n b with allowDirectives := false,documentEverStarted := true} else prep n b)
    ':' = .ok (some (afterColon n b)) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases n <;> cases b <;> native_decide
local instance (t : YamlToken) : Decidable (t = .placeholder) := by
  cases t <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
lemma beforePeek (n b : Bool) : (content n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma physical (n b : Bool) :
    (prep n b).inFlow = false ∧ NextIsSep (content n b) ∧ (content n b).needIndentCheck = false ∧
    LastTokenReal (content n b).tokens ∧ (content n b).line < (prep n b).line ∧ (content n b).col ≠ 0 ∧
    (prep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (prep n b) := by
  have next : NextIsSep (content n b) := by
    unfold NextIsSep
    rw [beforePeek]
    decide
  refine ⟨?_,next,?_,?_,?_,?_,?_⟩
  all_goals try unfold LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma produced (n b : Bool) : ValueTraceOrigins (start n b) [] (afterColon n b) :=
  (completed n b).actual_landed_colon (((activeBundle n b).step (dashStep n b)).step (contentStep n b))
    (walk n b) (physical n b).1 (raw n b) (physical n b).2.1 (physical n b).2.2.1
    (physical n b).2.2.2.1 (physical n b).2.2.2.2.1 (physical n b).2.2.2.2.2.1 (physical n b).2.2.2.2.2.2
lemma markedAfter (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (afterColon n b) = if n then [0] else [] := by cases n <;> cases b <;> native_decide
lemma cursorColumn (n b : Bool) : (afterColon n b).col = (prep n b).col+1 := by cases n <;> cases b <;> native_decide
lemma consumed (n b : Bool) : (prep n b).col ∉ L4YAML.Proofs.RegisterWitness.markedCols (afterColon n b) := by cases n <;> cases b <;> native_decide
lemma rowObservation (n b : Bool) : ((afterColon n b).indents[if n then 2 else 1]?).map
    (fun row => (row.column.toNat,row.isSequence)) = some ((prep n b).col,false) := by cases n <;> cases b <;> native_decide
lemma actualRow (n b : Bool) : ∃ level : Fin (afterColon n b).indents.size,
    width (afterColon n b) level = (prep n b).col ∧ (afterColon n b).indents[level].isSequence = false := by
  have observed := rowObservation n b
  cases h : (afterColon n b).indents[if n then 2 else 1]? with
  | none => simp [h] at observed
  | some row =>
    have bound := (Array.getElem?_eq_some_iff.mp h).1
    let level : Fin (afterColon n b).indents.size := ⟨if n then 2 else 1,bound⟩
    have atRow : (afterColon n b).indents[level] = row := by
      change (afterColon n b).indents[level.val]? = some row at h
      rw [Array.getElem?_eq_getElem level.isLt] at h
      exact Option.some.inj h
    have fields : row.column.toNat = (prep n b).col ∧ row.isSequence = false := by
      simpa only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] using observed
    exact ⟨level,by simpa only [width,atRow] using fields.1,by simpa only [atRow] using fields.2⟩

/-- The real colon output's selected mapping row and consumed mark produce
    the retained VALUE parent, including a surviving ancestor in nested cases.
    No after-row/source/owner/layout is a caller premise. -/
lemma retainedValueParent (n b : Bool) : ∃ (value : SurfPos) (level : Fin (afterColon n b).indents.size),
    ScannerSurfCorr (afterColon n b) value ∧ ParentTraceRetain (start n b) value [] (afterColon n b) level := by
  obtain ⟨gram,line,colon,value,_,_,_,column,atColumn,corr,comments,indent,token,_,owner,_⟩ := (produced n b).active
  have widthEq : column = (prep n b).col := by have actual := corr.col_eq; have := cursorColumn n b; omega
  subst column
  obtain ⟨level,widthAt,mapping⟩ := actualRow n b
  refine ⟨value,level,corr,?_⟩
  have retained := owner.value_parent comments indent token widthAt mapping (consumed n b) (fun _ member _ => member)
  simpa only [ParentTraceRetain,widthAt] using retained

lemma connected (n b : Bool) :
    scanNextToken (content n b) = .ok (some (afterColon n b)) ∧
    ValueTraceOrigins (start n b) [] (afterColon n b) ∧ TDepth0 (start n b) (afterColon n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (content n b) = (if n then [0,2] else [0]) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (afterColon n b) = (if n then [0] else []) ∧
    ∃ (value : SurfPos) (level : Fin (afterColon n b).indents.size),
      ScannerSurfCorr (afterColon n b) value ∧ ParentTraceRetain (start n b) value [] (afterColon n b) level :=
  ⟨step n b,produced n b,(produced n b).depth0,marked n b,markedAfter n b,retainedValueParent n b⟩
end ActualColonExecuted
