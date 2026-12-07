import ImplicitMapRows
import RuntimeLineReadBridge
import ClosedFlowImplicitKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScalarProduction L4YAML.CharPredicates
open L4YAML.Proofs.CursorSpan L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.LineSpan
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Real scalar dispatch preserves the saved KEY POSITION and live flag,
while quoted readers may update endLine. It also produces actual source
motion for the entire reader;no line/no-break/reading premise is needed. -/
lemma scalar_dispatch_key_motion {before after : ScannerState} {ch : Char}
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent before ch = .ok after) :
    Motion before after ∧ after.simpleKey.pos = before.simpleKey.pos ∧
      after.simpleKey.possible = before.simpleKey.possible := by
  unfold scanNextToken_dispatchContent at step
  simp only [Bool.or_eq_true,beq_iff_eq,amp,alias,tag,literal,folded,or_self,ite_false] at step
  generalize doubleRun : scanDoubleQuoted before = doubleResult at step
  generalize singleRun : scanSingleQuoted before = singleResult at step
  generalize plainRun : scanPlainScalar before = plainResult at step
  simp only [bind,Except.bind,pure,Except.pure] at step
  repeat' first | split at step | dsimp only [] at step
  all_goals try contradiction
  all_goals first
    | (have moved := scanDoubleQuoted_motion (s := before) doubleRun
       have key := scanDoubleQuoted_preserves_simpleKey _ _ doubleRun
       cases step
       exact ⟨moved.same_target rfl rfl rfl rfl,by simp only [key],by simp only [key]⟩)
    | (have moved := scanSingleQuoted_motion (s := before) singleRun
       have key := scanSingleQuoted_preserves_simpleKey _ _ singleRun
       cases step
       exact ⟨moved.same_target rfl rfl rfl rfl,by simp only [key],by simp only [key]⟩)
    | (cases step
       have key := scanPlainScalar_preserves_simpleKey _ _ plainRun
       exact ⟨scanPlainScalar_motion plainRun,congrArg SimpleKeyState.pos key,congrArg SimpleKeyState.possible key⟩)

/-- Keep the actual reader's comment gate beside its produced content.
An implicit key may stand directly at ':',where NextIsSep is FALSE. -/
lemma scalar_content_at_with_gate {before after : ScannerState} {first : SurfPos} {ch : Char}
    (corr : ScannerSurfCorr before first) (peek : before.peek? = some ch) (block : before.inFlow = false)
    (notDoc : before.col = 0 → atDocumentBoundary before = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent before ch = .ok after) :
    ∃ gram scan, TFlowContent 0 .flowOut first gram [] ∧ GStar SSWhite gram scan ∧
      ScannerSurfCorr after scan ∧ (gram=scan → after.col≠0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk after ∧ after.peek?=some '#')) := by
  obtain ⟨rest,shape⟩ := peek_some_sp corr peek
  have excluded := content_not_glue step
  simp only [isFlowIndicatorBool,Bool.or_eq_false_iff,decide_eq_false_iff_not,
    List.mem_cons,List.mem_nil_iff,or_false,not_or] at excluded
  have leftBracket : ch ≠ '[' := excluded.2.2.1
  have leftBrace : ch ≠ '{' := excluded.2.2.2.2.1
  by_cases double : ch='"'
  · subst ch
    obtain ⟨ending,quoted,back,atEnd⟩ := dispatchContent_doubleQuoted_prod_at 0 before first corr peek step (by omega)
    exact ⟨ending,ending,.doubleQ _ _ _ _
      (L4YAML.Proofs.ScalarFoldAt.SCDoubleQuoted_multiCtx .flowOut (Or.inl rfl) quoted),.nil _,atEnd,
      fun _ => park_gate_of_peekBack back (by decide)⟩
  · by_cases single : ch='\''
    · subst ch
      obtain ⟨ending,quoted,back,atEnd⟩ := dispatchContent_singleQuoted_prod_at 0 before first corr peek step (by omega)
      exact ⟨ending,ending,.singleQ _ _ _ _
        (L4YAML.Proofs.ScalarFoldAt.SCSingleQuoted_multiCtx .flowOut (Or.inl rfl) quoted),.nil _,atEnd,
        fun _ => park_gate_of_peekBack back (by decide)⟩
    · obtain ⟨gram,scan,content,whites,hash,atScan⟩ := dispatchContent_plainScalar_content_prod_at 0 before first corr peek
        amp alias tag literal folded double single notDoc step block (Nat.zero_le _)
      subst shape
      exact ⟨gram,scan,ContentBridge.TFlowContent.of_scalar content leftBracket leftBrace,whites,atScan,
        fun same _ forbidden => hash same forbidden.2⟩

/-- The current scanner's saved position names the ACTUAL read key. A
semantic source position and line/span relation are linked to that live
projection,not to a copied historical scanner or an assumed future key. -/
structure SavedScalarRead (sc : ScannerState) (first : SurfPos) : Prop where
  possible : sc.simpleKey.possible = true
  chars : L4YAML.Proofs.CouplingBridge.CharsFromOffset sc.input sc.simpleKey.pos.offset first.chars
  column : first.col = sc.simpleKey.pos.col
  sourcePrefix : ∃ leading, sc.input.toList = leading++first.chars ∧ listByteSize leading = sc.simpleKey.pos.offset
  reading : ∃ gram scan, TFlowContent 0 .flowOut first gram [] ∧
    GStar SSWhite gram scan ∧ ScannerSurfCorr sc scan ∧
    LineRead first scan sc.simpleKey.pos.line sc.line ∧
    (gram=scan → sc.col≠0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek?=some '#'))

/-- Actual fresh scalar reader PRODUCES key syntax,source identity and
line/span evidence. The only saved-key inputs are physical BEFORE-state
branch facts. Original implicit-key conversion/no-break stays downstream. -/
lemma actual_saved_scalar_read {before after : ScannerState} {first : SurfPos} {ch : Char}
    (corr : ScannerSurfCorr before first) (peek : before.peek? = some ch) (block : before.inFlow = false)
    (notDoc : before.col = 0 → atDocumentBoundary before = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent before ch = .ok after)
    (live : before.simpleKey.possible = true) (fresh : before.simpleKey.pos = before.currentPos) :
    SavedScalarRead after first := by
  obtain ⟨gram,scan,content,whites,atScan,gate⟩ := scalar_content_at_with_gate corr peek block notDoc
    amp alias tag literal folded step
  obtain ⟨moved,position,possible⟩ := scalar_dispatch_key_motion amp alias tag literal folded step
  have offset : after.simpleKey.pos.offset = before.offset := by rw [position,fresh]; rfl
  have line : after.simpleKey.pos.line = before.line := by rw [position,fresh]; rfl
  have column : after.simpleKey.pos.col = before.col := by rw [position,fresh]; rfl
  refine ⟨possible.trans live,?_,corr.col_eq.trans column.symm,?_,gram,scan,content,whites,atScan,?_,gate⟩
  · rw [← moved.1,offset]
    exact corr.chars_from
  · rw [← moved.1,offset]
    exact corr.input_prefix
  · rw [line]
    exact moved.line_read corr atScan

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
