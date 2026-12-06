import NoPendingRootSources
import RootQuestionMappingSourcesFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum OwnerSource
namespace NoPendingRootSourcesFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev suffix := RootQuestionMappingSourcesFixture.question
abbrev start : SurfPos := ⟨['\uFEFF','#',' ','c','a','f','é','\n','\n',' ',' '] ++ suffix.chars,0⟩
abbrev input := String.ofList start.chars
abbrev seed := StreamBridge.scanSeed input
lemma prepFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess seed).toOption.join.get prepFound
def prepared := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess seed = .ok (some (prepared,'?')) := by
  have actual := TracePrefixRuntimeFixture.result_get_eq (scanNextToken_preprocess seed) prepFound
  change scanNextToken_preprocess seed = .ok (some (prepared,prepPair.2)) at actual
  rw [prepChar] at actual
  exact actual
def dispatchState : ScannerState := if prepared.allowDirectives then
  {prepared with allowDirectives := false,documentEverStarted := true} else prepared
lemma found : (scanNextToken_dispatchBlockIndicators dispatchState '?').toOption.join.isSome := by native_decide
def after := (scanNextToken_dispatchBlockIndicators dispatchState '?').toOption.join.get found
lemma dispatch : scanNextToken_dispatchBlockIndicators dispatchState '?' = .ok (some after) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma fullStep : scanNextToken seed = .ok (some after) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma afterAt : prefixAt input 1 = some after := by
  change (scanNextToken seed).toOption.join = some after
  rw [fullStep]; rfl
lemma produced : RootQuestionProduced start after := seed_question_sources input prepEq dispatch
lemma trace : StreamBridge.TDepth0 start after := by
  obtain ⟨_,_,_,slot,_,_,_,_,corr,_,_,_,_,block,state,pending⟩ := produced
  exact ⟨false,block,slot,[],[],[],state,pending,corr,nofun⟩
lemma cursor : TracePrefixRuntimeFixture.cursor after = RootQuestionMappingSourcesFixture.keySlot := by native_decide

/-- The domain mark and mapping kind come from the produced frame itself;
    no native root-width, kind, mark, source or Owner oracle is supplied. -/
lemma ownSlotPays : SLYamlStream start RootQuestionMappingSourcesFixture.eof := by
  obtain ⟨frame,_,q,slot,child,top,questionWidth,token,corr,_,parent,_,_,_⟩ := produced
  have sameSlot : slot = RootQuestionMappingSourcesFixture.keySlot :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans cursor
  subst slot
  have col : q.col = 2 := by
    have actual := glit_col token
    change 3 = q.col+1 at actual
    omega
  have width : OwnerSource.width after child = 2 := questionWidth.symm.trans col
  have kind := question_frame_kind frame top
  have mark := question_frame_mark frame top
  have fill : Fill after child RootQuestionMappingSourcesFixture.keySlot RootQuestionMappingSourcesFixture.valueLine := by
    simpa only [Fill,kind,Bool.false_eq_true,↓reduceIte,width] using RootQuestionMappingSourcesFixture.keyBody
  have payment := parent.resume _ fill (OwnerSource.width after child) mark (Nat.le_refl _)
  rw [width] at payment
  exact (payment _ _ (RootQuestionMappingSourcesFixture.two RootQuestionMappingSourcesFixture.colon.chars)
    (.mk _ _) _ RootQuestionMappingSourcesFixture.valueBody).close
lemma accepted : (scan input).isOk = true ∧ (L4YAML.TokenParser.parseYaml input).isOk = true := by native_decide

#print axioms produced
#print axioms trace
#print axioms ownSlotPays
end NoPendingRootSourcesFixture
