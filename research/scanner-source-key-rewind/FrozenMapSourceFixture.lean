import FrozenMapSource
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open OwnerSource
namespace FrozenMapSourceFixture
abbrev slot : SurfPos := ⟨"\n  ? [a]\n  : b\n: c\n".toList,1⟩
abbrev first : SurfPos := ⟨"? [a]\n  : b\n: c\n".toList,2⟩
abbrev line : SurfPos := ⟨' '::' '::first.chars,0⟩
abbrev start : SurfPos := ⟨'?'::slot.chars,0⟩
abbrev input := String.ofList start.chars
lemma reached : (prefixAt input 3).isSome := by native_decide
def opened := (prefixAt input 3).get reached
lemma rows : 2 < opened.indents.size := by native_decide
def root : Fin opened.indents.size := ⟨1,by have := rows; omega⟩
def mapping : Fin opened.indents.size := ⟨2,rows⟩
lemma widths : width opened root = 0 ∧ width opened mapping = 2 := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols opened = [0,2] := by native_decide
lemma openFlow : opened.inFlow = true := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide
lemma rootSource : ParentSlot start slot opened root :=
  root_question (by native_decide) (by native_decide)
    (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma opening : MapOpening opened root mapping slot first := by
  apply MapOpening.landed (line := line) (by rw [widths.1,widths.2]; decide)
  · exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
  · simpa only [widths.2] using
      (SIndent.succ _ _ _ _ (.succ _ _ _ _ (.zero _)) : SIndent 2 line first)
lemma source : MapSource start first opened mapping :=
  .of_parent rootSource opening
    (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 3) reached)).mono rfl
lemma frozenOpen : FrozenMapSource start opened := ⟨first,mapping,source⟩
lemma nonemptyAncestor : 0 ∈ L4YAML.Proofs.RegisterWitness.markedCols opened ∧ 0 < width opened mapping := by
  rw [marks,widths.2]; decide
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.get middleFound
lemma middleStep : scanNextToken opened = .ok (some middle) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma middleFlow : middle.inFlow = true := by native_decide
lemma closeFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.get closeFound
lemma closeStep : scanNextToken middle = .ok (some closed) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma closedFlow : closed.flowLevel = 0 := by native_decide
lemma frozenMiddle : FrozenMapSource start middle := frozenOpen.flow_step openFlow middleStep
lemma frozenClosed : FrozenMapSource start closed := frozenMiddle.flow_step middleFlow closeStep
#print axioms source
#print axioms frozenClosed
end FrozenMapSourceFixture
