import OwnerSource
import RunReceiptAdversarial
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace OwnerSourceFixture
abbrev slot : SurfPos := ⟨" [a]\n: b\n".toList,1⟩
abbrev start : SurfPos := ⟨'?'::slot.chars,0⟩
abbrev input := String.ofList start.chars
lemma reached : (prefixAt input 1).isSome := by native_decide
def state : ScannerState := (prefixAt input 1).get reached
lemma rowExists : 1 < state.indents.size := by native_decide
def level : Fin state.indents.size := ⟨1,rowExists⟩
lemma width : OwnerSource.width state level = 0 := by native_decide
lemma nonnegative : 0 ≤ state.indents[level].column := by native_decide
lemma mapping : state.indents[level].isSequence = false := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols state = [0] := by native_decide
lemma rootDomain (column : Nat) (member : column ∈ L4YAML.Proofs.RegisterWitness.markedCols state)
    (_ : column ≤ OwnerSource.width state level) : column = OwnerSource.width state level := by
  rw [marks] at member
  simpa only [width,List.mem_singleton] using member
lemma parent : OwnerSource.ParentSlot start slot state level :=
  OwnerSource.root_question nonnegative mapping rootDomain rfl (by simpa only [width] using SIndent.zero start)
    (.mk _ _)

#print axioms OwnerSource.ParentSlot.reindex
#print axioms OwnerSource.root_question
#print axioms parent
end OwnerSourceFixture
