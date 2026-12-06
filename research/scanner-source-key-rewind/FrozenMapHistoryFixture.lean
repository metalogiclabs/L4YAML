import FrozenMapHistory
import RunReceiptAdversarial
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace FrozenMapHistoryFixture
abbrev slot : SurfPos := ⟨" [a]\n: b\n".toList,1⟩
abbrev start : SurfPos := ⟨'?'::slot.chars,0⟩
abbrev input := String.ofList start.chars
lemma reached : (prefixAt input 2).isSome := by native_decide
def opened : ScannerState := (prefixAt input 2).get reached
lemma openFlow : opened.inFlow = true := by native_decide
lemma width : opened.currentIndent.toNat = 0 := by native_decide
lemma nonnegative : 0 ≤ opened.currentIndent := by native_decide
lemma mapping : opened.indents.back?.map IndentEntry.isSequence = some false := by native_decide
lemma marked : opened.pendingKeys[opened.indents.size-1]?.join.isSome = true := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide

lemma frozen_open : FrozenMapHistory start opened := by
  refine ⟨start,start,slot,[],[],width.symm,nonnegative,mapping,marked,.mk _ _,?_,?_⟩
  · simpa only [width] using (TStar.nil start : TMapPrefix 0 start start [])
  · intro e events body
    have root : TBlockNode 0 .blockIn start e events :=
      compactMap_to_blockNode (by omega)
        (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 rfl)
        (.zero _) (by simpa only [width] using body)
    simpa using TLYamlStream.single start start e e events [] (.nil _)
      (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ root))) (TStar.nil _)

lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle : ScannerState := (scanNextToken opened).toOption.join.get middleFound
lemma middle_step : scanNextToken opened = .ok (some middle) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma middleFlow : middle.inFlow = true := by native_decide
lemma closeFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed : ScannerState := (scanNextToken middle).toOption.join.get closeFound
lemma close_step : scanNextToken middle = .ok (some closed) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma closedFlow : closed.flowLevel = 0 := by native_decide

lemma frozen_middle : FrozenMapHistory start middle := frozen_open.flow_step openFlow middle_step
lemma frozen_closed : FrozenMapHistory start closed := frozen_middle.flow_step middleFlow close_step

#print axioms frozen_closed
end FrozenMapHistoryFixture
