import OwnerContinuation
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open OwnerMapPrefixFixture OwnerRowGeometryFixture
namespace OwnerContinuationFixture

lemma entryPacket : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols state,
    column < width state child → ∀ v, SBlockMapEntry (width state child) q v →
      ∀ e, SCompactMapTail (width state child) v e → ExplValueLine start column e :=
  map_entry_ancestors parentSlot opening history monoH rfl

lemma valuePacket : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols afterI,
    column < width afterI childI → ∀ v, SBlockIndented (width afterI childI) .blockOut iSlot v →
      ∀ e, SCompactMapTail (width afterI childI) v e → ExplValueLine start column e :=
  map_value_ancestors parentAtI openingI historyI monoI rfl (.mk _ _)
    (by simpa only [iWidths.2] using hKey) (by simpa only [iWidths.2] using four hColon.chars) (.mk _ _)

lemma actualEntry : SBlockMapEntry 4 q tailEnd :=
  .explicit _ _ _ _ _ _ _ (.mk _ _) hKey (four _) (.mk _ _) (iComplete _ (comments _ _))
lemma entryPaid2 : ExplValueLine start 2 tailEnd :=
  entryPacket 2 (by rw [marks]; decide) (by rw [widths.2.2]; decide) tailEnd
    (by simpa only [widths.2.2] using actualEntry) tailEnd (.nil _ _)
lemma valuePaid2 : ExplValueLine start 2 tailEnd :=
  valuePacket 2 (by rw [iMarks]; decide) (by rw [iWidths.2]; decide) tailEnd
    (by simpa only [iWidths.2] using iComplete _ (comments _ _)) tailEnd (.nil _ _)

#print axioms entryPaid2
#print axioms valuePaid2
end OwnerContinuationFixture
