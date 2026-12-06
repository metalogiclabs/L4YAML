module
public import OwnerMapPrefix
public import OwnerRowGeometry
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum

/-- The proper-ancestor packet at the actual current question, retaining
    the entire current entry and arbitrary later map tail.  This is the
    producer shape needed by the strict R2 consumers, not a finished stream
    or a lookup that may decline.  Universal source-frame supply is open. -/
lemma map_entry_ancestors {start p first question : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : ParentSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (history : MapPrefix sc child first question)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val + 1) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc child →
      ∀ v, SBlockMapEntry (width sc child) question v →
      ∀ e, SCompactMapTail (width sc child) v e → ExplValueLine start column e := by
  intro column mark below v entry e tail
  exact original.resume e (opening.embed (history.complete entry tail)) column mark
    (adjacent_ancestors mono adjacent column mark below)

lemma map_value_ancestors {start p first question slot keyEnd colon value : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : ParentSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (history : MapPrefix sc child first question)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val + 1)
    (questionToken : GLit '?' question slot)
    (key : SBlockIndented (width sc child) .blockOut slot keyEnd)
    (indent : SIndent (width sc child) keyEnd colon) (colonToken : GLit ':' colon value) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc child →
      ∀ v, SBlockIndented (width sc child) .blockOut value v →
      ∀ e, SCompactMapTail (width sc child) v e → ExplValueLine start column e := by
  intro column mark below v node e tail
  exact map_entry_ancestors original opening history mono adjacent column mark below v
    (.explicit _ _ _ _ _ _ _ questionToken key indent colonToken node) e tail

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
