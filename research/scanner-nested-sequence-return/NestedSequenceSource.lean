import SequenceItemContext
import TraceOriginalOwners
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Original OUTER sequence source produces the INNER source through the
retained grammar context. Outer role need not agree with its row kind. -/
lemma SequenceItemContext.child_source {sc parent child parentSlot slot start}
    {prior leading : List Event}
    (context : SequenceItemContext sc parent child parentSlot slot leading)
    (original : SeqSlotPair start parentSlot prior sc parent)
    (nonnegative : 0 ≤ sc.indents[child].column)
    (ordered : width sc parent ≤ width sc child)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc parent) :
    SeqSlotPair start slot (prior++leading) sc child := by
  have embed : ∀ ending, SeqFill sc child slot ending → SeqFill sc parent parentSlot ending :=
    fun ending filled => ⟨ending,context.surface ending filled,.nil _ _⟩
  refine ⟨⟨nonnegative,fun ending filled => original.surface.complete ending (embed ending filled),?_,?_⟩,?_⟩
  · intro ending filled column member _
    exact original.surface.resume ending (embed ending filled) column member (bound column member)
  · intro gram future cover filled column member _
    exact original.surface.retain gram future
      (fun c mark lower => cover c mark (by omega))
      (fun ending comments => embed ending (filled ending comments)) column member (bound column member)
  · intro ending events filled
    have item := context.trace ending events filled
    simpa only [List.append_assoc] using original.trace ending (leading++events)
      ⟨ending,leading++events,[],item,.nil _ _,by simp⟩

lemma SequenceItemContext.child_retained {sc parent child parentSlot slot start}
    {prior leading : List Event}
    (context : SequenceItemContext sc parent child parentSlot slot leading)
    (retained : SeqTraceRetain start parentSlot prior sc parent)
    (ordered : width sc parent ≤ width sc child)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc parent) :
    SeqTraceRetain start slot (prior++leading) sc child := by
  intro gram future events cover filled column member _
  have paid := retained gram future (leading++events)
    (fun c mark lower => cover c mark (by omega))
    (fun ending comments =>
      ⟨⟨ending,context.surface ending (filled ending comments).1,.nil _ _⟩,
        ending,leading++events,[],context.trace ending events (filled ending comments).2,.nil _ _,by simp⟩)
    column member (bound column member)
  simpa only [List.append_assoc] using paid

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
