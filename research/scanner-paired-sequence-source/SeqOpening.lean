import SeqSlotPair
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Typed source geometry at the actual parent and sequence-role rows.
    Landed block-out sequences may share the mapping parent's column. -/
inductive SeqOpening (sc : ScannerState) (parent child : Fin sc.indents.size)
    (parentSlot : SurfPos) : SurfPos → Prop where
  | compact {offset dash} : width sc child = width sc parent+1+offset →
      SIndent offset parentSlot dash → SeqOpening sc parent child parentSlot dash
  | landed {line dash} :
      seqSpaces (width sc parent+1) (if sc.indents[parent].isSequence then .blockIn else .blockOut) ≤ width sc child →
      SSLComments parentSlot line → SIndent (width sc child) line dash →
      SeqOpening sc parent child parentSlot dash

lemma SeqOpening.parent_le_child {sc parent child parentSlot dash}
    (opening : SeqOpening sc parent child parentSlot dash) : width sc parent ≤ width sc child := by
  cases opening with
  | compact widths _ => omega
  | landed fits _ _ =>
    split at fits <;> simp only [seqSpaces] at fits <;> omega

lemma SeqOpening.embed {sc parent child parentSlot dash slot ending}
    (opening : SeqOpening sc parent child parentSlot dash)
    (token : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (fill : SeqFill sc child slot ending) : Fill sc parent parentSlot ending := by
  obtain ⟨value,item,tail⟩ := fill
  apply one
  cases opening with
  | compact widths indent =>
    exact .compactSeq _ _ _ _ _ _ indent (widths ▸ SCompactSeq.mk _ _ _ _ _ token safe item tail)
  | landed fits comments indent =>
    have entries := SBlockSeqEntries_of_compactTail indent token safe item tail
    have shift : seqSpaces (width sc parent+1)
        (if sc.indents[parent].isSequence then .blockIn else .blockOut)+
        (width sc child-seqSpaces (width sc parent+1)
          (if sc.indents[parent].isSequence then .blockIn else .blockOut)) = width sc child := by omega
    exact .node _ _ _ _ (.blockSeq _ _ _ _ _ _ _ (.none _) comments (shift.symm ▸ entries))

lemma SeqOpening.trace_embed {sc parent child parentSlot dash slot ending events}
    (opening : SeqOpening sc parent child parentSlot dash)
    (token : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (fill : TraceSeqFill sc child slot ending events) : TraceFill sc parent parentSlot ending events := by
  obtain ⟨value,first,rest,item,tail,rfl⟩ := fill
  apply trace_fill_one
  cases opening with
  | compact widths indent =>
    exact .compactSeq _ _ _ _ _ _ _ indent (widths ▸ TCompactSeq.mk _ _ _ _ _ _ _ token safe item tail)
  | landed fits comments indent =>
    have entries := StreamBridge.seqEntries_of_tail indent token safe item tail
    have shift : seqSpaces (width sc parent+1)
        (if sc.indents[parent].isSequence then .blockIn else .blockOut)+
        (width sc child-seqSpaces (width sc parent+1)
          (if sc.indents[parent].isSequence then .blockIn else .blockOut)) = width sc child := by omega
    exact .node _ _ _ _ _ (.blockSeq _ _ _ _ _ _ _ [] (first ++ rest) (.none _) comments (shift.symm ▸ entries))

/-- The same original paired parent closes an arbitrary remaining sequence
    tail. The actual mark bound is a scanner projection, not a new owner. -/
lemma ParentSlotPair.sequence_source {start parentSlot dash slot : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (original : ParentSlotPair start parentSlot prior sc parent)
    (opening : SeqOpening sc parent child parentSlot dash)
    (token : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (nonnegative : 0 ≤ sc.indents[child].column)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc parent) :
    SeqSlotPair start slot prior sc child := by
  have embed := fun ending (fill : SeqFill sc child slot ending) => opening.embed token safe fill
  have fits := opening.parent_le_child
  refine ⟨⟨nonnegative,fun ending fill => original.surface.complete ending (embed ending fill),?_,?_⟩,?_⟩
  · intro ending fill column member _
    exact original.surface.resume ending (embed ending fill) column member (bound column member)
  · intro gram future cover fill column member _
    exact original.surface.retain gram future
      (fun c marked lower => cover c marked (by omega))
      (fun ending comments => embed ending (fill ending comments)) column member (bound column member)
  · intro ending events fill
    exact original.trace ending events (opening.trace_embed token safe fill)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
