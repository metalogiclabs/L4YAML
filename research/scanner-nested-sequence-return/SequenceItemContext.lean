import SequenceTailAdvance
import SeqOpening
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The parent is a sequence ROLE: blockIn even for a mapping-kind row. -/
inductive SequenceItemOpening (sc : ScannerState) (parent child : Fin sc.indents.size)
    (parentSlot : SurfPos) : SurfPos → Prop where
  | compact {offset dash} : width sc child = width sc parent+1+offset →
      SIndent offset parentSlot dash → SequenceItemOpening sc parent child parentSlot dash
  | landed {line dash} : width sc parent+1 ≤ width sc child →
      SSLComments parentSlot line → SIndent (width sc child) line dash →
      SequenceItemOpening sc parent child parentSlot dash

/-- Retain the grammar context needed to reconstruct the enclosing ORIGINAL
item,including its exact accumulated event prefix. No copied row stack. -/
structure SequenceItemContext (sc : ScannerState) (parent child : Fin sc.indents.size)
    (parentSlot slot : SurfPos) (past : List Event) : Prop where
  surface : ∀ ending, SeqFill sc child slot ending →
    SBlockIndented (width sc parent) .blockIn parentSlot ending
  trace : ∀ ending events, TraceSeqFill sc child slot ending events →
    TBlockIndented (width sc parent) .blockIn parentSlot ending (past++events)

lemma SequenceItemOpening.context {sc parent child parentSlot dash slot}
    (opening : SequenceItemOpening sc parent child parentSlot dash)
    (token : GLit '-' dash slot) (safe : GNot SNsChar slot) :
    SequenceItemContext sc parent child parentSlot slot [] := by
  constructor
  · intro ending filled
    obtain ⟨value,item,tail⟩ := filled
    cases opening with
    | compact widths indent =>
      exact .compactSeq _ _ _ _ _ _ indent (widths ▸ SCompactSeq.mk _ _ _ _ _ token safe item tail)
    | landed fits comments indent =>
      have entries := SBlockSeqEntries_of_compactTail indent token safe item tail
      have shift : seqSpaces (width sc parent+1) .blockIn+
          (width sc child-seqSpaces (width sc parent+1) .blockIn) = width sc child := by
        simp only [seqSpaces]; omega
      exact .node _ _ _ _ (.blockSeq _ _ _ _ _ _ _ (.none _) comments (shift.symm ▸ entries))
  · intro ending events filled
    obtain ⟨value,head,rest,item,tail,rfl⟩ := filled
    cases opening with
    | compact widths indent =>
      simpa only [List.nil_append] using
        TBlockIndented.compactSeq _ _ _ _ _ _ _ indent (widths ▸ TCompactSeq.mk _ _ _ _ _ _ _ token safe item tail)
    | landed fits comments indent =>
      have entries := StreamBridge.seqEntries_of_tail indent token safe item tail
      have shift : seqSpaces (width sc parent+1) .blockIn+
          (width sc child-seqSpaces (width sc parent+1) .blockIn) = width sc child := by
        simp only [seqSpaces]; omega
      simpa only [List.nil_append] using
        TBlockIndented.node _ _ _ _ _ (.blockSeq _ _ _ _ _ _ _ [] (head++rest) (.none _) comments (shift.symm ▸ entries))

/-- Compose the completed ORIGINAL inner item into the SAME enclosing
grammar context; both accumulated prefixes and future tails are arbitrary. -/
lemma SequenceItemContext.following_dash {sc parent child parentSlot oldSlot line dash slot}
    {leading past : List Event}
    (context : SequenceItemContext sc parent child parentSlot oldSlot leading)
    (itemS : SBlockIndented (width sc child) .blockIn oldSlot line)
    (itemT : TBlockIndented (width sc child) .blockIn oldSlot line past)
    (indent : SIndent (width sc child) line dash) (token : GLit '-' dash slot) (safe : GNot SNsChar slot) :
    SequenceItemContext sc parent child parentSlot slot (leading++past) := by
  have embed := sequence_prepend_fills itemS itemT indent token safe
  constructor
  · intro ending filled
    exact context.surface ending (embed.1 ending filled)
  · intro ending events filled
    simpa only [List.append_assoc] using context.trace ending (past++events) (embed.2 ending events filled)

lemma SequenceItemContext.reindex {before after : ScannerState}
    {parent child : Fin before.indents.size} {newParent newChild : Fin after.indents.size}
    {parentSlot slot : SurfPos} {past : List Event}
    (context : SequenceItemContext before parent child parentSlot slot past)
    (parentRow : after.indents[newParent] = before.indents[parent])
    (childRow : after.indents[newChild] = before.indents[child]) :
    SequenceItemContext after newParent newChild parentSlot slot past := by
  constructor
  · intro ending filled
    have old : SeqFill before child slot ending := by
      simpa only [SeqFill,width,childRow] using filled
    simpa only [width,parentRow] using context.surface ending old
  · intro ending events filled
    have old : TraceSeqFill before child slot ending events := by
      simpa only [TraceSeqFill,width,childRow] using filled
    simpa only [width,parentRow] using context.trace ending events old

/-- The actual final inner item and nil inner tail reconstruct the OUTER
item,which can then pay its original enclosing continuation. -/
lemma SequenceItemContext.completed {sc parent child parentSlot slot line}
    {leading past : List Event}
    (context : SequenceItemContext sc parent child parentSlot slot leading)
    (itemS : SBlockIndented (width sc child) .blockIn slot line)
    (itemT : TBlockIndented (width sc child) .blockIn slot line past) :
    SBlockIndented (width sc parent) .blockIn parentSlot line ∧
      TBlockIndented (width sc parent) .blockIn parentSlot line (leading++past) := by
  exact ⟨context.surface line ⟨line,itemS,.nil _ _⟩,
    context.trace line past ⟨line,past,[],itemT,.nil _ _,by simp⟩⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
