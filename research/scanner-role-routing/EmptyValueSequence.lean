import FlowValueHistory
import SequenceOriginalSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.NodeProduction
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- An empty implicit key can be followed by an indentless sequence.
    This embeds the ACTUAL implicit value domain; no over-strong explicit
    ParentSlot is manufactured. Original proper ancestors retain their
    arbitrary future mapping tails. -/
lemma MapSource.empty_value_indentless {start first colon value line dash slot : SurfPos}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSource start first sc level)
    (history : MapPrefix sc level first colon) (token : GLit ':' colon value)
    (comments : SSLComments value line) (indent : SIndent (width sc level) line dash)
    (dashToken : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (unmarked : width sc level ∉ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    SeqSlot start slot sc level := by
  have entry : ∀ ending, SeqFill sc level slot ending → SBlockMapEntry (width sc level) colon ending := by
    intro ending filled
    obtain ⟨mid,item,tail⟩ := filled
    have entries := SBlockSeqEntries_of_compactTail indent dashToken safe item tail
    have node : SBlockNode (width sc level+1) .blockOut value ending :=
      .blockSeq _ _ 0 value value line ending (.none _) comments (by simpa [seqSpaces] using entries)
    exact .emptyKeyNode _ _ _ _ token node
  have strict : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → column < width sc level := by
    intro column marked bound
    have different : column ≠ width sc level := by intro same; exact unmarked (same ▸ marked)
    omega
  refine ⟨source.nonnegative,?_,?_,?_⟩
  · intro ending filled
    exact source.complete ending (history.complete (entry ending filled) (.nil _ _))
  · intro ending filled column marked bound
    exact source.resume ending (history.complete (entry ending filled) (.nil _ _))
      column marked (strict column marked bound)
  · intro gram future cover filled column marked bound
    exact source.retain gram future (fun x member below => cover x member (Nat.le_of_lt below))
      (fun ending ws => history.complete (entry ending (filled ending ws)) (.nil _ _))
      column marked (strict column marked bound)

/-- The exact pendingBlock.h_kslot payload for this newly paid branch. -/
lemma MapSource.empty_value_pending_block {start first colon value line dash slot : SurfPos}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSource start first sc level)
    (history : MapPrefix sc level first colon) (token : GLit ':' colon value)
    (comments : SSLComments value line) (indent : SIndent (width sc level) line dash)
    (dashToken : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (unmarked : width sc level ∉ L4YAML.Proofs.RegisterWitness.markedCols sc)
    (top : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      ∀ mid, SBlockIndented (width sc level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending :=
  (source.empty_value_indentless history token comments indent dashToken safe unmarked).pending_block_pack top

/-- The matching pendingBlockContent.h_kslot payload after a produced item. -/
lemma MapSource.empty_value_pending_content {start first colon value line dash slot gram : SurfPos}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSource start first sc level)
    (history : MapPrefix sc level first colon) (token : GLit ':' colon value)
    (comments : SSLComments value line) (indent : SIndent (width sc level) line dash)
    (dashToken : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (unmarked : width sc level ∉ L4YAML.Proofs.RegisterWitness.markedCols sc)
    (top : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level)
    (item : ∀ mid, SSLComments gram mid → SBlockIndented (width sc level) .blockIn slot mid) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending :=
  (source.empty_value_indentless history token comments indent dashToken safe unmarked).pending_content_pack top item

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
