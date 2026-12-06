module
public import OwnerMapPrefix
public import OwnerRowGeometry
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction

/- A sequence grammar obligation at an actual row width.  The selected row
   may be a mapping row: the source dash/implicit-value embedding, not a
   copied mode flag or the row kind, establishes this completion shape. -/
def SeqFill (sc : ScannerState) (level : Fin sc.indents.size) (slot ending : SurfPos) : Prop :=
  ∃ value, SBlockIndented (width sc level) .blockIn slot value ∧
    SCompactSeqTail (width sc level) value ending

structure SeqSlot (start slot : SurfPos) (sc : ScannerState)
    (level : Fin sc.indents.size) : Prop where
  nonnegative : 0 ≤ sc.indents[level].column
  complete : ∀ e, SeqFill sc level slot e → SLYamlStream start e
  resume : ∀ e, SeqFill sc level slot e →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → ExplValueLine start column e
  retain : ∀ gram future,
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols future,
      column ≤ width sc level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
    (∀ e, SSLComments gram e → SeqFill sc level slot e) →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → Owner start gram future column

lemma SeqSlot.reindex {start slot : SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : SeqSlot start slot before oldLevel)
    (row : after.indents[newLevel] = before.indents[oldLevel])
    (survives : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ≤ width after newLevel → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    SeqSlot start slot after newLevel := by
  have widths : width after newLevel = width before oldLevel := by simp only [width,row]
  have fills : ∀ e, SeqFill after newLevel slot e ↔ SeqFill before oldLevel slot e := by
    intro e
    simp only [SeqFill,widths]
  refine ⟨by simpa only [row] using source.nonnegative,
    fun e fill => source.complete e ((fills e).mp fill),?_,?_⟩
  · intro e fill column member bound
    exact source.resume e ((fills e).mp fill) column (survives column member bound) (widths ▸ bound)
  · intro gram future cover fill column member bound
    exact source.retain gram future
      (fun x marked below => survives x (cover x marked (widths.symm ▸ below)) (widths.symm ▸ below))
      (fun e comments => (fills e).mp (fill e comments)) column
      (survives column member bound) (widths ▸ bound)

lemma implicit_sequence_entry {sc : ScannerState} {mapping : Fin sc.indents.size}
    {key colon value line dash slot e : SurfPos} (parsed : SImplicitKey key colon)
    (delimiter : GLit ':' colon value) (comments : SSLComments value line)
    (indent : SIndent (width sc mapping) line dash) (dashToken : GLit '-' dash slot)
    (safe : GNot SNsChar slot) (filled : SeqFill sc mapping slot e) :
    SBlockMapEntry (width sc mapping) key e := by
  obtain ⟨v,item,tail⟩ := filled
  have entries := SBlockSeqEntries_of_compactTail indent dashToken safe item tail
  have node : SBlockNode (width sc mapping+1) .blockOut value e :=
    .blockSeq _ _ 0 value value line e (.none _) comments (by simpa [seqSpaces] using entries)
  exact .implicitKeyNode _ _ _ _ _ parsed delimiter node

lemma implicit_sequence_embed {sc : ScannerState} {parent mapping : Fin sc.indents.size}
    {p first key colon value line dash slot e : SurfPos}
    (opening : MapOpening sc parent mapping p first)
    (history : MapPrefix sc mapping first key) (parsed : SImplicitKey key colon)
    (delimiter : GLit ':' colon value) (comments : SSLComments value line)
    (indent : SIndent (width sc mapping) line dash) (dashToken : GLit '-' dash slot)
    (safe : GNot SNsChar slot) (filled : SeqFill sc mapping slot e) : Fill sc parent p e :=
  opening.embed (history.complete
    (implicit_sequence_entry parsed delimiter comments indent dashToken safe filled) (.nil _ _))

/-- Original outer parent -> real implicit key/value -> indentless sequence
    entry and arbitrary sequence tail.  All queried ancestor columns come
    from the current marks and actual adjacent-row geometry. -/
lemma implicit_value_indentless {start p first key colon value line dash slot : SurfPos}
    {sc : ScannerState} {parent mapping : Fin sc.indents.size}
    (original : ParentSlot start p sc parent) (opening : MapOpening sc parent mapping p first)
    (history : MapPrefix sc mapping first key) (parsed : SImplicitKey key colon)
    (delimiter : GLit ':' colon value) (comments : SSLComments value line)
    (indent : SIndent (width sc mapping) line dash) (dashToken : GLit '-' dash slot)
    (safe : GNot SNsChar slot)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : mapping.val = parent.val+1)
    (unmarked : width sc mapping ∉ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    SeqSlot start slot sc mapping := by
  have embed : ∀ e, SeqFill sc mapping slot e → Fill sc parent p e :=
    fun _ filled => implicit_sequence_embed opening history parsed delimiter comments indent dashToken safe filled
  have ancestors := adjacent_value_ancestors mono adjacent unmarked
  refine ⟨?_,fun e filled => original.complete e (embed e filled),?_,?_⟩
  · have := opening.deeper
    unfold width at this
    omega
  · intro e filled column mark bound
    exact original.resume e (embed e filled) column mark (ancestors column mark bound)
  · intro gram future cover filled column mark bound
    exact original.retain gram future
      (fun x marked lower => cover x marked (Nat.le_trans lower (Nat.le_of_lt opening.deeper)))
      (fun e ws => embed e (filled e ws)) column mark (ancestors column mark bound)

lemma SeqSlot.owners {start slot gram : SurfPos} {sc : ScannerState} {level : Fin sc.indents.size}
    (source : SeqSlot start slot sc level)
    (top : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level)
    (filled : ∀ e, SSLComments gram e → SeqFill sc level slot e) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, Owner start gram sc column :=
  fun column mark => source.retain gram sc (fun _ member _ => member) filled column mark (top column mark)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
