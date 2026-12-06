module
public import IndentlessSequenceSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction

/-- Read the parent as its proven sequence-entry obligation, even when its
    actual row kind is mapping. The full B must keep the enclosing sequence
    and map origins/history for later returns, not only this leaf capsule. -/
lemma MapOpening.seqEmbed {sc parent child p first e}
    (opening : MapOpening sc parent child p first)
    (entries : SCompactMap (width sc child) first e) : SeqFill sc parent p e := by
  refine ⟨e,?_,.nil _ _⟩
  cases opening with
  | compact widths ind =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ ind entries
  | landed fits ws ind =>
    cases entries with
    | mk _ _ _ _ entry tail =>
      exact .node _ _ _ _ (nestedBlockMap fits ws (SBlockMapEntries_of_compactTail ind entry tail))

lemma SeqSlot.throughMapPrefixQuestion {start p first question slot : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : SeqSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (mapping : sc.indents[child].isSequence = false)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1)
    (history : MapPrefix sc child first question) (token : GLit '?' question slot) :
    ParentSlot start slot sc child := by
  have embed := fun v (entry : SBlockMapEntry (width sc child) question v)
      e (tail : SCompactMapTail (width sc child) v e) => opening.seqEmbed (history.complete entry tail)
  have key : ∀ e, Fill sc child slot e → SBlockIndented (width sc child) .blockOut slot e := by
    intro e fill
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
  have ancestors := adjacent_ancestors mono adjacent
  refine ⟨?_,?_,?_,?_⟩
  · have := opening.deeper
    unfold width at this
    omega
  · intro e fill
    exact original.complete e (embed e (.explicitEmpty _ _ _ _ token (key e fill)) e (.nil _ _))
  · intro e fill column mark bound
    by_cases own : column = width sc child
    · subst column
      intro i c ind colon v value
      exact ResumeFrames.one (fun ending tail => original.complete ending
        (embed v (.explicit _ _ _ _ _ _ _ token (key e fill) ind colon value) ending tail))
    · exact original.resume e (embed e (.explicitEmpty _ _ _ _ token (key e fill)) e (.nil _ _))
        column mark (ancestors column mark (Nat.lt_of_le_of_ne bound own))
  · intro gram future cover fill column mark bound
    have entries : ∀ e, SSLComments gram e → SBlockMapEntry (width sc child) question e :=
      fun e ws => .explicitEmpty _ _ _ _ token (key e (fill e ws))
    by_cases own : column = width sc child
    · subst column
      refine ⟨question,slot,token,fun e ws => key e (fill e ws),
        fun v entry e tail => original.complete e (embed v entry e tail),?_⟩
      intro older marked below v entry e tail
      have oldMark := cover older marked (Nat.le_of_lt below)
      exact original.resume e (embed v entry e tail) older oldMark (ancestors older oldMark below)
    · have older : column < width sc child := Nat.lt_of_le_of_ne bound own
      exact original.retain gram future
        (fun x marked below => cover x marked (Nat.le_trans below (Nat.le_of_lt opening.deeper)))
        (fun e ws => embed e (entries e ws) e (.nil _ _)) column mark (ancestors column mark older)

lemma SeqSlot.throughMapPrefixValue {start p first question slot keyEnd colon value : SurfPos}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (original : SeqSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (mapping : sc.indents[child].isSequence = false)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1)
    (consumed : width sc child ∉ L4YAML.Proofs.RegisterWitness.markedCols sc)
    (history : MapPrefix sc child first question) (questionToken : GLit '?' question slot)
    (key : SBlockIndented (width sc child) .blockOut slot keyEnd)
    (indent : SIndent (width sc child) keyEnd colon) (colonToken : GLit ':' colon value) :
    ParentSlot start value sc child := by
  have embed : ∀ e, Fill sc child value e → SeqFill sc parent p e := by
    intro e fill
    have node : SBlockIndented (width sc child) .blockOut value e := by
      simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
    exact opening.seqEmbed (history.complete
      (.explicit _ _ _ _ _ _ _ questionToken key indent colonToken node) (.nil _ _))
  have ancestors := adjacent_value_ancestors mono adjacent consumed
  refine ⟨?_,fun e fill => original.complete e (embed e fill),?_,?_⟩
  · have := opening.deeper
    unfold width at this
    omega
  · intro e fill column mark bound
    exact original.resume e (embed e fill) column mark (ancestors column mark bound)
  · intro gram future cover fill column mark bound
    exact original.retain gram future
      (fun x marked below => cover x marked (Nat.le_trans below (Nat.le_of_lt opening.deeper)))
      (fun e ws => embed e (fill e ws)) column mark (ancestors column mark bound)

lemma SeqSlot.map_entry_ancestors {start p first question : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : SeqSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (history : MapPrefix sc child first question)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc child →
      ∀ v, SBlockMapEntry (width sc child) question v →
      ∀ e, SCompactMapTail (width sc child) v e → ExplValueLine start column e := by
  intro column mark below v entry e tail
  exact original.resume e (opening.seqEmbed (history.complete entry tail)) column mark
    (adjacent_ancestors mono adjacent column mark below)

lemma SeqSlot.map_value_ancestors {start p first question slot keyEnd colon value : SurfPos}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (original : SeqSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (history : MapPrefix sc child first question)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1)
    (questionToken : GLit '?' question slot)
    (key : SBlockIndented (width sc child) .blockOut slot keyEnd)
    (indent : SIndent (width sc child) keyEnd colon) (colonToken : GLit ':' colon value) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc child →
      ∀ v, SBlockIndented (width sc child) .blockOut value v →
      ∀ e, SCompactMapTail (width sc child) v e → ExplValueLine start column e := by
  intro column mark below v node e tail
  exact original.map_entry_ancestors opening history mono adjacent column mark below v
    (.explicit _ _ _ _ _ _ _ questionToken key indent colonToken node) e tail

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
