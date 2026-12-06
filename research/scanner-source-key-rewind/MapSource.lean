module
public import QuestionAncestorTransport
public import SequenceMapPrefix
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum

/-- Original whole-map context. Its own question is deliberately not fixed:
    completed entry history will select the next question's source position.
    Proper-ancestor owners remain tied to current marks and a real row. -/
structure MapSource (start first : SurfPos) (sc : ScannerState)
    (level : Fin sc.indents.size) : Prop where
  nonnegative : 0 ≤ sc.indents[level].column
  complete : ∀ e, SCompactMap (width sc level) first e → SLYamlStream start e
  resume : ∀ e, SCompactMap (width sc level) first e →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc level → ExplValueLine start column e
  retain : ∀ gram future,
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols future,
      column < width sc level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
    (∀ e, SSLComments gram e → SCompactMap (width sc level) first e) →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc level → Owner start gram future column

lemma MapSource.of_parent {start p first : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : ParentSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapSource start first sc child := by
  have ancestors := adjacent_ancestors mono adjacent
  refine ⟨?_,fun e body => original.complete e (opening.embed body),?_,?_⟩
  · have := opening.deeper; unfold width at this; omega
  · intro e body column mark below
    exact original.resume e (opening.embed body) column mark (ancestors column mark below)
  · intro gram future cover body column mark below
    exact original.retain gram future
      (fun x member lower => cover x member (Nat.lt_of_le_of_lt lower opening.deeper))
      (fun e ws => opening.embed (body e ws)) column mark (ancestors column mark below)

lemma MapSource.of_sequence {start p first : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : SeqSlot start p sc parent) (opening : MapOpening sc parent child p first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapSource start first sc child := by
  have ancestors := adjacent_ancestors mono adjacent
  refine ⟨?_,fun e body => original.complete e (opening.seqEmbed body),?_,?_⟩
  · have := opening.deeper; unfold width at this; omega
  · intro e body column mark below
    exact original.resume e (opening.seqEmbed body) column mark (ancestors column mark below)
  · intro gram future cover body column mark below
    exact original.retain gram future
      (fun x member lower => cover x member (Nat.lt_of_le_of_lt lower opening.deeper))
      (fun e ws => opening.seqEmbed (body e ws)) column mark (ancestors column mark below)

lemma MapSource.root {start land first : SurfPos} {sc : ScannerState} {level : Fin sc.indents.size}
    (nonnegative : 0 ≤ sc.indents[level].column)
    (noAncestor : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc level → False)
    (zero : land.col = 0) (hprefix : GStar SLDocumentPrefix start land)
    (indent : SIndent (width sc level) land first) : MapSource start first sc level := by
  refine ⟨nonnegative,?_,?_,?_⟩
  · intro e body
    cases body with
    | mk _ _ _ _ entry tail => exact (nodocMapRouteF zero hprefix indent _ entry _ tail).close
  · intro e body column mark below
    exact (noAncestor column mark below).elim
  · intro gram future cover body column mark below
    exact (noAncestor column mark below).elim

lemma MapSource.reindex {start first : SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : MapSource start first before oldLevel)
    (row : after.indents[newLevel] = before.indents[oldLevel])
    (survives : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column < width after newLevel → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    MapSource start first after newLevel := by
  have widths : width after newLevel = width before oldLevel := by simp only [width,row]
  refine ⟨by simpa only [row] using source.nonnegative,
    fun e body => source.complete e (widths ▸ body),?_,?_⟩
  · intro e body column mark below
    exact source.resume e (widths ▸ body) column (survives column mark below) (widths ▸ below)
  · intro gram future cover body column mark below
    exact source.retain gram future
      (fun x member bound => survives x (cover x member (widths.symm ▸ bound)) (widths.symm ▸ bound))
      (fun e ws => widths ▸ body e ws) column (survives column mark below) (widths ▸ below)

/-- Preprocessing can clear the old own mark or unwind deeper rows. For a
    surviving source row the real transition supplies all mark survival. -/
lemma MapSource.preprocess {start first : SurfPos} {before after : ScannerState} {c : Char}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : MapSource start first before oldLevel)
    (step : scanNextToken_preprocess before = .ok (some (after,c)))
    (row : after.indents[newLevel] = before.indents[oldLevel]) :
    MapSource start first after newLevel := by
  apply source.reindex row
  intro column mark _
  exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols step
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem mark

/-- Unlike a leaf question slot, the original map context survives an own
    mark replacement at the same width. Only its proper ancestors are read. -/
lemma MapSource.scanKey {start first : SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : MapSource start first before oldLevel)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : newLevel.val = oldLevel.val) (bound : width before oldLevel ≤ before.col) :
    MapSource start first after newLevel := by
  have actual := scanKey_existing_row block step oldLevel.val oldLevel.isLt
  have current : after.indents[newLevel.val]? = some before.indents[oldLevel] :=
    (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
  rw [Array.getElem?_eq_getElem newLevel.isLt] at current
  have row : after.indents[newLevel] = before.indents[oldLevel] := Option.some.inj current
  apply source.reindex row
  intro column mark below
  have widths : width after newLevel = width before oldLevel := by simp only [width,row]
  exact scanKey_ancestor_survival block step slots base top column mark (by omega)

lemma MapSource.question {start first question slot : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} (source : MapSource start first sc level)
    (mapping : sc.indents[level].isSequence = false)
    (history : MapPrefix sc level first question) (token : GLit '?' question slot) :
    ParentSlot start slot sc level := by
  have key : ∀ e, Fill sc level slot e → SBlockIndented (width sc level) .blockOut slot e := by
    intro e fill
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
  have entries := fun e (fill : Fill sc level slot e) =>
    SBlockMapEntry.explicitEmpty _ _ _ _ token (key e fill)
  refine ⟨source.nonnegative,?_,?_,?_⟩
  · intro e fill
    exact source.complete e (history.complete (entries e fill) (.nil _ _))
  · intro e fill column mark bound
    by_cases own : column = width sc level
    · subst column
      intro i c ind colon v value
      exact ResumeFrames.one (fun ending tail => source.complete ending
        (history.complete (.explicit _ _ _ _ _ _ _ token (key e fill) ind colon value) tail))
    · exact source.resume e (history.complete (entries e fill) (.nil _ _)) column mark
        (Nat.lt_of_le_of_ne bound own)
  · intro gram future cover fill column mark bound
    by_cases own : column = width sc level
    · subst column
      refine ⟨question,slot,token,fun e ws => key e (fill e ws),
        fun v entry e tail => source.complete e (history.complete entry tail),?_⟩
      intro older marked below v entry e tail
      exact source.resume e (history.complete entry tail) older
        (cover older marked (Nat.le_of_lt below)) below
    · exact source.retain gram future
        (fun x marked below => cover x marked (Nat.le_of_lt below))
        (fun e ws => history.complete (entries e (fill e ws)) (.nil _ _)) column mark
        (Nat.lt_of_le_of_ne bound own)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
