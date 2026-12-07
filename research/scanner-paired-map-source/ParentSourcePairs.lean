import MapSourcePair
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Trace twin of the existing Fill obligation, read from the actual row
    kind. The sequence tail is part of the obligation, not a second stack. -/
def TraceFill (sc : ScannerState) (level : Fin sc.indents.size)
    (slot ending : SurfPos) (events : List Event) : Prop :=
  if sc.indents[level].isSequence then
    ∃ value first rest, TBlockIndented (width sc level) .blockIn slot value first ∧
      TCompactSeqTail (width sc level) value ending rest ∧ events = first ++ rest
  else TBlockIndented (width sc level) .blockOut slot ending events

structure ParentSlotPair (start slot : SurfPos) (prior : List Event)
    (sc : ScannerState) (level : Fin sc.indents.size) : Prop where
  surface : ParentSlot start slot sc level
  trace : ∀ ending events, TraceFill sc level slot ending events →
    TLYamlStream start ending (prior ++ events)

lemma trace_fill_one {sc : ScannerState} {level : Fin sc.indents.size}
    {slot ending : SurfPos} {events : List Event}
    (node : TBlockIndented (width sc level)
      (if sc.indents[level].isSequence then .blockIn else .blockOut) slot ending events) :
    TraceFill sc level slot ending events := by
  unfold TraceFill
  split
  · rename_i sequence
    refine ⟨ending,events,[],?_,.nil _ _,by simp⟩
    simpa only [ite_eq_left sequence] using node
  · rename_i mapping
    simpa only [ite_eq_right mapping] using node

lemma MapOpening.trace_embed {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first ending : SurfPos} {events : List Event}
    (opening : MapOpening sc parent child slot first)
    (entries : TCompactMap (width sc child) first ending events) :
    TraceFill sc parent slot ending events := by
  apply trace_fill_one
  cases opening with
  | compact widths indent =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ _ indent entries
  | landed fits comments indent =>
    exact .node _ _ _ _ _ (compactMap_to_blockNode fits comments indent entries)

/-- The same actual question constructs BOTH parent continuations from
    its original map pair and completed history. -/
lemma MapSourcePair.question_parent_pair {start first question slot : SurfPos} {prior past : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSourcePair start first prior sc level)
    (mapping : sc.indents[level].isSequence = false)
    (surface : MapPrefix sc level first question)
    (trace : TMapPrefix (width sc level) first question past)
    (token : GLit '?' question slot) : ParentSlotPair start slot (prior ++ past) sc level := by
  have parent := source.question_parent mapping surface trace token
  refine ⟨parent.1,?_⟩
  intro e events fill
  have key : TBlockIndented (width sc level) .blockOut slot e events := by
    simpa only [TraceFill,mapping,Bool.false_eq_true,↓reduceIte] using fill
  exact parent.2 e events key

/-- Creating a deeper map consumes the paired active parent, and creates
    both original child contexts with the SAME source/event prefix. -/
lemma MapSourcePair.of_parent {start slot first : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (source : ParentSlotPair start slot prior sc parent)
    (opening : MapOpening sc parent child slot first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapSourcePair start first prior sc child :=
  ⟨MapSource.of_parent source.surface opening mono adjacent,
    fun e events body => source.trace e events (opening.trace_embed body)⟩

lemma ParentSlotPair.scanKey {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : ParentSlotPair start slot prior before old)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : next.val = old.val) (proper : width before old < before.col) :
    ParentSlotPair start slot prior after next := by
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[next] = before.indents[old] := by
    have found : after.indents[next.val]? = some before.indents[old] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem next.isLt] at found
    exact Option.some.inj found
  have widths : width after next = width before old := by simp only [width,row]
  refine ⟨source.surface.scanKey block step slots base top sameIndex proper,?_⟩
  intro e events fill
  apply source.trace e events
  simpa only [TraceFill,row,widths] using fill

lemma ParentSlotPair.preprocess {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {c : Char}
    {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : ParentSlotPair start slot prior before old)
    (step : scanNextToken_preprocess before = .ok (some (after,c)))
    (row : after.indents[next] = before.indents[old]) : ParentSlotPair start slot prior after next := by
  have widths : width after next = width before old := by simp only [width,row]
  refine ⟨source.surface.reindex row ?_,?_⟩
  · intro column member _
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member
  · intro e events fill
    apply source.trace e events
    simpa only [TraceFill,row,widths] using fill

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
