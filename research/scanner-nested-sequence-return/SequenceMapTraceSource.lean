import OriginalSequenceHistory
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.NodeProduction
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Open sequence-item hole,with every enclosing sequence tail still open.
The mapping's own tail belongs to entries;no outer nil tail is chosen. -/
lemma MapOpening.sequence_item {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first ending : SurfPos} (opening : MapOpening sc parent child slot first)
    (entries : SCompactMap (width sc child) first ending) :
    SBlockIndented (width sc parent) .blockIn slot ending := by
  cases opening with
  | compact widths indent =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ indent entries
  | landed fits comments indent =>
    cases entries with
    | mk _ _ _ _ entry tail =>
      exact .node _ _ _ _ (nestedBlockMap fits comments
        (SBlockMapEntries_of_compactTail indent entry tail))

lemma MapOpening.trace_sequence_item {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first ending : SurfPos} {events : List Event}
    (opening : MapOpening sc parent child slot first)
    (entries : TCompactMap (width sc child) first ending events) :
    TBlockIndented (width sc parent) .blockIn slot ending events := by
  cases opening with
  | compact widths indent =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ _ indent entries
  | landed fits comments indent =>
    exact .node _ _ _ _ _ (compactMap_to_blockNode fits comments indent entries)

/-- Composition into OPEN outer frames. This operator never closes an
outer sequence tail;the actual producer supplies its before-state route. -/
lemma MapOpening.sequence_frames {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first : SurfPos} {target : SurfPos → Prop} {path : List L4YAML.Proofs.IndentStackCover.FrameLevel}
    (opening : MapOpening sc parent child slot first)
    (route : ∀ ending, SBlockIndented (width sc parent) .blockIn slot ending → KeyFrames target path ending) :
    ∀ ending, SCompactMap (width sc child) first ending → KeyFrames target path ending :=
  fun ending entries => route ending (opening.sequence_item entries)

lemma MapOpening.trace_sequence_frames {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first : SurfPos} {leading : List Event} {target : SurfPos → List Event → Prop}
    {path : List L4YAML.Proofs.IndentStackCover.FrameLevel}
    (opening : MapOpening sc parent child slot first)
    (route : ∀ ending events, TBlockIndented (width sc parent) .blockIn slot ending events →
      TResumeFrames target path ending (leading++events)) :
    ∀ ending events, TCompactMap (width sc child) first ending events →
      TResumeFrames target path ending (leading++events) :=
  fun ending events entries => route ending events (opening.trace_sequence_item entries)

/-- Trace twin of the already qualified seqEmbed. The parent is the
established SEQUENCE ROLE,independent of its physical row kind. -/
lemma MapOpening.traceSeqEmbed {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first ending : SurfPos} {events : List Event}
    (opening : MapOpening sc parent child slot first)
    (entries : TCompactMap (width sc child) first ending events) :
    TraceSeqFill sc parent slot ending events := by
  refine ⟨ending,events,[],?_,.nil _ _,by simp⟩
  cases opening with
  | compact widths indent =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ _ indent entries
  | landed fits comments indent =>
    exact .node _ _ _ _ _ (compactMap_to_blockNode fits comments indent entries)

/-- The SAME current sequence source supplies BOTH original whole-map
contexts for the freshly created mapping,including mapping-kind sequence
roles. No independent surface/trace context is selected. -/
lemma SeqSlotPair.map_child_source {start slot first : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (source : SeqSlotPair start slot prior sc parent)
    (opening : MapOpening sc parent child slot first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapSourcePair start first prior sc child :=
  ⟨MapSource.of_sequence source.surface opening mono adjacent,
    fun ending events entries => source.trace ending events (opening.traceSeqEmbed entries)⟩

/-- A new map's proper-ancestor ownership is PRODUCED from the same
original sequence certificate. MapTraceRetain.question subsequently pays
the NEW mapping's own marked key and recursive original ancestry. -/
lemma SeqTraceRetain.map {start slot first : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (retained : SeqTraceRetain start slot prior sc parent)
    (opening : MapOpening sc parent child slot first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapTraceRetain start first prior sc child := by
  have ancestors := adjacent_ancestors mono adjacent
  intro gram future events cover filled column marked below
  apply retained gram future events ?_
    (fun ending comments => ⟨opening.seqEmbed (filled ending comments).1,opening.traceSeqEmbed (filled ending comments).2⟩)
    column marked (ancestors column marked below)
  intro c member lower
  exact cover c member (Nat.lt_of_le_of_lt lower opening.deeper)

lemma SeqSlotPair.scanKey {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (source : SeqSlotPair start slot prior before old)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : level.val = old.val) (proper : width before old < before.col) :
    SeqSlotPair start slot prior after level := by
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[level] = before.indents[old] := by
    have found : after.indents[level.val]? = some before.indents[old] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem level.isLt] at found
    exact Option.some.inj found
  have widths : width after level = width before old := by simp only [width,row]
  exact ⟨source.surface.scanKey block step slots base top sameIndex proper,
    fun ending events filled => source.trace ending events (by simpa only [TraceSeqFill,widths] using filled)⟩

lemma SeqTraceRetain.scanKey {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (retained : SeqTraceRetain start slot prior before old)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : level.val = old.val) (proper : width before old < before.col) :
    SeqTraceRetain start slot prior after level := by
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[level] = before.indents[old] := by
    have found : after.indents[level.val]? = some before.indents[old] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem level.isLt] at found
    exact Option.some.inj found
  have widths : width after level = width before old := by simp only [width,row]
  apply retained.reindex row
  intro c marked below
  exact scanKey_ancestor_survival block step slots base top c marked (by omega)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
