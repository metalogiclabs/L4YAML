import CompletedOriginalOwners
import SeqOpening
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The original explicit key, matching event split and arbitrary remaining
    map context. Unlike a closed stream, this can accept its real colon. -/
def TraceOwner (start gram : SurfPos) (live : List Event) (column : Nat) : Prop :=
  ∃ (question slot : SurfPos) (preEvents keyEvents : List Event),
    GLit '?' question slot ∧
    (∀ mid, SSLComments gram mid → TBlockIndented column .blockOut slot mid keyEvents) ∧
    (∀ ending events, TCompactMap column question ending events →
      TLYamlStream start ending (preEvents ++ events)) ∧ preEvents ++ keyEvents = live

/-- A typed hole keeps the original return certificate for every actual
    eligible mark. Domains below are actual row-width projections; no
    saved ScannerState, copied stack or independent column list is output. -/
def TraceRetain (start : SurfPos) (prior : List Event) (sc : ScannerState)
    (eligible : Nat → Prop) (fill : SurfPos → List Event → Prop) : Prop :=
  ∀ (gram : SurfPos) (future : ScannerState) (events : List Event),
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols future,
      eligible column → column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
    (∀ ending, SSLComments gram ending → fill ending events) →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      eligible column → TraceOwner start gram (prior ++ events) column

/-- Restrict the current mark projection without rebuilding any original
    question, key proof, event split or continuation. -/
lemma TraceRetain.restrict {start : SurfPos} {prior : List Event} {before after : ScannerState}
    {eligible : Nat → Prop} {fill : SurfPos → List Event → Prop}
    (retained : TraceRetain start prior before eligible fill)
    (cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      eligible column → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    TraceRetain start prior after eligible fill := by
  intro gram future events survives filled column marked allowed
  exact retained gram future events
    (fun c member bound => cover c (survives c member bound) bound) filled
    column (cover column marked allowed) allowed

abbrev MapTraceRetain (start first : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column < width sc level) (TCompactMap (width sc level) first)
abbrev ParentTraceRetain (start slot : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column ≤ width sc level) (TraceFill sc level slot)
abbrev SeqTraceRetain (start slot : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column ≤ width sc level) (TraceSeqFill sc level slot)

lemma MapTraceRetain.root {start first : SurfPos} {prior : List Event} {sc : ScannerState}
    {level : Fin sc.indents.size}
    (noAncestor : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc level → False) :
    MapTraceRetain start first prior sc level := by
  intro gram future events cover filled column marked below
  exact (noAncestor column marked below).elim

/-- Question construction pays the OWN original trace owner; proper
    ancestors come from the same original map's retained certificate. -/
lemma MapTraceRetain.question {start question slot : SurfPos} {prior : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSourcePair start question prior sc level)
    (retained : MapTraceRetain start question prior sc level)
    (mapping : sc.indents[level].isSequence = false)
    (token : GLit '?' question slot) : ParentTraceRetain start slot prior sc level := by
  intro gram future events cover filled column marked below
  have key : ∀ ending, SSLComments gram ending → TBlockIndented (width sc level) .blockOut slot ending events := by
    intro ending comments
    simpa only [TraceFill,mapping,Bool.false_eq_true,↓reduceIte] using filled ending comments
  by_cases own : column = width sc level
  · subst column
    exact ⟨question,slot,prior,events,token,key,source.trace,rfl⟩
  · have proper : column < width sc level := Nat.lt_of_le_of_ne below own
    apply retained gram future events (fun c member below => cover c member (Nat.le_of_lt below)) ?_ column marked proper
    intro ending comments
    simpa only [List.append_nil] using TCompactMap.mk (width sc level) question ending ending events []
      (.explicitEmpty _ _ _ _ _ token (key ending comments)) (.nil _ _)

lemma ParentTraceRetain.map {start slot first : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (retained : ParentTraceRetain start slot prior sc parent)
    (opening : MapOpening sc parent child slot first)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (adjacent : child.val = parent.val+1) :
    MapTraceRetain start first prior sc child := by
  have ancestors := adjacent_ancestors mono adjacent
  intro gram future events cover filled column marked below
  apply retained gram future events ?_ (fun ending comments => opening.trace_embed (filled ending comments))
    column marked (ancestors column marked below)
  intro c member lower
  exact cover c member (Nat.lt_of_le_of_lt lower opening.deeper)

lemma ParentTraceRetain.sequence {start parentSlot dash slot : SurfPos} {prior : List Event}
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    (retained : ParentTraceRetain start parentSlot prior sc parent)
    (opening : SeqOpening sc parent child parentSlot dash)
    (token : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc parent) :
    SeqTraceRetain start slot prior sc child := by
  have fits := opening.parent_le_child
  intro gram future events cover filled column marked below
  apply retained gram future events ?_ (fun ending comments => opening.trace_embed token safe (filled ending comments))
    column marked (bound column marked)
  intro c member lower
  exact cover c member (Nat.le_trans lower fits)

/-- The original key and its exact event split build the colon return
    with the mapping's remaining tail still open. No bare-document append. -/
lemma TraceOwner.colon_return {start gram line colon value : SurfPos} {live : List Event} {column : Nat}
    (owner : TraceOwner start gram live column)
    (comments : SSLComments gram line) (indent : SIndent column line colon) (token : GLit ':' colon value) :
    ∀ ending events, TBlockIndented column .blockOut value ending events →
      TResumeFrames (TLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending (live ++ events) := by
  obtain ⟨question,slot,preEvents,keyEvents,questionToken,key,context,coupled⟩ := owner
  intro ending events node
  apply TResumeFrames.level
  intro last tailEvents tail
  have actualTail : TCompactMapTail column ending last tailEvents := by simpa [frameTail] using tail
  have entry := TBlockMapEntry.explicit column question slot line colon value ending keyEvents events
    questionToken (key line comments) indent token node
  apply TResumeFrames.bottom
  have closed := context last _ (TCompactMap.mk column question ending last (keyEvents++events) tailEvents entry actualTail)
  rw [← coupled]
  simpa only [List.append_assoc] using closed

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
