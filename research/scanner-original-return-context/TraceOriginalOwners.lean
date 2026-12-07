import CompletedOriginalOwners
import SeqOpening
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The original explicit key, matching event split and arbitrary remaining
    map context. Unlike a closed stream, this can accept its real colon. -/
def TraceOwner (start gram : SurfPos) (live : List Event) (sc : ScannerState) (column : Nat) : Prop :=
  ∃ (question slot : SurfPos) (preEvents keyEvents : List Event),
    GLit '?' question slot ∧
    (∀ mid, SSLComments gram mid → SBlockIndented column .blockOut slot mid) ∧
    (∀ value, SBlockMapEntry column question value → ∀ ending, SCompactMapTail column value ending → SLYamlStream start ending) ∧
    (∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, older < column →
      ∀ value, SBlockMapEntry column question value → ∀ ending, SCompactMapTail column value ending → ExplValueLine start older ending) ∧
    (∀ mid, SSLComments gram mid → TBlockIndented column .blockOut slot mid keyEvents) ∧
    (∀ ending events, TCompactMap column question ending events →
      TLYamlStream start ending (preEvents ++ events)) ∧ preEvents ++ keyEvents = live ∧
    (∀ (nextGram : SurfPos) (future : ScannerState) (events : List Event),
      (∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols future, older < column →
        older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
      (∀ ending, SSLComments nextGram ending → SCompactMap column question ending) →
      (∀ ending, SSLComments nextGram ending → TCompactMap column question ending events) →
      ∀ (older : Nat) (_ : older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) (_lower : older < column),
        TraceOwner start nextGram (preEvents ++ events) future older)
termination_by column

/-- The SAME original question/key provides the S owner; no unrelated
    surface certificate is selected when the trace owner is consumed. -/
lemma TraceOwner.surface {start gram : SurfPos} {prior : List Event} {sc : ScannerState} {column : Nat}
    (owner : TraceOwner start gram prior sc column) : Owner start gram sc column := by
  rw [TraceOwner] at owner
  obtain ⟨question,slot,_,_,token,key,complete,ancestors,_⟩ := owner
  exact ⟨question,slot,token,key,complete,ancestors⟩

/-- A typed hole keeps the original return certificate for every actual
    eligible mark. Domains below are actual row-width projections; no
    saved ScannerState, copied stack or independent column list is output. -/
def TraceRetain (start : SurfPos) (prior : List Event) (sc : ScannerState)
    (eligible : Nat → Prop) (surfaceFill : SurfPos → Prop) (fill : SurfPos → List Event → Prop) : Prop :=
  ∀ (gram : SurfPos) (future : ScannerState) (events : List Event),
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols future,
      eligible column → column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
    (∀ ending, SSLComments gram ending → surfaceFill ending ∧ fill ending events) →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      eligible column → TraceOwner start gram (prior ++ events) future column

/-- Restrict the current mark projection without rebuilding any original
    question, key proof, event split or continuation. -/
lemma TraceRetain.restrict {start : SurfPos} {prior : List Event} {before after : ScannerState}
    {eligible : Nat → Prop} {surfaceFill : SurfPos → Prop} {fill : SurfPos → List Event → Prop}
    (retained : TraceRetain start prior before eligible surfaceFill fill)
    (cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      eligible column → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    TraceRetain start prior after eligible surfaceFill fill := by
  intro gram future events survives filled column marked allowed
  exact retained gram future events
    (fun c member bound => cover c (survives c member bound) bound) filled
    column (cover column marked allowed) allowed

abbrev MapTraceRetain (start first : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column < width sc level) (SCompactMap (width sc level) first) (TCompactMap (width sc level) first)
abbrev ParentTraceRetain (start slot : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column ≤ width sc level) (Fill sc level slot) (TraceFill sc level slot)
abbrev SeqTraceRetain (start slot : SurfPos) (prior : List Event) (sc : ScannerState)
    (level : Fin sc.indents.size) :=
  TraceRetain start prior sc (fun column => column ≤ width sc level) (SeqFill sc level slot) (TraceSeqFill sc level slot)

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
  have keyS : ∀ ending, SSLComments gram ending → SBlockIndented (width sc level) .blockOut slot ending := by
    intro ending comments
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using (filled ending comments).1
  have key : ∀ ending, SSLComments gram ending → TBlockIndented (width sc level) .blockOut slot ending events := by
    intro ending comments
    simpa only [TraceFill,mapping,Bool.false_eq_true,↓reduceIte] using (filled ending comments).2
  by_cases own : column = width sc level
  · subst column
    rw [TraceOwner]
    refine ⟨question,slot,prior,events,token,keyS,?_,?_,key,source.trace,rfl,?_⟩
    · intro value entry ending tail
      exact source.surface.complete ending (.mk _ _ _ _ entry tail)
    · intro older marked lower value entry ending tail
      exact source.surface.resume ending (.mk _ _ _ _ entry tail) older
        (cover older marked (Nat.le_of_lt lower)) lower
    · intro nextGram nextFuture nextEvents nextCover mapS mapT older oldMark lower
      exact retained nextGram nextFuture nextEvents
        (fun col member bound => cover col (nextCover col member bound) (Nat.le_of_lt bound))
        (fun ending comments => ⟨mapS ending comments,mapT ending comments⟩)
        older (cover older oldMark (Nat.le_of_lt lower)) lower
  · have proper : column < width sc level := Nat.lt_of_le_of_ne below own
    apply retained gram future events (fun c member below => cover c member (Nat.le_of_lt below)) ?_ column marked proper
    intro ending comments
    refine ⟨.mk _ _ _ _ (.explicitEmpty _ _ _ _ token (keyS ending comments)) (.nil _ _),?_⟩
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
  apply retained gram future events ?_ (fun ending comments => ⟨opening.embed (filled ending comments).1,opening.trace_embed (filled ending comments).2⟩)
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
  apply retained gram future events ?_ (fun ending comments => ⟨opening.embed token safe (filled ending comments).1,opening.trace_embed token safe (filled ending comments).2⟩)
    column marked (bound column marked)
  intro c member lower
  exact cover c member (Nat.le_trans lower fits)

/-- The original key and its exact event split build the colon return
    with the mapping's remaining tail still open. No bare-document append. -/
lemma TraceOwner.colon_return {start gram line colon value : SurfPos} {live : List Event} {sc : ScannerState} {column : Nat}
    (owner : TraceOwner start gram live sc column)
    (comments : SSLComments gram line) (indent : SIndent column line colon) (token : GLit ':' colon value) :
    ∀ ending events, TBlockIndented column .blockOut value ending events →
      TResumeFrames (TLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending (live ++ events) := by
  rw [TraceOwner] at owner
  obtain ⟨question,slot,preEvents,keyEvents,questionToken,_,_,_,key,context,coupled,_⟩ := owner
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

/-- Filling the selected owner's real value carries ORIGINAL older
    owners into the new completed grammar; no ancestor owner is supplied. -/
lemma TraceOwner.value_parent {start gram line colon value : SurfPos} {live : List Event} {column : Nat}
    {before after : ScannerState} {level : Fin after.indents.size}
    (original : TraceOwner start gram live before column)
    (comments : SSLComments gram line) (indent : SIndent column line colon) (token : GLit ':' colon value)
    (widthAt : width after level = column) (mapping : after.indents[level].isSequence = false)
    (consumed : column ∉ L4YAML.Proofs.RegisterWitness.markedCols after)
    (survives : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ≤ column →
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    TraceRetain start live after (fun c => c ≤ column) (Fill after level value) (TraceFill after level value) := by
  rw [TraceOwner] at original
  obtain ⟨question,slot,preEvents,keyEvents,questionToken,keyS,_,_,key,_,coupled,retained⟩ := original
  intro nextGram future events futureCover filled older marked below
  have proper : older < column := Nat.lt_of_le_of_ne below (by intro same; exact consumed (same ▸ marked))
  have node : ∀ ending, SSLComments nextGram ending → TBlockIndented column .blockOut value ending events := by
    intro ending endingComments
    simpa only [TraceFill,mapping,Bool.false_eq_true,↓reduceIte,widthAt] using (filled ending endingComments).2
  have nodeS : ∀ ending, SSLComments nextGram ending → SBlockIndented column .blockOut value ending := by
    intro ending endingComments
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte,widthAt] using (filled ending endingComments).1
  have advanced := retained nextGram future (keyEvents++events)
    (fun c member lower => survives c (futureCover c member (Nat.le_of_lt lower)) (Nat.le_of_lt lower))
    (fun ending endingComments => .mk _ _ _ _
      (.explicit _ _ _ _ _ _ _ questionToken (keyS line comments) indent token (nodeS ending endingComments)) (.nil _ _))
    (fun ending endingComments => by
      simpa only [List.append_nil] using TCompactMap.mk column question ending ending (keyEvents++events) []
        (TBlockMapEntry.explicit column question slot line colon value ending keyEvents events
          questionToken (key line comments) indent token (node ending endingComments)) (.nil _ _))
    older (survives older marked below) proper
  rw [← coupled]
  simpa only [List.append_assoc] using advanced


end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
