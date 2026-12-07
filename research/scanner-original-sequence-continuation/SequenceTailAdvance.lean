import CompletedTraceOrigins
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Splice the completed ORIGINAL item into both fill grammars while
leaving the next actual item and arbitrary remaining tail open. -/
lemma sequence_prepend_fills {sc : ScannerState} {level : Fin sc.indents.size}
    {oldSlot line dash slot : SurfPos} {past : List Event}
    (itemS : SBlockIndented (width sc level) .blockIn oldSlot line)
    (itemT : TBlockIndented (width sc level) .blockIn oldSlot line past)
    (indent : SIndent (width sc level) line dash) (token : GLit '-' dash slot) (safe : GNot SNsChar slot) :
    (∀ ending, SeqFill sc level slot ending → SeqFill sc level oldSlot ending) ∧
    (∀ ending events, TraceSeqFill sc level slot ending events → TraceSeqFill sc level oldSlot ending (past++events)) := by
  constructor
  · intro ending filled
    obtain ⟨value,node,tail⟩ := filled
    exact ⟨line,itemS,.cons _ _ _ _ _ _ indent token safe node tail⟩
  · intro ending events filled
    obtain ⟨value,head,rest,node,tail,coupled⟩ := filled
    exact ⟨line,past,head++rest,itemT,.cons _ _ _ _ _ _ _ _ indent token safe node tail,by rw [coupled]⟩

/-- The same original paired source advances through the real completed
item; no replacement whole-map context or after-owner is supplied. -/
lemma SeqSlotPair.following_dash {start oldSlot line dash slot : SurfPos} {prior past : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : SeqSlotPair start oldSlot prior sc level)
    (itemS : SBlockIndented (width sc level) .blockIn oldSlot line)
    (itemT : TBlockIndented (width sc level) .blockIn oldSlot line past)
    (indent : SIndent (width sc level) line dash) (token : GLit '-' dash slot) (safe : GNot SNsChar slot) :
    SeqSlotPair start slot (prior++past) sc level := by
  have embed := sequence_prepend_fills itemS itemT indent token safe
  refine ⟨⟨source.surface.nonnegative,fun ending filled => source.surface.complete ending (embed.1 ending filled),?_,?_⟩,?_⟩
  · intro ending filled column marked bound
    exact source.surface.resume ending (embed.1 ending filled) column marked bound
  · intro gram future cover filled column marked bound
    exact source.surface.retain gram future cover (fun ending comments => embed.1 ending (filled ending comments)) column marked bound
  · intro ending events filled
    simpa only [List.append_assoc] using source.trace ending (past++events) (embed.2 ending events filled)

/-- The recursive original ancestor callbacks advance with the SAME item
and actual event prefix,including nonempty prefixes and ancestor domains. -/
lemma SeqTraceRetain.following_dash {start oldSlot line dash slot : SurfPos} {prior past : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (retained : SeqTraceRetain start oldSlot prior sc level)
    (itemS : SBlockIndented (width sc level) .blockIn oldSlot line)
    (itemT : TBlockIndented (width sc level) .blockIn oldSlot line past)
    (indent : SIndent (width sc level) line dash) (token : GLit '-' dash slot) (safe : GNot SNsChar slot) :
    SeqTraceRetain start slot (prior++past) sc level := by
  have embed := sequence_prepend_fills itemS itemT indent token safe
  intro gram future events cover filled column marked bound
  have paid := retained gram future (past++events) cover
    (fun ending comments => ⟨embed.1 ending (filled ending comments).1,embed.2 ending events (filled ending comments).2⟩)
    column marked bound
  simpa only [List.append_assoc] using paid

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
