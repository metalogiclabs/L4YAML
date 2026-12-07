import SequenceItemContext
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.IndentStackCover
set_option autoImplicit false

/-- Continue the actual sequence frame while retaining its entire outer
continuation. This is the S twin of TResumeFrames.seqNext. -/
lemma L4YAML.Proofs.StreamAccum.KeyFrames.seqNext {P : SurfPos → Prop}
    {n : Nat} {outer : List FrameLevel} {line dash slot ending : SurfPos}
    (current : KeyFrames P (FrameLevel.seq n::outer) line)
    (indent : SIndent n line dash) (token : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (item : SBlockIndented n .blockIn slot ending) :
    KeyFrames P (FrameLevel.seq n::outer) ending := by
  cases current with
  | level _ _ _ below continuation =>
    refine .seqLevel n outer ending below ?_
    intro final tail
    exact continuation final (by simpa only [FrameLevel.tail,FrameLevel.seq,ite_true] using
      (SCompactSeqTail.cons n line dash slot ending final indent token safe item tail))

/-- The S-side mixed frames have the same prefix-pop operation as the
annotated frames. Only the actually removed prefix is closed. -/
lemma L4YAML.Proofs.StreamAccum.KeyFrames.pop {P : SurfPos → Prop} :
    ∀ (removed : List FrameLevel) {rest : List FrameLevel} {point : SurfPos},
      KeyFrames P (removed++rest) point → KeyFrames P rest point
  | [], _, _, current => current
  | entry::removed, _, point, current => by
      cases current with
      | level _ _ _ _ continuation =>
        exact KeyFrames.pop removed (continuation point (entry.tail_nil point))

/-- Substitute the original outer continuation under every finite mixed
frame,retaining ALL intermediate future tails instead of closing them nil. -/
lemma L4YAML.Proofs.StreamAccum.KeyFrames.substitute {P Q : SurfPos → Prop}
    {frames outer : List FrameLevel} {point : SurfPos}
    (current : KeyFrames P frames point)
    (ordered : ∀ inner ∈ frames, ∀ outside ∈ outer, outside.width ≤ inner.width)
    (route : ∀ ending, P ending → KeyFrames Q outer ending) :
    KeyFrames Q (frames++outer) point := by
  induction frames generalizing point with
  | nil => cases current with | bottom _ completed => exact route _ completed
  | cons entry rest ih =>
    cases current with
    | level _ _ _ below continuation =>
      refine .level entry (rest++outer) point ?_ ?_
      · intro frame member
        rcases List.mem_append.mp member with inside | outside
        · exact below frame inside
        · exact ordered entry (by simp) frame outside
      · intro ending tail
        exact ih (continuation ending tail)
          (fun inner member outside atOuter => ordered inner (by simp [member]) outside atOuter)

/-- The annotated twin keeps the exact original event prefix through every
finite mixed frame; neither assurance history nor future tails are erased. -/
lemma L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TResumeFrames.substitute
    {P Q : SurfPos → List Event → Prop} {frames outer : List FrameLevel}
    {point : SurfPos} {events leading : List Event}
    (current : TResumeFrames P frames point events)
    (route : ∀ ending actual, P ending actual → TResumeFrames Q outer ending (leading++actual)) :
    TResumeFrames Q (frames++outer) point (leading++events) := by
  induction frames generalizing point events with
  | nil => cases current with | bottom _ _ completed => exact route _ _ completed
  | cons entry rest ih =>
    cases current with
    | level _ _ _ _ continuation =>
      refine .level entry (rest++outer) point (leading++events) ?_
      intro ending future tail
      simpa only [List.append_assoc] using ih (continuation ending future tail)

namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The same original S/T source opens its OWN remaining sequence frame. -/
lemma SeqSlotPair.item_frames {sc level start slot ending} {prior events : List Event}
    (original : SeqSlotPair start slot prior sc level)
    (itemS : SBlockIndented (width sc level) .blockIn slot ending)
    (itemT : TBlockIndented (width sc level) .blockIn slot ending events) :
    KeyFrames (SLYamlStream start) [FrameLevel.seq (width sc level)] ending ∧
      TResumeFrames (fun point actual => TLYamlStream start point actual)
        [FrameLevel.seq (width sc level)] ending (prior++events) := by
  constructor
  · refine .seqLevel _ [] ending (by simp) ?_
    intro final tail
    exact .bottom final (original.surface.complete final ⟨ending,itemS,tail⟩)
  · refine .level _ [] ending (prior++events) ?_
    intro final future tail
    have actualTail : TCompactSeqTail (width sc level) ending final future := by simpa only [frameTail,FrameLevel.seq,ite_true] using tail
    have paid := original.trace final (events++future) ⟨ending,events,future,itemT,actualTail,rfl⟩
    exact .bottom final _ (by simpa only [List.append_assoc] using paid)

/-- The original parent grammar context produces a resumable child frame;
the enclosing item remains the bottom,not a prematurely closed stream. -/
lemma SequenceItemContext.item_frames {sc parent child parentSlot slot ending}
    {leading events : List Event}
    (context : SequenceItemContext sc parent child parentSlot slot leading)
    (itemS : SBlockIndented (width sc child) .blockIn slot ending)
    (itemT : TBlockIndented (width sc child) .blockIn slot ending events) :
    KeyFrames (SBlockIndented (width sc parent) .blockIn parentSlot)
      [FrameLevel.seq (width sc child)] ending ∧
    TResumeFrames (TBlockIndented (width sc parent) .blockIn parentSlot)
      [FrameLevel.seq (width sc child)] ending (leading++events) := by
  constructor
  · refine .seqLevel _ [] ending (by simp) ?_
    intro final tail
    exact .bottom final (context.surface final ⟨ending,itemS,tail⟩)
  · refine .level _ [] ending (leading++events) ?_
    intro final future tail
    have actualTail : TCompactSeqTail (width sc child) ending final future := by simpa only [frameTail,FrameLevel.seq,ite_true] using tail
    exact .bottom final _ (by
      simpa only [List.append_assoc] using context.trace final (events++future) ⟨ending,events,future,itemT,actualTail,rfl⟩)

/-- Attach the SAME original parent route below the new child frame. The
outer frame list and all of its future continuations remain present. -/
lemma SequenceItemContext.route_frames {sc parent child parentSlot slot ending}
    {leading events before : List Event} {outer : List FrameLevel}
    {P : SurfPos → Prop} {Q : SurfPos → List Event → Prop}
    (context : SequenceItemContext sc parent child parentSlot slot leading)
    (itemS : SBlockIndented (width sc child) .blockIn slot ending)
    (itemT : TBlockIndented (width sc child) .blockIn slot ending events)
    (ordered : ∀ frame ∈ outer, frame.width ≤ width sc child)
    (surface : ∀ point, SBlockIndented (width sc parent) .blockIn parentSlot point → KeyFrames P outer point)
    (trace : ∀ point actual, TBlockIndented (width sc parent) .blockIn parentSlot point actual →
      TResumeFrames Q outer point (before++actual)) :
    KeyFrames P (FrameLevel.seq (width sc child)::outer) ending ∧
    TResumeFrames Q (FrameLevel.seq (width sc child)::outer) ending (before++leading++events) := by
  have frames := context.item_frames itemS itemT
  constructor
  · exact frames.1.substitute (by intro frame member; simp only [List.mem_singleton] at member; subst frame; exact ordered) surface
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using frames.2.substitute trace

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
