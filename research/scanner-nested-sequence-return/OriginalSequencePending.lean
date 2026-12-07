import OriginalFramePath
import CompletedTraceOrigins
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Candidate invariant for a proper-sequence subtree. ONE original root
source/recursive owner certificate plus paired grammar continuations over
an ACTUAL row-derived frame path. No mirrored stack or independent columns.
This is not yet the total all-phase B invariant. -/
structure OriginalSequencePending (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc root
  higher : ∀ level : Fin sc.indents.size, root.val < level.val → sc.indents[level].isSequence = true
  sources : MappingSourcePairs start sc
  next : NextIsSep sc
  offer : OfferPred sc.tokens
  nic : sc.needIndentCheck = false
  route : ∃ (slot : SurfPos) (level : Fin sc.indents.size) (block : SurfPos) (closed opened : List Event),
    level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧ ScannerSurfCorr sc slot ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block slot closed opened [] ∧ closed++opened = prior++events ∧
    (∀ ending, SBlockIndented (width sc level) .blockIn slot ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) ending) ∧
    (∀ ending actual, TBlockIndented (width sc level) .blockIn slot ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) ending (events++actual))

lemma SequenceTraceOrigins.original_frames_at {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (current : SequenceTraceOrigins start prior sc) (bundle : ScanBundle sc) :
    ∃ (root : Fin sc.indents.size) (rootSlot : SurfPos), root.val = sc.indents.size-1 ∧
      OriginalSequencePending start prior [] sc root rootSlot := by
  obtain ⟨slot,level,top,column,source,retained,corr⟩ := current.origin
  obtain ⟨oldSlot,oldLevel,block,closed,opened,oldTop,_,_,oldCorr,state,pending,coupled⟩ := current.phase.active
  have slotEq : oldSlot = slot := ScannerSurfCorr_unique oldCorr corr
  have levelEq : oldLevel = level := Fin.ext (oldTop.trans top.symm)
  subst oldSlot
  subst oldLevel
  have path := sequenceFramePath_top top
  refine ⟨level,slot,top,source,retained,marked_le_top_row bundle.mono top,?_,current.phase.sources,
    current.phase.next,current.phase.offer,current.phase.nic,slot,level,block,closed,opened,top,column,corr,state,pending,?_,?_,?_⟩
  · intro higher above
    have := higher.isLt
    omega
  · simpa only [List.append_nil] using coupled
  · intro ending item
    rw [path]
    refine .seqLevel _ [] ending (by simp) ?_
    intro final tail
    exact .bottom final ⟨ending,item,tail⟩
  · intro ending actual item
    rw [path]
    refine .level _ [] ending ([]++actual) ?_
    intro final future tail
    have actualTail : TCompactSeqTail (width sc level) ending final future := by
      simpa only [frameTail,FrameLevel.seq,ite_true] using tail
    exact .bottom final _ ⟨ending,actual,future,item,actualTail,by simp⟩

lemma SequenceTraceOrigins.original_frames {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (current : SequenceTraceOrigins start prior sc) (bundle : ScanBundle sc) :
    ∃ (root : Fin sc.indents.size) (rootSlot : SurfPos), OriginalSequencePending start prior [] sc root rootSlot := by
  obtain ⟨root,slot,_,linked⟩ := current.original_frames_at bundle
  exact ⟨root,slot,linked⟩

/-- Closing the ACTUAL active tail and remaining frames gives the SAME
original root fill,with exact assurance history. Tail closure is delayed
until the caller supplies that tail; nesting never silently commits it. -/
lemma OriginalSequencePending.fill_context {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧ ScannerSurfCorr sc slot ∧
      (∀ ending, SeqFill sc level slot ending → SeqFill sc root rootSlot ending) ∧
      (∀ ending actual, TraceSeqFill sc level slot ending actual →
        TraceSeqFill sc root rootSlot ending (events++actual)) := by
  obtain ⟨slot,level,_,_,_,top,column,corr,_,_,_,surface,trace⟩ := current.route
  obtain ⟨outer,path⟩ := sequenceFramePath_head top (current.higher level)
  refine ⟨slot,level,top,column,corr,?_,?_⟩
  · intro ending filled
    obtain ⟨value,item,tail⟩ := filled
    have frames := surface value item
    rw [path] at frames
    cases frames with
    | level _ _ _ _ continuation =>
      have actualTail : (FrameLevel.seq (width sc level)).tail value ending := by
        simpa only [FrameLevel.tail,FrameLevel.seq,ite_true] using tail
      exact (continuation ending actualTail).close
  · intro ending actual filled
    obtain ⟨value,head,rest,item,tail,rfl⟩ := filled
    have frames := trace value head item
    rw [path] at frames
    cases frames with
    | level _ _ _ _ continuation =>
      have actualTail : frameTail (FrameLevel.seq (width sc level)) value ending rest := by
        simpa only [frameTail,FrameLevel.seq,ite_true] using tail
      simpa only [List.append_assoc] using (continuation ending rest actualTail).close

/-- The CURRENT original source/recursive owners are PRODUCED from the
single retained root and row-derived frame routes at any finite depth. -/
lemma OriginalSequencePending.original_source {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) (bundle : ScanBundle sc) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧ ScannerSurfCorr sc slot ∧
      SeqSlotPair start slot (prior++events) sc level ∧ SeqTraceRetain start slot (prior++events) sc level := by
  obtain ⟨slot,level,top,column,corr,surface,trace⟩ := current.fill_context
  have ordered := bundle.mono.le_last level.val level.isLt root.val root.isLt (by have := root.isLt; omega)
  have widths : width sc root ≤ width sc level := Int.toNat_le_toNat ordered
  have nonnegative : 0 ≤ sc.indents[level].column := by
    have lower := current.original.surface.nonnegative
    change 0 ≤ (sc.indents[root.val]'root.isLt).column at lower
    change 0 ≤ (sc.indents[level.val]'level.isLt).column
    omega
  have source : SeqSlotPair start slot (prior++events) sc level := by
    refine ⟨⟨nonnegative,fun ending filled => current.original.surface.complete ending (surface ending filled),?_,?_⟩,?_⟩
    · intro ending filled column member _
      exact current.original.surface.resume ending (surface ending filled) column member (current.marks column member)
    · intro gram future cover filled column member _
      exact current.original.surface.retain gram future
        (fun c mark lower => cover c mark (Nat.le_trans lower widths))
        (fun ending comments => surface ending (filled ending comments)) column member (current.marks column member)
    · intro ending actual filled
      simpa only [List.append_assoc] using current.original.trace ending (events++actual) (trace ending actual filled)
  have retained : SeqTraceRetain start slot (prior++events) sc level := by
    intro gram future actual cover filled column member _
    have paid := current.retained gram future (events++actual)
      (fun c mark lower => cover c mark (Nat.le_trans lower widths))
      (fun ending comments => ⟨surface ending (filled ending comments).1,trace ending actual (filled ending comments).2⟩)
      column member (current.marks column member)
    simpa only [List.append_assoc] using paid
  exact ⟨slot,level,top,column,corr,source,retained⟩

lemma OriginalSequencePending.trace_origins {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) (bundle : ScanBundle sc) :
    SequenceTraceOrigins start (prior++events) sc := by
  obtain ⟨slot,level,top,column,corr,source,retained⟩ := current.original_source bundle
  obtain ⟨oldSlot,oldLevel,block,closed,opened,oldTop,_,oldCorr,state,pending,coupled,_⟩ := current.route
  have slotEq : oldSlot = slot := ScannerSurfCorr_unique oldCorr corr
  have levelEq : oldLevel = level := Fin.ext (oldTop.trans top.symm)
  subst oldSlot
  subst oldLevel
  have phase : QuestionSequenceProduced start (prior++events) sc :=
    ⟨current.sources,⟨slot,level,block,closed,opened,top,column,source,corr,state,pending,coupled⟩,
      current.next,current.offer,current.nic⟩
  exact ⟨phase,slot,level,top,column,source,retained,corr⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
