module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum

/- Minimal S-side ancestor interface against current production dependencies.
   No old R2Retained import, independent column list or mode register.  A
   parent is selected from the current scanner's actual indent rows. -/
abbrev width (sc : ScannerState) (level : Fin sc.indents.size) : Nat :=
  sc.indents[level].column.toNat

def Fill (sc : ScannerState) (level : Fin sc.indents.size) (slot ending : SurfPos) : Prop :=
  if sc.indents[level].isSequence then
    ∃ value, SBlockIndented (width sc level) .blockIn slot value ∧
      SCompactSeqTail (width sc level) value ending
  else SBlockIndented (width sc level) .blockOut slot ending

def Owner (start gram : SurfPos) (sc : ScannerState) (column : Nat) : Prop :=
  ∃ question slot, GLit '?' question slot ∧
    (∀ e, SSLComments gram e → SBlockIndented column .blockOut slot e) ∧
    (∀ v, SBlockMapEntry column question v → ∀ e, SCompactMapTail column v e →
      SLYamlStream start e) ∧
    (∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, older < column →
      ∀ v, SBlockMapEntry column question v → ∀ e, SCompactMapTail column v e →
      ExplValueLine start older e)

structure ParentSlot (start slot : SurfPos) (sc : ScannerState)
    (level : Fin sc.indents.size) : Prop where
  nonnegative : 0 ≤ sc.indents[level].column
  complete : ∀ e, Fill sc level slot e → SLYamlStream start e
  resume : ∀ e, Fill sc level slot e →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → ExplValueLine start column e
  retain : ∀ gram future,
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols future,
      column ≤ width sc level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) →
    (∀ e, SSLComments gram e → Fill sc level slot e) →
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → Owner start gram future column

/-- Reindex the same actual row while restricting to surviving ancestor
    marks.  Newly added deeper marks are allowed; no old state is stored in
    the output parent frame. -/
lemma ParentSlot.reindex {start slot : SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (parent : ParentSlot start slot before oldLevel)
    (row : after.indents[newLevel] = before.indents[oldLevel])
    (survives : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ≤ width after newLevel → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    ParentSlot start slot after newLevel := by
  have widths : width after newLevel = width before oldLevel := by simp only [width,row]
  have fills : ∀ e, Fill after newLevel slot e ↔ Fill before oldLevel slot e := by
    intro e
    simp only [Fill,widths,row]
  refine ⟨by simpa only [row] using parent.nonnegative,
    fun e fill => parent.complete e ((fills e).mp fill),?_,?_⟩
  · intro e fill column member bound
    exact parent.resume e ((fills e).mp fill) column (survives column member bound)
      (widths ▸ bound)
  · intro gram future cover fill column member bound
    exact parent.retain gram future
      (fun x marked below => survives x (cover x marked (widths.symm ▸ below)) (widths.symm ▸ below))
      (fun e comments => (fills e).mp (fill e comments)) column
      (survives column member bound) (widths ▸ bound)

/-- Seed the original parent interface at a root mapping question.  Its
    domain is the actual marked-column projection, with no lower root owner
    invented.  The source route is constructed from the actual root syntax. -/
lemma root_question {start question slot : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size}
    (nonnegative : 0 ≤ sc.indents[level].column)
    (mapping : sc.indents[level].isSequence = false)
    (rootDomain : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc level → column = width sc level)
    (zero : start.col = 0) (indent : SIndent (width sc level) start question)
    (token : GLit '?' question slot) : ParentSlot start slot sc level := by
  have node : ∀ e, Fill sc level slot e → SBlockIndented (width sc level) .blockOut slot e := by
    intro e fill
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
  have route := nodocMapRouteF zero (GStar.nil start) indent
  refine ⟨nonnegative,?_,?_,?_⟩
  · intro e fill
    exact (route e (.explicitEmpty _ _ _ _ token (node e fill)) e (.nil _ _)).close
  · intro e fill column member bound
    have atRoot := rootDomain column member bound
    subst column
    intro i c ind colon v value
    exact ResumeFrames.one (fun ending tail =>
      (route v (.explicit _ _ _ _ _ _ _ token (node e fill) ind colon value) ending tail).close)
  · intro gram future cover fill column member bound
    have atRoot := rootDomain column member bound
    subst column
    refine ⟨question,slot,token,fun e comments => node e (fill e comments),
      fun v entry e tail => (route v entry e tail).close,?_⟩
    intro older mark below
    have oldMark := cover older mark (Nat.le_of_lt below)
    have same := rootDomain older oldMark (Nat.le_of_lt below)
    omega

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
