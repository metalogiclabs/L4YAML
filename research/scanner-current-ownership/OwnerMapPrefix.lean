module
public import OwnerSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction

abbrev MapPrefix (sc : ScannerState) (level : Fin sc.indents.size) (first current : SurfPos) : Prop :=
  GStar (GSeq (SBlockMapEntry (width sc level)) (SIndent (width sc level))) first current

lemma MapPrefix.complete {sc level first current v e}
    (history : MapPrefix sc level first current)
    (entry : SBlockMapEntry (width sc level) current v)
    (tail : SCompactMapTail (width sc level) v e) : SCompactMap (width sc level) first e := by
  induction history with
  | nil => exact .mk _ _ _ _ entry tail
  | cons _ _ _ step rest ih =>
    cases step with
    | mk _ _ previous ind =>
      cases ih entry with
      | mk _ _ _ _ next more => exact .mk _ _ _ _ previous (.cons _ _ _ _ _ ind next more)

lemma MapPrefix.push {sc level first current line next}
    (history : MapPrefix sc level first current)
    (entry : SBlockMapEntry (width sc level) current line)
    (ind : SIndent (width sc level) line next) : MapPrefix sc level first next := by
  induction history with
  | nil => exact .cons _ _ _ (.mk _ _ _ entry ind) (.nil _)
  | cons _ _ _ step rest ih => exact .cons _ _ _ step (ih entry)

inductive MapOpening (sc : ScannerState) (parent child : Fin sc.indents.size)
    (slot : SurfPos) : SurfPos → Prop where
  | compact {offset first} : width sc child = width sc parent + 1 + offset →
      SIndent offset slot first → MapOpening sc parent child slot first
  | landed {line first} : width sc parent + 1 ≤ width sc child →
      SSLComments slot line → SIndent (width sc child) line first →
      MapOpening sc parent child slot first

lemma MapOpening.deeper {sc parent child slot first} (opening : MapOpening sc parent child slot first) :
    width sc parent < width sc child := by cases opening <;> omega

lemma one {sc level p e}
    (node : SBlockIndented (width sc level)
      (if sc.indents[level].isSequence then .blockIn else .blockOut) p e) : Fill sc level p e := by
  unfold Fill
  split
  · rename_i sequence
    exact ⟨e,by simpa only [ite_eq_left sequence] using node,.nil _ _⟩
  · rename_i mapping
    simpa only [ite_eq_right mapping] using node

lemma MapOpening.embed {sc parent child p first e}
    (opening : MapOpening sc parent child p first)
    (entries : SCompactMap (width sc child) first e) : Fill sc parent p e := by
  apply one
  cases opening with
  | compact widths ind =>
    rw [widths] at entries
    exact .compactMap _ _ _ _ _ _ ind entries
  | landed fits ws ind =>
    cases entries with
    | mk _ _ _ _ entry tail =>
      have node := nestedBlockMap fits ws (SBlockMapEntries_of_compactTail ind entry tail)
      split
      · exact .node _ _ _ _ node
      · exact .node _ _ _ _ (SBlockNode_blockIn_to_blockOut node)

lemma throughMapPrefixQuestion {start p first question slot : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : ParentSlot start p sc parent)
    (opening : MapOpening sc parent child p first)
    (mapping : sc.indents[child].isSequence = false)
    (ancestors : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc child → column ≤ width sc parent)
    (history : MapPrefix sc child first question) (token : GLit '?' question slot) :
    ParentSlot start slot sc child := by
  have embed := fun v (entry : SBlockMapEntry (width sc child) question v)
      e (tail : SCompactMapTail (width sc child) v e) => opening.embed (history.complete entry tail)
  have key : ∀ e, Fill sc child slot e → SBlockIndented (width sc child) .blockOut slot e := by
    intro e fill
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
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
      apply original.retain gram future
        (fun x marked boundParent => cover x marked (Nat.le_trans boundParent (Nat.le_of_lt opening.deeper)))
        (fun e ws => embed e (entries e ws) e (.nil _ _)) column mark
        (ancestors column mark older)

lemma throughMapPrefixValue {start p first question slot keyEnd colon value : SurfPos} {sc : ScannerState}
    {parent child : Fin sc.indents.size}
    (original : ParentSlot start p sc parent)
    (opening : MapOpening sc parent child p first)
    (mapping : sc.indents[child].isSequence = false)
    (ancestors : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc child → column ≤ width sc parent)
    (history : MapPrefix sc child first question) (questionToken : GLit '?' question slot)
    (key : SBlockIndented (width sc child) .blockOut slot keyEnd)
    (indent : SIndent (width sc child) keyEnd colon) (colonToken : GLit ':' colon value) :
    ParentSlot start value sc child := by
  have embed : ∀ e, Fill sc child value e → Fill sc parent p e := by
    intro e fill
    have node : SBlockIndented (width sc child) .blockOut value e := by
      simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using fill
    exact opening.embed (history.complete
      (.explicit _ _ _ _ _ _ _ questionToken key indent colonToken node) (.nil _ _))
  refine ⟨?_,fun e fill => original.complete e (embed e fill),?_,?_⟩
  · have := opening.deeper
    unfold width at this
    omega
  · intro e fill column mark bound
    exact original.resume e (embed e fill) column mark (ancestors column mark bound)
  · intro gram future cover fill column mark bound
    exact original.retain gram future
      (fun x marked lower => cover x marked (Nat.le_trans lower (Nat.le_of_lt opening.deeper)))
      (fun e comments => embed e (fill e comments)) column mark (ancestors column mark bound)

lemma ParentSlot.owners {start slot gram : SurfPos} {sc : ScannerState} {level : Fin sc.indents.size}
    (parent : ParentSlot start slot sc level)
    (top : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level)
    (fill : ∀ e, SSLComments gram e → Fill sc level slot e) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, Owner start gram sc column :=
  fun column mark => parent.retain gram sc (fun _ member _ => member) fill column mark (top column mark)

lemma Owner.colonAncestorReturn {start gram : SurfPos} {sc : ScannerState}
    {column : Nat} {line colon value : SurfPos} (owner : Owner start gram sc column)
    (comments : SSLComments gram line) (indent : SIndent column line colon)
    (token : GLit ':' colon value) :
    ∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, older < column →
      ∀ v, SBlockIndented column .blockOut value v →
      ∀ e, SCompactMapTail column v e → ExplValueLine start older e := by
  obtain ⟨question,slot,questionToken,key,_,ancestors⟩ := owner
  intro older member below v node e tail
  exact ancestors older member below v
    (.explicit _ _ _ _ _ _ _ questionToken (key line comments) indent token node) e tail

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
