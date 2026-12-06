module
public import R2Retained
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.StreamAccum.PointerRoute
open L4YAML.Surface L4YAML.Proofs.NodeProduction PrefixOwner

/- Original parent context -> retained mapping history -> every ancestor owner
   -> actual R2 producer -> scanner trace capstone7.7. Private experiment:
   universal scanner production of these grammar fragments is still open. -/

abbrev MapPrefix (width : Nat) (first current : SurfPos) : Prop :=
  GStar (GSeq (SBlockMapEntry width) (SIndent width)) first current

lemma MapPrefix.complete {width first current v e}
    (history : MapPrefix width first current)
    (entry : SBlockMapEntry width current v) (tail : SCompactMapTail width v e) :
    SCompactMap width first e := by
  induction history with
  | nil => exact .mk _ _ _ _ entry tail
  | cons _ _ _ step rest ih =>
    cases step with
    | mk _ _ previous ind =>
      cases ih entry with
      | mk _ _ _ _ next more => exact .mk _ _ _ _ previous (.cons _ _ _ _ _ ind next more)

/-- Keep every earlier entry and the real indentation into the new key. -/
lemma MapPrefix.push {width first current line next}
    (history : MapPrefix width first current) (entry : SBlockMapEntry width current line)
    (ind : SIndent width line next) : MapPrefix width first next := by
  induction history with
  | nil => exact .cons _ _ _ (.mk _ _ _ entry ind) (.nil _)
  | cons _ _ _ step rest ih => exact .cons _ _ _ step (ih entry)

lemma mapOpening_embedAt {parent p width first e}
    (opening : MapOpening parent p width first) (mode : Bool)
    (entries : SCompactMap width first e) : SBlockIndented parent (blockCtx mode) p e := by
  cases opening with
  | compact ind => exact .compactMap _ _ _ _ _ _ ind entries
  | landed fits ws ind =>
    cases entries with
    | mk _ _ _ _ entry tail =>
      have node := nestedBlockMap fits ws (SBlockMapEntries_of_compactTail ind entry tail)
      cases mode
      · exact .node _ _ _ _ node
      · exact .node _ _ _ _ (SBlockNode_blockIn_to_blockOut node)

/-- Retain the original parent Slot, not just its completed stream close.
Its owner-retention family then survives every completed sibling history. -/
lemma throughMapPrefixQuestion {start p cols parent mode width first q slot}
    (original : Slot start p cols parent mode)
    (opening : MapOpening parent p width first) (history : MapPrefix width first q)
    (token : GLit '?' q slot) : Slot start slot (width::cols) width true := by
  have embed : ∀ v, SBlockMapEntry width q v → ∀ e, SCompactMapTail width v e →
      SBlockIndented parent (blockCtx mode) p e :=
    fun _ entry _ tail => mapOpening_embedAt opening mode (history.complete entry tail)
  apply question token
    (fun v entry e tail => original.complete e (one (embed v entry e tail)))
    (fun v entry e tail => original.resume e (one (embed v entry e tail)))
  intro gram sc cover entries
  exact original.owners gram sc
    (fun x mark smaller => cover x mark (Nat.lt_trans smaller opening.deeper))
    (fun e ws => embed e (entries e ws) e (.nil _ _))

/-- The same retained original parent also receives the completed current
key/value entry, with every preceding sibling still inside the map. -/
lemma throughMapPrefixValue {start p cols parent mode width first q slot line colon value}
    (original : Slot start p cols parent mode)
    (opening : MapOpening parent p width first) (history : MapPrefix width first q)
    (token : GLit '?' q slot) (key : SBlockIndented width .blockOut slot line)
    (ind : SIndent width line colon) (colonToken : GLit ':' colon value) :
    Slot start value cols width true := by
  have embed : ∀ e, SBlockIndented width .blockOut value e → Fill parent p e mode := by
    intro e node
    exact one (mapOpening_embedAt opening mode
      (history.complete (.explicit _ _ _ _ _ _ _ token key ind colonToken node) (.nil _ _)))
  exact ⟨fun e node => original.complete e (embed e node),
    fun e node => original.resume e (embed e node),
    fun gram sc cover node => original.retain gram sc
      (fun x mark smaller => cover x mark (Nat.lt_trans smaller opening.deeper))
      (fun e ws => embed e (node e ws))⟩

end L4YAML.Proofs.StreamAccum.PointerRoute
end
