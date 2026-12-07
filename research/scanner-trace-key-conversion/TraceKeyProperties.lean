module
public import L4YAML.Proofs.Production.FlowKeyLift
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.KeyConversion
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.FlowKeyLift L4YAML.Proofs.SurfaceSpan

/-- Re-read property separation at key context, preserving the exact
    ordered tag/anchor annotation. Decline only with the existing located
    break/end residue; no generic True arm. -/
lemma trace_props_toKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {events : List Event}
    (hp : KeyPair c tc) (properties : TCNsProperties n c s e events) :
    TCNsProperties 0 tc s e events ∨ SepResidue s e := by
  cases properties with
  | tagFirst s middle e ev1 ev2 tag optional =>
    cases optional with
    | none => exact Or.inl (.tagFirst _ _ _ _ _ tag (.none _))
    | some a b events pair =>
      cases pair with
      | mk a middle b e1 e2 separation anchor =>
        obtain ⟨separation,rfl⟩ := separation
        rcases sep_toKey hp separation with converted | residue
        · exact Or.inl (.tagFirst _ _ _ _ _ tag (.some _ _ _ (.mk _ _ _ _ _ ⟨converted,rfl⟩ anchor)))
        · exact Or.inr (breakOrEnd_extend_right (scNsAnchorProperty_suffix anchor.1)
            (breakOrEnd_extend_left (scNsTagProperty_suffix tag.1) residue))
  | anchorFirst s middle e ev1 ev2 anchor optional =>
    cases optional with
    | none => exact Or.inl (.anchorFirst _ _ _ _ _ anchor (.none _))
    | some a b events pair =>
      cases pair with
      | mk a middle b e1 e2 separation tag =>
        obtain ⟨separation,rfl⟩ := separation
        rcases sep_toKey hp separation with converted | residue
        · exact Or.inl (.anchorFirst _ _ _ _ _ anchor (.some _ _ _ (.mk _ _ _ _ _ ⟨converted,rfl⟩ tag)))
        · exact Or.inr (breakOrEnd_extend_right (scNsTagProperty_suffix tag.1)
            (breakOrEnd_extend_left (scNsAnchorProperty_suffix anchor.1) residue))
end L4YAML.Proofs.Serialization.TraceOf.KeyConversion
end
