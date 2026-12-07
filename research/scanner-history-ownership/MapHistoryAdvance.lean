module
public import PrefixedQuestionSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed

lemma MapPrefix.prepend {sc : ScannerState} {level : Fin sc.indents.size}
    {first current ending : SurfPos} (history : MapPrefix sc level first current)
    (body : SCompactMap (width sc level) current ending) :
    SCompactMap (width sc level) first ending := by
  cases body with
  | mk _ _ _ _ entry tail => exact history.complete entry tail

/-- Fold actual completed entry history into the original source. The
    next source keeps all original completion/ancestor obligations without
    storing an old scanner state or adding an after-source premise. -/
lemma MapSource.after_history {sc : ScannerState} {level : Fin sc.indents.size}
    {start first current : SurfPos} (original : MapSource start first sc level)
    (history : MapPrefix sc level first current) : MapSource start current sc level := by
  refine ⟨original.nonnegative,fun e body => original.complete e (history.prepend body),?_,?_⟩
  · intro e body column marked below
    exact original.resume e (history.prepend body) column marked below
  · intro gram future cover body column marked below
    exact original.retain gram future cover
      (fun e comments => history.prepend (body e comments)) column marked below

/-- Matching trace history advances the same original whole-map context;
    its actual completed events join the assurance prefix in source order. -/
lemma trace_context_after_history {width : Nat} {start first current : SurfPos}
    {prior past : List Event}
    (original : ∀ e events, TCompactMap width first e events → TLYamlStream start e (prior ++ events))
    (history : TMapPrefix width first current past) :
    ∀ e events, TCompactMap width current e events → TLYamlStream start e ((prior ++ past) ++ events) := by
  intro e events body
  cases body with
  | mk _ _ _ _ before after entry tail =>
    have whole := original e _ (history.complete entry tail)
    simpa only [List.append_assoc] using whole
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
