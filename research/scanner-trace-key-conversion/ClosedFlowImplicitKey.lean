module
public import TraceKeyFamily
public import FlowSurfaceProjection
public import AlignedFlow
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowKeyLift

lemma TImplicitKey.to_surface {s e : SurfPos} {events : List Event}
    (key : TImplicitKey s e events) : SImplicitKey s e := by
  cases key with
  | jsonKey s middle e events node inline => exact .jsonKey _ _ _ node.to_surface inline
  | yamlKey s middle e plain inline => exact .yamlKey _ _ _ plain inline

namespace StreamBridge
/-- Actual closed flow content becomes a JSON implicit key with the SAME
    assurance events. A real following colon refutes EOF residue; the
    span's no-break fact refutes multiline residue. -/
lemma ClosedFlowAt.implicit_key_from_span {base ending colon value : SurfPos}
    {prior : List Event} {sc : L4YAML.Scanner.ScannerState}
    (closed : ClosedFlowAt base prior sc) (corr : ScannerSurfCorr sc ending)
    (inline : GOpt SSeparateInLine ending colon) (token : GLit ':' colon value)
    (noBreak : ¬ BreakBetween base colon) :
    ∃ events, TImplicitKey base colon events ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut sc.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨actual,events,atActual,content,coupling⟩ := closed
  have same : actual = ending := ScannerSurfCorr_unique atActual corr
  subst actual
  have suffix := gopt_suffix (fun _ _ => sSeparateInLine_suffix) inline
  have converted := KeyConversion.trace_flowContent_toKey (content 0 (Nat.zero_le _)) (Or.inl ⟨rfl,rfl⟩)
  have keyContent : TFlowContent 0 .blockKey base ending events := by
    rcases converted with converted | residue
    · exact converted
    · rcases residue with crossed | atEnd
      · exact (noBreak (breakBetween_extend_right suffix crossed)).elim
      · have empty : colon.chars = [] := by
          unfold L4YAML.Surface.atEnd at atEnd
          rw [atEnd] at suffix
          exact List.eq_nil_of_suffix_nil suffix
        cases token
        cases empty
  exact ⟨events,.jsonKey _ _ _ _ (.content _ _ _ _ _ keyContent) inline,coupling⟩
end StreamBridge
end L4YAML.Proofs.Serialization.TraceOf
end
