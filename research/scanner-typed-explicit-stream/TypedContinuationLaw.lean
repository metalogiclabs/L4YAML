import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option autoImplicit false
namespace TypedContinuationLaw

/-- Frozen three-rule stream relation from owner44b41bfc. The new typed
    route must not introduce a trace outside this old relation. This check
    supports the scanner-trace capstone's definition boundary. -/
inductive LegacyStream : TRel where
  | single (s s₁ s₂ s' : SurfPos) (e₁ e₂ : List Event) :
      GStar SLDocumentPrefix s s₁ → TOpt TLAnyDocument s₁ s₂ e₁ → TStar TLDocumentSuffix s₂ s' e₂ →
      LegacyStream s s' (e₁++e₂)
  | suffixContinue (s s₁ s₂ s₃ s₄ s' : SurfPos) (e₀ e₁ e₂ e₃ : List Event) :
      LegacyStream s s₁ e₀ → TPlus TLDocumentSuffix s₁ s₂ e₁ → GStar SLDocumentPrefix s₂ s₃ →
      TOpt TLAnyDocument s₃ s₄ e₂ → TStar TLDocumentSuffix s₄ s' e₃ → LegacyStream s s' (e₀++e₁++e₂++e₃)
  | implicitContinue (s s₁ s₂ s₃ s' : SurfPos) (e₀ e₁ e₂ : List Event) :
      LegacyStream s s₁ e₀ → GStar SLDocumentPrefix s₁ s₂ → TOpt TLAnyDocument s₂ s₃ e₁ →
      TStar TLDocumentSuffix s₃ s' e₂ → LegacyStream s s' (e₀++e₁++e₂)

lemma explicit_to_any {s t : SurfPos} {events : List Event}
    (doc : TOpt TLExplicitDocument s t events) : TOpt TLAnyDocument s t events := by
  cases doc with
  | none => exact .none _
  | some a b ev actual => exact .some _ _ _ (.explicit _ _ _ actual)

/-- Erase every use of the new rule, including nested leading uses, into
    the exact old three-rule grammar. No new traces are introduced. -/
lemma to_legacy {s t : SurfPos} {events : List Event} (trace : TLYamlStream s t events) : LegacyStream s t events := by
  induction trace with
  | single a b c d e1 e2 leading doc suffix => exact .single a b c d e1 e2 leading doc suffix
  | suffixContinue a b c d e f e0 e1 e2 e3 old suffix leading doc tail ih =>
    exact .suffixContinue a b c d e f e0 e1 e2 e3 ih suffix leading doc tail
  | implicitContinue a b c d e e0 e1 e2 old leading doc tail ih =>
    exact .implicitContinue a b c d e e0 e1 e2 ih leading doc tail
  | explicitContinue a b c d e e0 e1 e2 old leading doc tail ih =>
    exact .implicitContinue a b c d e e0 e1 e2 ih leading (explicit_to_any doc) tail

/-- The old relation still embeds unchanged; the grammar's old refutation
    remains a valid negative control rather than being hidden. -/
lemma from_legacy {s t : SurfPos} {events : List Event} (trace : LegacyStream s t events) : TLYamlStream s t events := by
  induction trace with
  | single a b c d e1 e2 leading doc suffix => exact .single a b c d e1 e2 leading doc suffix
  | suffixContinue a b c d e f e0 e1 e2 e3 old suffix leading doc tail ih =>
    exact .suffixContinue a b c d e f e0 e1 e2 e3 ih suffix leading doc tail
  | implicitContinue a b c d e e0 e1 e2 old leading doc tail ih =>
    exact .implicitContinue a b c d e e0 e1 e2 ih leading doc tail

lemma conservative {s t : SurfPos} {events : List Event} :
    TLYamlStream s t events ↔ LegacyStream s t events := ⟨to_legacy,from_legacy⟩
end TypedContinuationLaw
