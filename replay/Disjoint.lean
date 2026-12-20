import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import Proof
import L4YAML.Proofs.Production.StructureProduction
namespace L4YAML.FlowValueReplay
open L4YAML.CharPredicates L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
-- The competing interpretation must start a plain key at the same colon.
-- It has to see a safe nonspace after the colon.
lemma colon_not_plain {s t u : SurfPos} (hc : GLit ':' s t) (hg : BlockExplicitValueAt t)
    (h : SNsPlainOneLine .blockKey s u) : False := by
  cases hc
  cases h
  (invOnly SNsPlainFirst)
  · exact (‹¬isIndicatorProp _›) (by unfold isIndicatorProp; decide)
  · exact L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hg.2
      (‹isNsPlainSafe .blockKey _›)
-- Arbitrary column, suffix, key endpoint and event list. Covers both
-- TImplicitKey constructors, including the plain arm under TFlowNode.
lemma explicit_disjoint {s t u : SurfPos} {ev : List Event}
    (hc : GLit ':' s t) (hg : BlockExplicitValueAt t) :
    ¬ TImplicitKey s u ev := by
  intro h
  have hp : ∀ {u}, SNsPlainOneLine .blockKey s u → False := fun hp => colon_not_plain hc hg hp
  cases hc
  cases h <;> leaf
  all_goals apply hp; assumption
#print axioms explicit_disjoint

open L4YAML.Scanner L4YAML.Proofs.CouplingBridge
/-- When the scanner takes a block value at the current mapping column,
the annotated grammar cannot start an implicit key at that colon. -/
lemma dispatch_disjoint {sc sc' : ScannerState} {s t u : SurfPos} {ev : List Event}
    (hnf : sc.inFlow = false) (hl : (sc.col : Int) ≤ sc.currentIndent)
    (hd : scanNextToken_dispatchBlockIndicators sc ':' = .ok (some sc'))
    (hs : ScannerSurfCorr sc s) (hc : GLit ':' s t) (ht : ScannerSurfCorr sc' t) :
    ¬ TImplicitKey s u ev :=
  explicit_disjoint hc (StreamBridge.blockExplicitValueAt_of_dispatch hnf hl hd hs hc ht)
#print axioms dispatch_disjoint
end L4YAML.FlowValueReplay
