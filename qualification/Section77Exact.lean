import CompleteTraceParserCensus
import Section77Residual
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.Section77Residual
namespace L4YAML.Tests.Guards.Section77Exact

/-- All source-checked 63 payments enter the reduction. The one remaining
semantic question is scanner completeness for the original language. -/
theorem exact_scanner_target : Section77 ↔ ScannerComplete :=
  section77_iff_scanner
    L4YAML.Tests.Guards.UniversalShape27.shape27
    L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28
    L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_30
    L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_36
    L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41
    L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal

/-- The exact 34 still-unpaid native scanner refusals are necessary and
sufficient for the original capstone, not just sufficient for one direction. -/
theorem exact_remaining_target : Section77 ↔ Remaining :=
  exact_scanner_target.trans scanner_iff_remaining

/-- A failure of the original capstone is exactly a real grammar member
refused by the native scanner. This is an independently checkable witness,
not a weakened or simulated interpretation of membership. -/
theorem exact_failure_target : ¬ Section77 ↔
    ∃ input e, ExactSurfaceLanguage input ∧ TraceWellFormed input ∧ scan input = .error e :=
  (not_congr exact_scanner_target).trans scanner_failure_iff

#print axioms exact_scanner_target
#print axioms exact_remaining_target
#print axioms exact_failure_target
end L4YAML.Tests.Guards.Section77Exact
