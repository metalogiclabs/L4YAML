import Lean
import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Proofs.Parser.StreamShapeScan
import Tests.Guards.Proofs.ScanRaised
import Tests.Guards.Proofs.ScanSitesUnraised
import Tests.Guards.Proofs.ScanMarker
import Tests.Guards.Proofs.DirectiveWithoutDocument
import Tests.Guards.Proofs.DuplicateYamlDirective
import Tests.Guards.Proofs.DirectiveLine
import Tests.Guards.Proofs.QuotedSites
import Tests.Guards.Proofs.DoubleQuotedWalk
import Tests.Guards.Proofs.FirstCharReading
import Tests.Guards.Proofs.ParseRaised
import Tests.Guards.Proofs.DuplicateAnchorUnraised
import Tests.Guards.Proofs.DuplicateTagDirectiveRefused
import Tests.Guards.Proofs.UndeclaredTagHandleRefused
import Tests.Guards.Proofs.ContentOnDocStartLineUnraised
import Tests.Guards.Proofs.PositionalStepAssembly

/- The parser refusal statement is shared by the proofs and their census. -/
namespace L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

/-- `shape` at the tokens the parser refuses with one constructor, the scan's trace in hand (item 840). -/
def ShapeAt (k : Nat) : Prop :=
  ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e → e.ctorIdx = k →
    (∃ B BF, ScanTraceGap B BF input) → ExactSurfaceLanguage input → TraceWellFormed input → TokenGrammar tokens

end L4YAML.Tests.Guards.IffGapCensus
