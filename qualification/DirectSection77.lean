import GrammarDanglingClosure
import GrammarTrailingClosure
import NodePropertyAtStep
import UndefinedAliasAtStep
import GrammarFullPreprocessTab
import GrammarHistorySelection
import StreamFresh
import StreamLanding
import StreamGuardSource
import GrammarStreamClosure
import Section77Residual
import UniversalParserPaid
import CompleteParserCensus
import KeyContentComplete
open L4YAML
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.DirectSection77
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Scanner L4YAML.TokenParser

lemma remaining : Remaining := by
  intro k hk
  simp only [remainingScans, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GrammarFullPreprocessTab.scan0
  · exact StreamGuardSource.scansAt1
  · exact StreamGuardSource.scansAt2
  · exact StreamGuardSource.scansAt3
  · exact StreamGuardSource.scansAt4
  · exact StreamGuardSource.scansAt5
  · exact StreamGuardSource.scansAt6
  · exact StreamGuardSource.scansAt7
  · exact StreamGuardSource.scansAt12
  · exact StreamGuardSource.scansAt14
  · exact StreamGuardSource.scansAt16
  · exact StreamGuardSource.scansAt17
  · exact StreamGuardSource.scansAt18
  · exact NodePropertyAtStep.leaf19_universal
  · exact StreamGuardSource.scansAt20
  · exact StreamGuardSource.scansAt21
  · exact StreamLanding.scansAt22
  · exact StreamGuardSource.scansAt23
  · exact StreamGuardSource.scansAt24
  · exact GrammarHistorySelection.scan25
  · exact GrammarHistorySelection.scan26
  · exact GrammarTrailingClosure.leaf30_universal
  · exact StreamGuardSource.scansAt32
  · exact GrammarStreamClosure.scansAt33
  · exact StreamGuardSource.scansAt34
  · exact StreamGuardSource.scansAt35
  · exact GrammarDanglingClosure.leaf36_universal
  · exact StreamGuardSource.scansAt38
  · exact StreamGuardSource.scansAt40
  · exact UndefinedAliasAtStep.leaf41_universal
  · exact StreamLast.scansAt42
  · exact StreamGuardSource.scansAt44
  · exact StreamGuardSource.scansAt45
  · exact StreamGuardSource.scansAt46

lemma section77 : Section77 :=
  (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).mpr
      (scanner_iff_remaining.mpr remaining)

lemma parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input=.ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  section77 input

#print axioms parse_iff_grammar
end L4YAML.Tests.Guards.DirectSection77
