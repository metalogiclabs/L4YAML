module

public import Tests.SuiteRunner.Driver
public import Tests.Main
public import Tests.ExplicitKeyTests
public import Tests.FlowTests
public import Tests.ValidationTests
public import Tests.DumpRoundTrip
public import Tests.RawParseTests
public import Tests.SpecExamples
public import Tests.SchemaDump
public import Tests.ScannerTests
public import Tests.ScannerSpecExamples
public import Tests.AdversarialGrammarTests
public import Tests.AdversarialInstantiation
public import Tests.AdversarialInstantiation.FlowWalkPrice
public import Tests.AdversarialInstantiation.FlowWalkProof
public import Tests.AdversarialInstantiation.OwedSeedProof
public import Tests.AdversarialInstantiation.OwedLeafCensus
public import Tests.AdversarialInstantiation.OwedRestatement
public import Tests.AdversarialInstantiation.DoubleQuotedBareRows
public import Tests.AdversarialInstantiation.OwedEmptyKey
public import Tests.AdversarialInstantiation.LeadingCharRows
public import Tests.AdversarialInstantiation.HereDirectiveRows
public import Tests.AdversarialInstantiation.PropWalkRows
public import Tests.AdversarialInstantiation.SingleQuotedBareRows
public import Tests.AdversarialInstantiation.HeadPeelBareRows
public import Tests.AdversarialInstantiation.TailPeelRows
public import Tests.AdversarialInstantiation.PropFactsRows
public import Tests.AdversarialInstantiation.KeyRunRows
public import Tests.AdversarialInstantiation.KeyRunIndex
public import Tests.AdversarialInstantiation.SlotTokenRows
public import Tests.AdversarialInstantiation.TokenSurfSample
public import Tests.AdversarialInstantiation.SpKeyRows
public import Tests.AdversarialInstantiation.OnePropertyKey
public import Tests.AdversarialInstantiation.SuffixKeyRows
public import Tests.AdversarialInstantiation.ContentAllowedRows
public import Tests.AdversarialInstantiation.QuotedPropRows
public import Tests.AdversarialInstantiation.ScalarBareCollect
public import Tests.AdversarialInstantiation.PropRunFullCollect
public import Tests.AdversarialInstantiation.CompactBehindProp
public import Tests.AdversarialInstantiation.ScalarPropCollect
public import Tests.AdversarialInstantiation.StartAtStreamRows
public import Tests.AdversarialInstantiation.PlainSidesCollect
public import Tests.AdversarialInstantiation.IndentOpenCollect
public import Tests.AdversarialInstantiation.AheadRestNoColonCollect
public import Tests.AdversarialInstantiation.AheadRestSideCollect
public import Tests.AdversarialInstantiation.PlainKeySharedCollect
public import Tests.AdversarialInstantiation.PlainCorrectedCollect
public import Tests.AdversarialInstantiation.LoopFactCollect
public import Tests.AdversarialInstantiation.PlainArmCollect
public import Tests.AdversarialInstantiation.PlainHeadAtCollect
public import Tests.AdversarialInstantiation.PlainHeadRepairCollect
public import Tests.AdversarialInstantiation.ShapeLeafRows
public import Tests.AdversarialInstantiation.ShapeFuelRows
public import Tests.AdversarialInstantiation.OwedStartPriceCollect
public import Tests.AdversarialInstantiation.StartBehindRowsCollect
public import Tests.AdversarialInstantiation.StartBehindScanRowsCollect
public import Tests.AdversarialInstantiation.RunFullMirrorCollect
public import Tests.AdversarialInstantiation.AliasRows
public import Tests.AdversarialInstantiation.ValStartRowsCollect
public import Tests.AdversarialInstantiation.StartBehindColonRowsCollect
public import Tests.AdversarialInstantiation.UnsavedReadsCollect
public import Tests.AdversarialInstantiation.AliasRowsCollect
public import Tests.AdversarialInstantiation.StartBehindAllRowsCollect
public import Tests.AdversarialInstantiation.StartBehindLineRowsCollect
public import Tests.AdversarialInstantiation.PhaseRowsCollect
public import Tests.AdversarialInstantiation.PlainFlipCollect
public import Tests.AdversarialInstantiation.PhaseCalibRowsCollect
public import Tests.AdversarialInstantiation.OpenStartRowsCollect
public import Tests.MutationSuiteTests
public import Tests.PropertyTests
public import Tests.ProductionCoverage
public import Tests.LimitTests
public import Demo

@[expose] public section Blanket

def main (args : List String) : IO UInt32 :=
  Tests.SuiteRunner.runWith #[
    Tests.collectTests,
    Tests.ExplicitKey.collectTests,
    Tests.Flow.collectTests,
    Tests.Validation.collectTests,
    Tests.DumpRoundTrip.collectTests,
    Tests.RawParse.collectTests,
    Tests.SpecExamples.collectTests,
    Tests.SchemaDump.collectTests,
    Tests.ScannerTests.collectTests,
    Tests.ScannerSpecExamples.collectTests,
    Tests.AdversarialGrammar.collectTests,
    Tests.AdversarialInstantiation.P1072.collect,
    Tests.MutationSuite.collectTests,
    Tests.PropertyTests.collectTests,
    Tests.ProdCoverage.collectTests,
    Tests.Limits.collectTests,
    Demo.collectTests
  ] args

end Blanket
