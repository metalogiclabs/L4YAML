# §7.7 proof map · 70e4849c

[Capstone](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77.lean) · [Discovery history](Method.md) · [Integrated audit](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/job/164344026678) · [Declaration lists and review.tsv](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/artifacts/18374224758) · [Axioms](Axioms.txt)

The 116-line capstone dispatches the cases. It reuses 59 registered proofs and supplies 34 scanner, three shape and one trace proof. The 418 supporting files below contain 80,866 lines. All 418 occur in the Lean dependency walk. With the capstone, that makes 419 new Lean files and 80,982 proof lines. The Lake target is separate.

## Where to start

| Question | Read in this order | What to check |
| --- | --- | --- |
| Why can 24 scanner rows share an argument? | StreamGuardSource.paid → step and end_support → GrammarStreamClosure.stream_eof | Each refusal is localized to a reachable step or an end check. The case selection is mechanical. The exclusions behind it carry the proof. |
| What history matters at an indicator? | GrammarHistorySelection → GrammarExplicitHistory and GrammarKeyInteriorReplay | S25 uses the dash/question and property exclusions. S26 uses the line-stamp equivalence. S25 does not assume S26. |
| Where does the alias proof get its information? | UndefinedAliasAtStep → GrammarJournalAliasGuard → GrammarJournalStreamRun → GrammarAnchorJournal | For S41, follow the coverage of anchors in the current document. Only one direction of coverage is required. |
| What prevents a nested value from losing its parent? | GrammarTrailingClosure and GrammarDanglingClosure → GrammarMapSibling and GrammarSequenceSibling | For S30 and S36, locate the original mapping or sequence frame after earlier children. |
| Which shape arguments are shared? | UniversalShape27 → ShapeFrontierAll → FlowValueWitness. Then ActualTripleSeparation.actual_last_two | P27 uses closers in actual filtered output. P30 and P36 project one conjunction. |
| Why is the trace unconditional? | CloseKeyRoute → KeyContentComplete.remaining_key_demand_all → KeyAheadComplete and KeyCloseComplete → ContentComplete806 | Follow the three origins of the outstanding key demand. The universal witness requires no successful parse premise. |

## What changed since the first map

[The original map](https://github.com/metalogiclabs/L4YAML/blob/e59e649f071ceba8aed225b613c2fcd1876f2870/Review.md) covered 419 supporting modules. [Integration](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/job/164343946589) compared the duplicate seed definitions, removed the local copy and rewired [OwedSeedClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/OwedSeedClosure.lean) to [upstream OwedSeedPrice](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/OwedSeedPrice.lean). The upstream module is outside the new subtree. The links below point into the integrated commit even though this guide lives on a separate review branch.

The table carries forward the earlier declaration walk with that adjustment. The module counts for every one of the 38 roots agree with the integrated audit. The integrated TSVs above are authoritative for exact declaration membership. Counts alone cannot establish set equality. P30 and P36 are both indexed from their shared conjunction.

## Per-leaf audit

The Lean walk follows constants mentioned in the proof terms inside the new Section77 modules. S means scanner, P means parser shape, T means trace. Counts overlap across rows. The roles below are reading suggestions, not measurements of difficulty or claims of minimality.

| Root | Declarations | Supporting modules |
| --- | ---: | ---: |
| S0 | 3245 | 177 |
| S1 | 3228 | 170 |
| S2 | 3228 | 170 |
| S3 | 3228 | 170 |
| S4 | 3228 | 170 |
| S5 | 3228 | 170 |
| S6 | 3228 | 170 |
| S7 | 3228 | 170 |
| S12 | 3228 | 170 |
| S14 | 3228 | 170 |
| S16 | 3228 | 170 |
| S17 | 3228 | 170 |
| S18 | 3228 | 170 |
| S19 | 3015 | 170 |
| S20 | 3228 | 170 |
| S21 | 3228 | 170 |
| S22 | 3244 | 172 |
| S23 | 3228 | 170 |
| S24 | 3228 | 170 |
| S25 | 3595 | 190 |
| S26 | 3609 | 191 |
| S30 | 3307 | 182 |
| S32 | 3228 | 170 |
| S33 | 1965 | 117 |
| S34 | 3228 | 170 |
| S35 | 3228 | 170 |
| S36 | 3485 | 194 |
| S38 | 3228 | 170 |
| S40 | 3228 | 170 |
| S41 | 2735 | 153 |
| S42 | 3295 | 173 |
| S44 | 3228 | 170 |
| S45 | 3228 | 170 |
| S46 | 3228 | 170 |
| P27 | 1462 | 31 |
| P30 | 3114 | 115 |
| P36 | 3114 | 115 |
| T | 350 | 25 |

## Supporting modules

### scan and shape (10)

Module | Lines | Used by | Review role
---|---:|---|---
[FlowFollowTransport](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowFollowTransport.lean) | 641 | S 25–26 · P 27, 30, 36 | Supporting proof
[FlowPropertyTransport](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPropertyTransport.lean) | 756 | S 19, 25–26, 30, 36 · P 27, 30, 36 | Supporting proof
[FrozenBlockPrefix](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FrozenBlockPrefix.lean) | 133 | S 19, 25–26 · P 30, 36 | Supporting proof
[PendingLineOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PendingLineOrigin.lean) | 329 | S 25–26 · P 30, 36 | Supporting proof
[PropertyProducerOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyProducerOrigin.lean) | 326 | S 19, 25–26 · P 30, 36 | Supporting proof
[ReservationMarks](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ReservationMarks.lean) | 128 | S 25–26 · P 30, 36 | Supporting proof
[ScannerOrder](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ScannerOrder.lean) | 116 | S 25–26 · P 30, 36 | Supporting proof
[TopKeyTransport](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TopKeyTransport.lean) | 94 | S 19, 25–26 · P 27, 30, 36 | Supporting proof
[ValueProducerOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ValueProducerOrigin.lean) | 419 | S 19, 25–26 · P 30, 36 | Supporting proof
[ValueStampPersistence](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ValueStampPersistence.lean) | 205 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 · P 30, 36 | Supporting proof

### scan and trace (1)

Module | Lines | Used by | Review role
---|---:|---|---
[FlowMarkerGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowMarkerGate.lean) | 105 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 · T | Supporting proof

### trace (24)

Module | Lines | Used by | Review role
---|---:|---|---
[AliasBoundedTransport](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/AliasBoundedTransport.lean) | 63 | T | Supporting proof
[CloseKeyRoute](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/CloseKeyRoute.lean) | 205 | T | **Main argument**
[ContentComplete806](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ContentComplete806.lean) | 26 | T | Short application
[ContentFrontierClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ContentFrontierClosure.lean) | 285 | T | Supporting proof
[FinishedParkGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FinishedParkGate.lean) | 207 | T | Supporting proof
[FreshFlowComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FreshFlowComplete.lean) | 92 | T | Supporting proof
[FreshWhiteComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FreshWhiteComplete.lean) | 514 | T | Supporting proof
[FutureKeyOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FutureKeyOrigin.lean) | 125 | T | Supporting proof
[IndicatorKindClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/IndicatorKindClosure.lean) | 595 | T | Supporting proof
[InheritedPropertyGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/InheritedPropertyGate.lean) | 107 | T | Supporting proof
[InheritedRunComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/InheritedRunComplete.lean) | 140 | T | Supporting proof
[KeyAheadComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyAheadComplete.lean) | 138 | T | **Main argument**
[KeyCloseComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyCloseComplete.lean) | 74 | T | **Main argument**
[KeyContentComplete](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyContentComplete.lean) | 238 | T | **Main argument**
[KeyDemandFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyDemandFrontier.lean) | 226 | T | Supporting proof
[KeySeqGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeySeqGate.lean) | 173 | T | Supporting proof
[KeyWhiteGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyWhiteGate.lean) | 81 | T | Supporting proof
[PropertyDoubleOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyDoubleOrigin.lean) | 338 | T | Supporting proof
[PropertyOriginFold](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyOriginFold.lean) | 305 | T | Supporting proof
[PropertyRouteCarrier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyRouteCarrier.lean) | 261 | T | Supporting proof
[PropertySeqAtRoute](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertySeqAtRoute.lean) | 71 | T | Supporting proof
[PropertySingleOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertySingleOrigin.lean) | 135 | T | Supporting proof
[RepairedTraceCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RepairedTraceCut.lean) | 48 | T | Supporting proof
[TraceIndicatorRoute](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TraceIndicatorRoute.lean) | 379 | T | Supporting proof

### shape (121)

Module | Lines | Used by | Review role
---|---:|---|---
[ActualAliasSeparation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualAliasSeparation.lean) | 431 | P 30, 36 | Supporting proof
[ActualAtomFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualAtomFollower.lean) | 349 | P 30, 36 | Supporting proof
[ActualBalanceComposition](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualBalanceComposition.lean) | 559 | P 30, 36 | Supporting proof
[ActualBlockLineStart](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualBlockLineStart.lean) | 102 | P 30, 36 | Supporting proof
[ActualBlockOwner](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualBlockOwner.lean) | 319 | P 30, 36 | Supporting proof
[ActualBlockTopLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualBlockTopLanding.lean) | 211 | P 30, 36 | Supporting proof
[ActualClosedSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualClosedSpan.lean) | 263 | P 30, 36 | Supporting proof
[ActualContentBalance](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualContentBalance.lean) | 94 | P 30, 36 | Supporting proof
[ActualFlowSibling](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualFlowSibling.lean) | 525 | P 30, 36 | Supporting proof
[ActualIndentlessReceipt](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualIndentlessReceipt.lean) | 168 | P 30, 36 | Supporting proof
[ActualIndicatorSibling](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualIndicatorSibling.lean) | 397 | P 30, 36 | Supporting proof
[ActualMapFlag](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualMapFlag.lean) | 111 | P 30, 36 | Supporting proof
[ActualMapNodeClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualMapNodeClosure.lean) | 273 | P 30, 36 | Supporting proof
[ActualMappingChild](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualMappingChild.lean) | 82 | P 30, 36 | Supporting proof
[ActualMappingKey](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualMappingKey.lean) | 148 | P 30, 36 | Supporting proof
[ActualParserFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualParserFrontier.lean) | 26 | P 30, 36 | Supporting proof
[ActualPropertyFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualPropertyFrontier.lean) | 122 | P 30, 36 | Supporting proof
[ActualPropertySibling](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualPropertySibling.lean) | 368 | P 30, 36 | Supporting proof
[ActualRearmedBodyMarker](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualRearmedBodyMarker.lean) | 80 | P 30, 36 | Supporting proof
[ActualSiblingPair](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualSiblingPair.lean) | 500 | P 30, 36 | Supporting proof
[ActualTripleSeparation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualTripleSeparation.lean) | 302 | P 30, 36 | **Main argument**
[ActualUnwindFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualUnwindFollower.lean) | 625 | P 30, 36 | Supporting proof
[ActualUnwindLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ActualUnwindLanding.lean) | 297 | P 30, 36 | Supporting proof
[AliasColonContinuation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/AliasColonContinuation.lean) | 49 | P 30, 36 | Supporting proof
[AliasDispatchColon](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/AliasDispatchColon.lean) | 74 | P 30, 36 | Supporting proof
[AllBlockTop](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/AllBlockTop.lean) | 291 | P 27, 30, 36 | Supporting proof
[AtLevelPropertyGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/AtLevelPropertyGuard.lean) | 197 | P 30, 36 | Supporting proof
[BlockLoopStops](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockLoopStops.lean) | 109 | P 30, 36 | Supporting proof
[BlockOpeningFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockOpeningFollower.lean) | 420 | P 30, 36 | Supporting proof
[BlockOwnerSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockOwnerSpan.lean) | 104 | P 30, 36 | Supporting proof
[BlockParserFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockParserFloor.lean) | 984 | P 30, 36 | Supporting proof
[BlockStartOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockStartOrigin.lean) | 311 | P 30, 36 | Supporting proof
[BoundaryOnlyFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BoundaryOnlyFrontier.lean) | 118 | P 30, 36 | Supporting proof
[CompletedDanglingColon](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/CompletedDanglingColon.lean) | 171 | P 30, 36 | Supporting proof
[CompletedGapRefutation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/CompletedGapRefutation.lean) | 104 | P 30, 36 | Supporting proof
[CompletedParkFacts](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/CompletedParkFacts.lean) | 188 | P 30, 36 | Supporting proof
[CrossedPropertyGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/CrossedPropertyGuard.lean) | 233 | P 30, 36 | Supporting proof
[DanglingContentRelay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DanglingContentRelay.lean) | 129 | P 30, 36 | Supporting proof
[DanglingFlowRelay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DanglingFlowRelay.lean) | 119 | P 30, 36 | Supporting proof
[DanglingStepCases](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DanglingStepCases.lean) | 93 | P 30, 36 | Supporting proof
[DispatchRootEnd](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DispatchRootEnd.lean) | 297 | P 30, 36 | Supporting proof
[DocumentProgress](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DocumentProgress.lean) | 226 | P 30, 36 | Supporting proof
[DocumentRaised](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/DocumentRaised.lean) | 213 | P 30, 36 | Supporting proof
[EntrySiteClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/EntrySiteClosure.lean) | 133 | P 30, 36 | Supporting proof
[ExplicitLineClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ExplicitLineClosure.lean) | 333 | P 30, 36 | Supporting proof
[FilteredRootAtomFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FilteredRootAtomFollower.lean) | 81 | P 30, 36 | Supporting proof
[FilteredRootBlockFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FilteredRootBlockFollower.lean) | 96 | P 30, 36 | Supporting proof
[FirstPropertyClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FirstPropertyClosure.lean) | 166 | P 30, 36 | Supporting proof
[FlowAlphabet](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowAlphabet.lean) | 306 | P 27, 30, 36 | Supporting proof
[FlowCloseReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowCloseReduction.lean) | 664 | P 27 | **Main argument**
[FlowCloserType](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowCloserType.lean) | 125 | P 27 | Supporting proof
[FlowEntryReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowEntryReduction.lean) | 412 | P 27 | Supporting proof
[FlowFloorPayer](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowFloorPayer.lean) | 55 | P 27 | Supporting proof
[FlowFollowGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowFollowGate.lean) | 184 | P 27 | Supporting proof
[FlowGapRefutation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowGapRefutation.lean) | 142 | P 30, 36 | Supporting proof
[FlowInterior](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowInterior.lean) | 92 | P 27 | Supporting proof
[FlowKeyCarrier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowKeyCarrier.lean) | 274 | P 27, 30, 36 | Supporting proof
[FlowKeyOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowKeyOrigin.lean) | 390 | P 27, 30, 36 | Supporting proof
[FlowKeyPrevious](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowKeyPrevious.lean) | 544 | P 27 | Supporting proof
[FlowLoopNoSeparator](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowLoopNoSeparator.lean) | 26 | P 27 | Supporting proof
[FlowNodeEnd](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowNodeEnd.lean) | 191 | P 27 | Supporting proof
[FlowNodeFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowNodeFollower.lean) | 69 | P 27 | Supporting proof
[FlowNodeNoKey](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowNodeNoKey.lean) | 118 | P 27 | Supporting proof
[FlowNodeSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowNodeSpan.lean) | 201 | P 27 | Supporting proof
[FlowPropertyLayout](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPropertyLayout.lean) | 365 | P 27, 30, 36 | Supporting proof
[FlowValueReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowValueReduction.lean) | 375 | P 27 | Supporting proof
[FlowValueWitness](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowValueWitness.lean) | 1143 | P 27, 30, 36 | **Main argument**
[FrozenKeyPrefix](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FrozenKeyPrefix.lean) | 152 | P 30, 36 | Supporting proof
[FuelClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FuelClosure.lean) | 96 | P 30, 36 | Supporting proof
[ImplicitValueGate](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ImplicitValueGate.lean) | 369 | P 30, 36 | Supporting proof
[InitialExpect](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/InitialExpect.lean) | 35 | P 27, 30, 36 | Supporting proof
[KeyProducerOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeyProducerOrigin.lean) | 384 | P 30, 36 | Supporting proof
[KeySiteCoordinateReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/KeySiteCoordinateReduction.lean) | 84 | P 30, 36 | Supporting proof
[LineBoundClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/LineBoundClosure.lean) | 82 | P 30, 36 | Supporting proof
[LiveRootReservation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/LiveRootReservation.lean) | 214 | P 30, 36 | Supporting proof
[NarrowFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/NarrowFrontier.lean) | 39 | P 30, 36 | Supporting proof
[ParserFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ParserFloor.lean) | 994 | P 27, 30, 36 | Supporting proof
[PreRootBlockEnd](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PreRootBlockEnd.lean) | 118 | P 30, 36 | Supporting proof
[PropertyIndentFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyIndentFloor.lean) | 154 | P 30, 36 | Supporting proof
[PropertyOrder](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyOrder.lean) | 100 | P 30, 36 | Supporting proof
[PropertyParkRefutation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyParkRefutation.lean) | 163 | P 30, 36 | Supporting proof
[PropertyReservation](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertyReservation.lean) | 211 | P 30, 36 | Supporting proof
[PropertySiteFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/PropertySiteFloor.lean) | 156 | P 30, 36 | Supporting proof
[RawAliasOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RawAliasOrigin.lean) | 136 | P 30, 36 | Supporting proof
[RawRootAtomFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RawRootAtomFollower.lean) | 210 | P 30, 36 | Supporting proof
[RawRootBlockFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RawRootBlockFollower.lean) | 212 | P 30, 36 | Supporting proof
[ResolvedSiblingPair](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ResolvedSiblingPair.lean) | 64 | P 30, 36 | Supporting proof
[RootAliasClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAliasClosure.lean) | 142 | P 30, 36 | Supporting proof
[RootAliasDepth](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAliasDepth.lean) | 83 | P 30, 36 | Supporting proof
[RootAliasPredecessor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAliasPredecessor.lean) | 138 | P 30, 36 | Supporting proof
[RootAtomColon](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAtomColon.lean) | 125 | P 30, 36 | Supporting proof
[RootAtomNext](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAtomNext.lean) | 120 | P 30, 36 | Supporting proof
[RootAtomProducer](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAtomProducer.lean) | 214 | P 30, 36 | Supporting proof
[RootAtomTransition](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAtomTransition.lean) | 133 | P 30, 36 | Supporting proof
[RootAtomicParser](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootAtomicParser.lean) | 136 | P 30, 36 | Supporting proof
[RootBlockBalanceReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootBlockBalanceReduction.lean) | 116 | P 30, 36 | Supporting proof
[RootBlockExit](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootBlockExit.lean) | 91 | P 30, 36 | Supporting proof
[RootBoundaryGuards](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootBoundaryGuards.lean) | 116 | P 30, 36 | Supporting proof
[RootDepthBasis](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootDepthBasis.lean) | 72 | P 30, 36 | Supporting proof
[RootEntryDepth](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootEntryDepth.lean) | 334 | P 30, 36 | Supporting proof
[RootFlowEntryDepth](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootFlowEntryDepth.lean) | 354 | P 30, 36 | Supporting proof
[RootHeadDepth](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootHeadDepth.lean) | 77 | P 30, 36 | Supporting proof
[RootIndicatorExclusion](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootIndicatorExclusion.lean) | 120 | P 30, 36 | Supporting proof
[RootParserReduction](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootParserReduction.lean) | 220 | P 30, 36 | Supporting proof
[RootPropertyParserDepth](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootPropertyParserDepth.lean) | 78 | P 30, 36 | Supporting proof
[RootPropertyRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootPropertyRun.lean) | 208 | P 30, 36 | Supporting proof
[RootSavedGap](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootSavedGap.lean) | 158 | P 30, 36 | Supporting proof
[RootStreamStartUniqueness](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RootStreamStartUniqueness.lean) | 302 | P 30, 36 | Supporting proof
[S0Closure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/S0Closure.lean) | 76 | P 30, 36 | Supporting proof
[SecondPropertyClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/SecondPropertyClosure.lean) | 280 | P 30, 36 | Supporting proof
[ShapeFrontierAll](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ShapeFrontierAll.lean) | 17 | P 27 | Short application
[TokenLines](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TokenLines.lean) | 204 | P 30, 36 | Supporting proof
[TopBlockClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TopBlockClosure.lean) | 289 | P 27, 30, 36 | Supporting proof
[TopBlockPayer](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TopBlockPayer.lean) | 32 | P 30, 36 | Supporting proof
[TopDepthBasis](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TopDepthBasis.lean) | 52 | P 27, 30, 36 | Supporting proof
[TrailingFrontier](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TrailingFrontier.lean) | 435 | P 30, 36 | Supporting proof
[TypedDepthBridge](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TypedDepthBridge.lean) | 127 | P 27, 30, 36 | Supporting proof
[TypedFlowClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TypedFlowClosure.lean) | 500 | P 27, 30, 36 | Supporting proof
[TypedStackSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TypedStackSpan.lean) | 24 | P 27 | Supporting proof
[UniversalShape27](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/UniversalShape27.lean) | 13 | P 27 | Short application
[ValueOwnerReceipt](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ValueOwnerReceipt.lean) | 111 | P 30, 36 | Supporting proof

### scan (262)

Module | Lines | Used by | Review role
---|---:|---|---
[BareDocumentAtStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BareDocumentAtStep.lean) | 278 | S 36 | Supporting proof
[BlockScalarSourceAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/BlockScalarSourceAccept.lean) | 164 | S 0 | Supporting proof
[FlowCommentFoldLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowCommentFoldLanding.lean) | 97 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowCommentSeparatorTransport](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowCommentSeparatorTransport.lean) | 257 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowCommentTypedStop](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowCommentTypedStop.lean) | 293 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowEofLeaf](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowEofLeaf.lean) | 41 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainExactMarker](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPlainExactMarker.lean) | 245 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulFold](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPlainSuccessfulFold.lean) | 163 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPlainSuccessfulSpan.lean) | 110 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulStop](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/FlowPlainSuccessfulStop.lean) | 93 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAcceptancePlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAcceptancePlan.lean) | 85 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarActualStops](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarActualStops.lean) | 27 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAliasBare](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAliasBare.lean) | 99 | S 36 | Supporting proof
[GrammarAliasTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAliasTrailing.lean) | 32 | S 30, 36 | Supporting proof
[GrammarAlignedEntryPhase](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAlignedEntryPhase.lean) | 86 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAnchorJournal](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAnchorJournal.lean) | 222 | S 19, 30, 36, 41 | Supporting proof
[GrammarAtomicBoundary](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAtomicBoundary.lean) | 139 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAtomicPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarAtomicPlan.lean) | 50 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBadTabLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBadTabLanding.lean) | 308 | S 0 | Supporting proof
[GrammarBadTabPhase](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBadTabPhase.lean) | 180 | S 0 | Supporting proof
[GrammarBareClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBareClosure.lean) | 244 | S 36 | **Main argument**
[GrammarBareOwnerTail](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBareOwnerTail.lean) | 186 | S 36 | Supporting proof
[GrammarBlockColonLine](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockColonLine.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockCustody](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockCustody.lean) | 207 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeyOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockKeyOrigin.lean) | 188 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeyParkedStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockKeyParkedStep.lean) | 117 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeySource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockKeySource.lean) | 369 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerLicense](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockOwnerLicense.lean) | 129 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockOwnerNative.lean) | 132 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockOwnerPlan.lean) | 315 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerWarrant](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockOwnerWarrant.lean) | 243 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainOwnedReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPlainOwnedReplay.lean) | 75 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainOwnerStop](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPlainOwnerStop.lean) | 308 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPlainReplay.lean) | 78 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainSource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPlainSource.lean) | 387 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPropertyGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertyGuard.lean) | 203 | S 19 | Supporting proof
[GrammarBlockPropertyHistory](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertyHistory.lean) | 548 | S 19, 36 | Supporting proof
[GrammarBlockPropertyKeyProgram](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertyKeyProgram.lean) | 183 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertySchedule](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertySchedule.lean) | 663 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertyScheduleNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertyScheduleNative.lean) | 329 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertyStreamPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockPropertyStreamPlan.lean) | 134 | S 19, 30, 36 | Supporting proof
[GrammarBlockScalarSuccess](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockScalarSuccess.lean) | 38 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockSuccessfulPart](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBlockSuccessfulPart.lean) | 129 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBorrowedWhite](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBorrowedWhite.lean) | 281 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBracketReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarBracketReplay.lean) | 52 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarCollectionInterior](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarCollectionInterior.lean) | 162 | S 30, 36 | Supporting proof
[GrammarCollectionLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarCollectionLanding.lean) | 93 | S 30, 36 | Supporting proof
[GrammarColonTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarColonTab.lean) | 130 | S 0 | Supporting proof
[GrammarContextTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarContextTape.lean) | 223 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDanglingBody](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDanglingBody.lean) | 380 | S 36 | Supporting proof
[GrammarDanglingClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDanglingClosure.lean) | 114 | S 36 | **Main argument**
[GrammarDanglingSource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDanglingSource.lean) | 151 | S 36 | Supporting proof
[GrammarDanglingStream](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDanglingStream.lean) | 252 | S 36 | Supporting proof
[GrammarDanglingTail](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDanglingTail.lean) | 404 | S 36 | Supporting proof
[GrammarDispatchChoice](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDispatchChoice.lean) | 71 | S 0, 25–26, 30, 36 | Supporting proof
[GrammarDocumentEndCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDocumentEndCut.lean) | 136 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDocumentWindow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDocumentWindow.lean) | 79 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDualFlowAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarDualFlowAccept.lean) | 141 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryLineHistory](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryLineHistory.lean) | 93 | S 19, 25–26, 36 | Supporting proof
[GrammarEntryLineTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryLineTab.lean) | 108 | S 0 | Supporting proof
[GrammarEntryMeasure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryMeasure.lean) | 130 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarEntryOrigin](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryOrigin.lean) | 53 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryPhaseCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryPhaseCut.lean) | 30 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryPhaseGrammar](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryPhaseGrammar.lean) | 186 | S 19, 30, 36 | Supporting proof
[GrammarEntryPhaseTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryPhaseTape.lean) | 144 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryRenewal](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryRenewal.lean) | 84 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarEntryTab.lean) | 215 | S 0, 19, 25–26 | Supporting proof
[GrammarExplicitHistory](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarExplicitHistory.lean) | 555 | S 25–26, 30, 36 | Supporting proof
[GrammarExplicitOriginAlignment](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarExplicitOriginAlignment.lean) | 148 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarExplicitSpanCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarExplicitSpanCut.lean) | 50 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarExplicitSpanTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarExplicitSpanTape.lean) | 196 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFirstDash](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFirstDash.lean) | 373 | S 36 | Supporting proof
[GrammarFloorColon](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorColon.lean) | 199 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorContent](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorContent.lean) | 88 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorFlow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorFlow.lean) | 150 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorInterior](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorInterior.lean) | 416 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorQuestion](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorQuestion.lean) | 149 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorReplay.lean) | 315 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorUntil](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFloorUntil.lean) | 115 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowCloseTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowCloseTrailing.lean) | 66 | S 30 | Supporting proof
[GrammarFlowCommentNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowCommentNative.lean) | 469 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowCommon](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowCommon.lean) | 35 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowDanglingPark](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowDanglingPark.lean) | 274 | S 36 | Supporting proof
[GrammarFlowDirective](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowDirective.lean) | 23 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowFollowTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowFollowTape.lean) | 179 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowGlued](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowGlued.lean) | 131 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowLayout](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowLayout.lean) | 224 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowLayoutNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowLayoutNative.lean) | 52 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowPropertyGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowPropertyGuard.lean) | 83 | S 19 | Supporting proof
[GrammarFlowSeparationNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowSeparationNative.lean) | 115 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowSuccessfulPart](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowSuccessfulPart.lean) | 116 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowValueReady](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFlowValueReady.lean) | 145 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFrameRetention](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFrameRetention.lean) | 106 | S 30, 36 | Supporting proof
[GrammarFullPreprocessTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarFullPreprocessTab.lean) | 325 | S 0 | Supporting proof
[GrammarHashReady](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarHashReady.lean) | 180 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarHashReceipts](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarHashReceipts.lean) | 188 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarHistorySelection](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarHistorySelection.lean) | 632 | S 25–26 | **Main argument**
[GrammarIndicatorTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarIndicatorTab.lean) | 423 | S 0, 25–26, 30, 36 | Supporting proof
[GrammarJournalAliasGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalAliasGuard.lean) | 178 | S 41 | Supporting proof
[GrammarJournalBodyDelta](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalBodyDelta.lean) | 143 | S 41 | Supporting proof
[GrammarJournalBodyRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalBodyRun.lean) | 272 | S 41 | Supporting proof
[GrammarJournalFlow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalFlow.lean) | 238 | S 19, 30, 36, 41 | Supporting proof
[GrammarJournalFlowNext](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalFlowNext.lean) | 148 | S 19, 30, 36, 41 | Supporting proof
[GrammarJournalKeyProgram](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalKeyProgram.lean) | 199 | S 41 | Supporting proof
[GrammarJournalLayoutEntry](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalLayoutEntry.lean) | 179 | S 41 | Supporting proof
[GrammarJournalNativeFlow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalNativeFlow.lean) | 398 | S 41 | Supporting proof
[GrammarJournalSchedule](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalSchedule.lean) | 352 | S 41 | Supporting proof
[GrammarJournalScheduleNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalScheduleNative.lean) | 102 | S 41 | Supporting proof
[GrammarJournalStreamPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalStreamPlan.lean) | 150 | S 41 | Supporting proof
[GrammarJournalStreamRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarJournalStreamRun.lean) | 140 | S 41 | Supporting proof
[GrammarKeyInteriorReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarKeyInteriorReplay.lean) | 287 | S 25–26, 30, 36 | Supporting proof
[GrammarKeyLineWitness](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarKeyLineWitness.lean) | 193 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarKeyStampReplay](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarKeyStampReplay.lean) | 92 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutAliasBare](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutAliasBare.lean) | 225 | S 36 | Supporting proof
[GrammarLayoutAliasTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutAliasTrailing.lean) | 226 | S 30 | Supporting proof
[GrammarLayoutBodyRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutBodyRun.lean) | 249 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutEntry](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutEntry.lean) | 93 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutKeyProgram](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutKeyProgram.lean) | 156 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutNativeCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutNativeCut.lean) | 168 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutNativeStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutNativeStep.lean) | 250 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutPlainFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutPlainFloor.lean) | 128 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutQuoteFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutQuoteFloor.lean) | 215 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutQuoteTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutQuoteTrailing.lean) | 249 | S 30 | Supporting proof
[GrammarLayoutRole](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutRole.lean) | 238 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutRoleNext](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutRoleNext.lean) | 143 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutSchedule](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutSchedule.lean) | 434 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutScheduleNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutScheduleNative.lean) | 219 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutStreamPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutStreamPlan.lean) | 134 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutStreamRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLayoutStreamRun.lean) | 221 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedBodyCursor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedBodyCursor.lean) | 158 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedDispatch](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedDispatch.lean) | 438 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedExecution](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedExecution.lean) | 353 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedKeyExec](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedKeyExec.lean) | 126 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedKeyProgram](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedKeyProgram.lean) | 175 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedStreamRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLicensedStreamRun.lean) | 49 | S 19, 30, 36 | Supporting proof
[GrammarLineStamp](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLineStamp.lean) | 282 | S 19, 25–26 | Supporting proof
[GrammarLiveFlowKey](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarLiveFlowKey.lean) | 287 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarMapFrameGuard](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarMapFrameGuard.lean) | 148 | S 30, 36 | Supporting proof
[GrammarMapNativeKind](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarMapNativeKind.lean) | 110 | S 30, 36 | Supporting proof
[GrammarMapSibling](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarMapSibling.lean) | 308 | S 30, 36 | Supporting proof
[GrammarNativeEntryMark](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativeEntryMark.lean) | 98 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativeLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativeLanding.lean) | 114 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativePhaseStack](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativePhaseStack.lean) | 394 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativePropertyPhase](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativePropertyPhase.lean) | 139 | S 19, 30, 36 | Supporting proof
[GrammarNativeQuoteSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativeQuoteSpan.lean) | 83 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativeSuccessAdvance](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNativeSuccessAdvance.lean) | 120 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNormalizedFold](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarNormalizedFold.lean) | 75 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOriginAlignment](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOriginAlignment.lean) | 212 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOriginLedger](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOriginLedger.lean) | 71 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOuterTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOuterTrailing.lean) | 74 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedColonCut.lean) | 171 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonGrammar](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedColonGrammar.lean) | 452 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedColonTape.lean) | 318 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedCut.lean) | 37 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedDispatch](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedDispatch.lean) | 32 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedFlowSeek](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedFlowSeek.lean) | 82 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedQuestionAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnedQuestionAccept.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnerLandingFrame](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarOwnerLandingFrame.lean) | 61 | S 30, 36 | Supporting proof
[GrammarPhaseFlowAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPhaseFlowAccept.lean) | 118 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainAcceptance](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPlainAcceptance.lean) | 88 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainDispatchAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPlainDispatchAccept.lean) | 55 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainGuardTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPlainGuardTape.lean) | 26 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | **Main argument**
[GrammarPreprocessTab](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPreprocessTab.lean) | 100 | S 0 | Supporting proof
[GrammarPropertyBodyRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyBodyRun.lean) | 336 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFlowNext](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyFlowNext.lean) | 148 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFlowPhase](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyFlowPhase.lean) | 289 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFollower](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyFollower.lean) | 196 | S 19, 30, 36 | Supporting proof
[GrammarPropertyGuardAll](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyGuardAll.lean) | 212 | S 19 | Supporting proof
[GrammarPropertyHistory](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyHistory.lean) | 235 | S 19, 25–26, 30, 36 | Supporting proof
[GrammarPropertyLayoutEntry](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyLayoutEntry.lean) | 179 | S 19, 30, 36 | Supporting proof
[GrammarPropertyLexical](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyLexical.lean) | 30 | S 19, 30, 36 | Supporting proof
[GrammarPropertyNativeFlow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyNativeFlow.lean) | 296 | S 19, 30, 36 | Supporting proof
[GrammarPropertyRunReceipt](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyRunReceipt.lean) | 85 | S 19, 30, 36 | Supporting proof
[GrammarPropertyStreamRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarPropertyStreamRun.lean) | 268 | S 19, 30, 36 | Supporting proof
[GrammarQuoteAcceptance](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarQuoteAcceptance.lean) | 107 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarQuoteFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarQuoteFloor.lean) | 211 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarQuoteTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarQuoteTrailing.lean) | 222 | S 1–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalBlockHead](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalBlockHead.lean) | 57 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalBodyRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalBodyRun.lean) | 169 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalFlowHead](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalFlowHead.lean) | 81 | S 0 | Supporting proof
[GrammarRenewalNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalNative.lean) | 134 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalQuote](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalQuote.lean) | 58 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40, 42, 44–46 | Supporting proof
[GrammarRenewalScalarAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalScalarAccept.lean) | 127 | S 0 | Supporting proof
[GrammarRenewalScalarHeader](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalScalarHeader.lean) | 156 | S 0 | Supporting proof
[GrammarRenewalSchedule](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalSchedule.lean) | 333 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalStreamPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalStreamPlan.lean) | 106 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalStreamRun](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRenewalStreamRun.lean) | 156 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleCut.lean) | 34 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleFlowPlan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleFlowPlan.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleFlowSeek](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleFlowSeek.lean) | 152 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleGrammar](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleGrammar.lean) | 212 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleIndicators](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleIndicators.lean) | 325 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleNative](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleNative.lean) | 184 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoleTape.lean) | 148 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRootFlow](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRootFlow.lean) | 24 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoute](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRoute.lean) | 298 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarRouteAtoms](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRouteAtoms.lean) | 296 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarRouteSource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarRouteSource.lean) | 221 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarScalarHeader](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarScalarHeader.lean) | 111 | S 0 | Supporting proof
[GrammarSequenceJournal](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSequenceJournal.lean) | 117 | S 30, 36 | Supporting proof
[GrammarSequenceSibling](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSequenceSibling.lean) | 162 | S 30, 36 | Supporting proof
[GrammarSignificant](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSignificant.lean) | 96 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSourceQuote](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSourceQuote.lean) | 37 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSourceTabFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSourceTabFloor.lean) | 264 | S 0 | Supporting proof
[GrammarSourceTapeSpan](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSourceTapeSpan.lean) | 69 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSpanColonAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSpanColonAccept.lean) | 53 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSpanQuestionAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSpanQuestionAccept.lean) | 56 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarStreamClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarStreamClosure.lean) | 272 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | **Main argument**
[GrammarSuccessAnchorUntil](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSuccessAnchorUntil.lean) | 77 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessPlainNoFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSuccessPlainNoFloor.lean) | 125 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessPropertyUntil](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSuccessPropertyUntil.lean) | 126 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessQuoteUntil](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSuccessQuoteUntil.lean) | 144 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessfulRecipe](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarSuccessfulRecipe.lean) | 85 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTagLexical](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTagLexical.lean) | 61 | S 19 | Supporting proof
[GrammarTapeAlias](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTapeAlias.lean) | 62 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeAnchor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTapeAnchor.lean) | 39 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeDirective](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTapeDirective.lean) | 51 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeNext](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTapeNext.lean) | 39 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeTag](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTapeTag.lean) | 67 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedFlowAccept](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTrackedFlowAccept.lean) | 146 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedQuoteSeek](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTrackedQuoteSeek.lean) | 61 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedSpanCut](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTrackedSpanCut.lean) | 99 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedSpanTape](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTrackedSpanTape.lean) | 158 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrailingClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarTrailingClosure.lean) | 314 | S 30 | **Main argument**
[GrammarUnwindTrailing](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/GrammarUnwindTrailing.lean) | 171 | S 30, 36 | Supporting proof
[HashBoundarySource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/HashBoundarySource.lean) | 51 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[NoFlowEndAtStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/NoFlowEndAtStep.lean) | 254 | S 1–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[NodePropertyAtStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/NodePropertyAtStep.lean) | 273 | S 19 | Supporting proof
[OwedSeedClosure](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/OwedSeedClosure.lean) | 58 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[QuotedFloorWalk](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/QuotedFloorWalk.lean) | 247 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedMarkerWalk](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/QuotedMarkerWalk.lean) | 68 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedSentinel](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/QuotedSentinel.lean) | 138 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedTabFold](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/QuotedTabFold.lean) | 61 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedTabWalk](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/QuotedTabWalk.lean) | 234 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[RefusalEndReceipt](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RefusalEndReceipt.lean) | 28 | S 0–7, 12, 14, 16–18, 20–26, 32–36, 38, 40, 42, 44–46 | Supporting proof
[RefusalFlowEnd](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RefusalFlowEnd.lean) | 17 | S 0–7, 12, 14, 16–18, 20–26, 32–36, 38, 40, 42, 44–46 | Supporting proof
[RefusalLocal](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/RefusalLocal.lean) | 147 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[ScalarTabContent](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/ScalarTabContent.lean) | 146 | S 0 | Supporting proof
[SkipLineSound](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/SkipLineSound.lean) | 111 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[StreamAdjacent](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamAdjacent.lean) | 105 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[StreamBlock](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamBlock.lean) | 172 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamFresh](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamFresh.lean) | 105 | S 42 | Supporting proof
[StreamFusion](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamFusion.lean) | 52 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamGuardSource](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamGuardSource.lean) | 655 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | **Main argument**
[StreamGuardWalk](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamGuardWalk.lean) | 403 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamHash](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamHash.lean) | 208 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamHistory](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamHistory.lean) | 49 | S 26 | Supporting proof
[StreamIndicators](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamIndicators.lean) | 221 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamLanding](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamLanding.lean) | 157 | S 22, 36 | Supporting proof
[StreamLast](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamLast.lean) | 91 | S 42 | Supporting proof
[StreamMarker](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamMarker.lean) | 135 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[StreamPlainFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamPlainFloor.lean) | 18 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamQuoteFloor](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamQuoteFloor.lean) | 24 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamQuotes](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamQuotes.lean) | 413 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamShield](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamShield.lean) | 314 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[StreamSites](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamSites.lean) | 212 | S 0, 25–26, 42 | **Main argument**
[StreamStamp](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamStamp.lean) | 291 | S 25–26 | Supporting proof
[StreamTabSites](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamTabSites.lean) | 142 | S 0 | Supporting proof
[StreamTag](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamTag.lean) | 197 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamTail](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/StreamTail.lean) | 105 | S 22 | Supporting proof
[TrailingAtStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/TrailingAtStep.lean) | 290 | S 30 | Supporting proof
[UndefinedAliasAtStep](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77/UndefinedAliasAtStep.lean) | 266 | S 41 | Supporting proof

