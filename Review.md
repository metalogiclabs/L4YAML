# Review of §7.7 on 70e4849c

Closes the remaining 38 leaves of the existing §7.7 census on `200b83ed`. The [capstone](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77.lean) uses `iffGap_of_leaves` and `parse_iff_grammar_of_gap` unchanged.

```lean
lemma parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input
```

The theorem characterizes acceptance. It leaves document contents to the output theorems. The base remains `200b83ed`. The 59 existing leaf proofs and the 38 supplied here discharge all 97 types without changing the census register, parser, grammar or scanner.

## Integration with #948

[Devin's integration for Nicolas Rouquette](https://github.com/nasa-jpl/L4YAML/pull/948) supplied the separate default Section77 target and changed 528 theorem keywords to lemma for Rule 7. This version retains both. The import conflict began at `OwedSeedPrice.behindMark`. The seven declarations in the bundled file agree with the upstream source after removing comments and normalizing whitespace inside the namespace. [OwedSeedClosure](Tests/Guards/Proofs/Section77/OwedSeedClosure.lean) now imports [the existing module](Tests/Guards/Proofs/OwedSeedPrice.lean) directly. The extra 71-line copy was removed.

[Independent Lean 4.37.1 audit](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/job/164344026678) · [97 statements and per-leaf dependency tables](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/artifacts/18374224758) · [Joint import and suite checks](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/job/164344026604)

A clean capstone build completed 1,275 jobs. Lean elaborated all 47 scanner, 49 shape and one trace statements independently and replayed the capstone with `leanchecker --fresh`. The axiom output below matches the earlier fork build exactly. All 75 native decision sites come from existing library proofs.

## Review path

The leaf types come from your census. The search worked backwards from each error to the last reachable transition that could produce it, then grouped cases by the facts needed to rule out that transition. The split here is 34 scanner, 3 parser shape and 1 trace. The 59 existing proofs stay in use.

* **Scans.** Start with `StreamGuardSource` for the common cases. `GrammarHistorySelection.line_history_iff_stamp` narrows line history to a specific exclusion. At the relevant reachable block sites, an implicit value must not already carry the current line stamp. The question/dash part feeds 25 and the combined result feeds 26. This avoids retaining all earlier lines. `GrammarStreamClosure` handles 33. For 30 and 36, follow `GrammarTrailingClosure` and `GrammarDanglingClosure` back to their cursor witnesses. They distinguish a live collection from a document boundary, including at end of input.
* **Shape.** Restrict the proof to arrays actually produced by a successful filtered scan. For 27, `FlowValueWitness` transports a witness through filtering, `ShapeFrontierAll` uses the resulting closer guarantee and `UniversalShape27` applies it. For 30 and 36, `ActualTripleSeparation` excludes three consecutive properties and property followed by alias at the relevant sites. Both conclusions are projections of `actual_last_two`. An arbitrary token array need not have these properties.
* **Trace.** `CloseKeyRoute.remaining_key_demand_iff` combines three key-side conditions into one demand for an inherited colon. `KeyContentComplete.remaining_key_demand_all` separates content, property lookahead and matching-close origins. Follow `KeyCloseComplete` for the last one. `ContentComplete806` supplies the remaining content argument. This avoids three independent proofs of a shared obligation.

The file index below follows proof-term references separately for each new leaf. 262 modules support scans alone, 121 shape alone and 24 trace alone. Ten are shared by scans and shape, one by scans and trace. The 116-line root is mechanical wiring. All 418 supporting files contribute to the term.

## How this was produced

Heath Sanchez (Metalogic Labs / MathGraph) directed the research. AI generated the Lean files. Heath made no manual edits to them. GitHub Actions assembled and committed the result. The L4YAML team supplied the formalization, decomposition, existing proofs and census. The scripts rewrote imports, assembled the case splits and reduced the source. The account here reconstructs the argument from proofs and recorded experiments. There is no complete log of every exploratory choice.

The [assembly script](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/close.py) reads the existing payers, selects the remaining proof declarations, and checks that MathGraph's dependency closure agrees with a separate import walk. Withdrawing the target leaves no warranted modules in that model. This verifies dependency selection. It does not establish autonomous invention of every lemma or global minimality.

Import reachability retained too much. A [Lean declaration walk](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/Dependencies.lean) and [source reduction](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/trim.py) removed 91 files from the 511-file version. An [earlier reduction failed to rebuild](https://github.com/metalogiclabs/L4YAML/actions/runs/53032667411). We kept only the [rebuilt and replayed reduction](https://github.com/metalogiclabs/L4YAML/actions/runs/53037788839), 104,189 → 81,053 proof lines. Reusing the upstream seed module brings this to 80,982 proof lines in 419 files including the capstone.

## Exact axiom output

```text
'L4YAML.Tests.Guards.Section77.parse_iff_grammar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 L4YAML.Proofs.ScalarProduction.canStartPlainScalar_not_ws._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScalarProduction.canStartPlainScalar_not_ws._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScalarProduction.canStartPlainScalar_not_ws._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_4✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_5✝,
 L4YAML.Proofs.ScalarProduction.canStartPlain_implies_safe._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_4✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_5✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.ScalarProduction.headerChar_notWsLbBom._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.ScalarProduction.isDigitNotZero_indentDigit._native.native_decide.ax_1_5✝,
 L4YAML.Proofs.ScalarProduction.isDigitNotZero_indentDigit._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.ScalarProduction.isDigitNotZero_indentDigit._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.ScalarProduction.isDigitNotZero_isBlockHeaderChar._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.ScalarProduction.isDigitNotZero_isBlockHeaderChar._native.native_decide.ax_1_8✝,
 L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScalarProduction.parseBlockHeaderLoop_offset_preserves._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_4✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_5✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_8✝,
 L4YAML.Proofs.ScalarProduction.scanBlockScalar_prod._native.native_decide.ax_1_9✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockEntry_full_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockEntry_full_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectAnchorNameLoop_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectAnchorNameLoop_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectTagHandleLoop_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectTagHandleLoop_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectTagHandleLoop_run._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectTagHandleLoop_run._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectTagSuffixLoop_prod._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectTagSuffixLoop_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectTagSuffixLoop_run._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectTagSuffixLoop_run._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectVerbatimTagLoop_prod._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.StructureProduction.collectVerbatimTagLoop_prod._native.native_decide.ax_1_4✝,
 L4YAML.Proofs.StructureProduction.collectVerbatimTagLoop_run._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.StructureProduction.collectVerbatimTagLoop_run._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_10✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_11✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_8✝,
 L4YAML.Proofs.BlockScalarIndentFloor.scanBlockScalar_prod_at._native.native_decide.ax_1_9✝,
 L4YAML.Proofs.ScannerPlainContent.getLast_append_space._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerPlainContent.head_space._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerPlainContent.noColonSpaceProp_space._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScannerPlainContent.noFlowIndicatorsProp_space._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerPlainContent.noSpaceHashProp_space._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_linebreak._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_linebreak._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_linebreak._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_whitespace._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_whitespace._native.native_decide.ax_1_2✝,
 L4YAML.Proofs.ScannerPlainScalar.canStart_not_whitespace._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator._native.native_decide.ax_1_3✝,
 L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator._native.native_decide.ax_1_4✝,
 L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator._native.native_decide.ax_1_5✝,
 L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator._native.native_decide.ax_1_6✝,
 L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator._native.native_decide.ax_1_7✝,
 L4YAML.Proofs.ScannerProofs.isLineBreak_iff._native.native_decide.ax_1_1✝,
 L4YAML.Proofs.ScannerProofs.isLineBreak_iff._native.native_decide.ax_1_2✝]
```

# §7.7 proof review index

[Start at Section77.lean](https://github.com/metalogiclabs/L4YAML/blob/70e4849c33e50cfe20bf49435cbce48dc05df39c/Tests/Guards/Proofs/Section77.lean). Its 116 lines select the proofs for each row and invoke the existing capstone. This is the mechanical part. The 418 modules below contain 80,866 lines. Every one contributes a declaration to a new leaf, even though the import chain alone makes the division of labour difficult to see.

[Reproducible Lean walk](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136) · [Per-declaration tables and verifier](https://github.com/metalogiclabs/L4YAML/actions/runs/53072782136/artifacts/18374224758)

## Where to start

* **Scanner** — read GrammarHistorySelection for how the current line rules out an earlier implicit value at a question mark, dash or candidate colon. StreamSites and StreamGuardSource link local refusals to reachable source positions. GrammarBareClosure, GrammarTrailingClosure and GrammarDanglingClosure split boundary, body and end-of-input cases.
* **Shape** — start with the short applications in UniversalShape27 and ShapeFrontierAll, then look at FlowValueWitness and FlowCloseReduction for the substantive facts. ActualTripleSeparation proves two cases together. Identical dependency lists for 30 and 36 reflect projections from one conjunction.
* **Trace** — start with CloseKeyRoute, read the three cases in KeyContentComplete and follow the separate lookahead and matching-close arguments in KeyAheadComplete and KeyCloseComplete. ContentComplete806 connects these to the pre-existing decomposition.

## How to read the table

Each row reports which new proofs transitively reference declarations in the module, restricted to the Section77 namespace of modules. S denotes scanner, P parser shape and T trace. Ranges are inclusive. The flags identify selected review entry points and short applications. Supporting proofs can contain substantive mathematics. File size and fan-out do not measure proof difficulty. The table is ordered by the families that need each module.

### scan and shape (10)

Module | Lines | Used by | Review role
---|---:|---|---
[FlowFollowTransport](Tests/Guards/Proofs/Section77/FlowFollowTransport.lean) | 641 | S 25–26 · P 27, 30, 36 | Supporting proof
[FlowPropertyTransport](Tests/Guards/Proofs/Section77/FlowPropertyTransport.lean) | 756 | S 19, 25–26, 30, 36 · P 27, 30, 36 | Supporting proof
[FrozenBlockPrefix](Tests/Guards/Proofs/Section77/FrozenBlockPrefix.lean) | 133 | S 19, 25–26 · P 30, 36 | Supporting proof
[PendingLineOrigin](Tests/Guards/Proofs/Section77/PendingLineOrigin.lean) | 329 | S 25–26 · P 30, 36 | Supporting proof
[PropertyProducerOrigin](Tests/Guards/Proofs/Section77/PropertyProducerOrigin.lean) | 326 | S 19, 25–26 · P 30, 36 | Supporting proof
[ReservationMarks](Tests/Guards/Proofs/Section77/ReservationMarks.lean) | 128 | S 25–26 · P 30, 36 | Supporting proof
[ScannerOrder](Tests/Guards/Proofs/Section77/ScannerOrder.lean) | 116 | S 25–26 · P 30, 36 | Supporting proof
[TopKeyTransport](Tests/Guards/Proofs/Section77/TopKeyTransport.lean) | 94 | S 19, 25–26 · P 27, 30, 36 | Supporting proof
[ValueProducerOrigin](Tests/Guards/Proofs/Section77/ValueProducerOrigin.lean) | 419 | S 19, 25–26 · P 30, 36 | Supporting proof
[ValueStampPersistence](Tests/Guards/Proofs/Section77/ValueStampPersistence.lean) | 205 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 · P 30, 36 | Supporting proof

### scan and trace (1)

Module | Lines | Used by | Review role
---|---:|---|---
[FlowMarkerGate](Tests/Guards/Proofs/Section77/FlowMarkerGate.lean) | 105 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 · T | Supporting proof

### trace (24)

Module | Lines | Used by | Review role
---|---:|---|---
[AliasBoundedTransport](Tests/Guards/Proofs/Section77/AliasBoundedTransport.lean) | 63 | T | Supporting proof
[CloseKeyRoute](Tests/Guards/Proofs/Section77/CloseKeyRoute.lean) | 205 | T | **Main argument**
[ContentComplete806](Tests/Guards/Proofs/Section77/ContentComplete806.lean) | 26 | T | Short application
[ContentFrontierClosure](Tests/Guards/Proofs/Section77/ContentFrontierClosure.lean) | 285 | T | Supporting proof
[FinishedParkGate](Tests/Guards/Proofs/Section77/FinishedParkGate.lean) | 207 | T | Supporting proof
[FreshFlowComplete](Tests/Guards/Proofs/Section77/FreshFlowComplete.lean) | 92 | T | Supporting proof
[FreshWhiteComplete](Tests/Guards/Proofs/Section77/FreshWhiteComplete.lean) | 514 | T | Supporting proof
[FutureKeyOrigin](Tests/Guards/Proofs/Section77/FutureKeyOrigin.lean) | 125 | T | Supporting proof
[IndicatorKindClosure](Tests/Guards/Proofs/Section77/IndicatorKindClosure.lean) | 595 | T | Supporting proof
[InheritedPropertyGate](Tests/Guards/Proofs/Section77/InheritedPropertyGate.lean) | 107 | T | Supporting proof
[InheritedRunComplete](Tests/Guards/Proofs/Section77/InheritedRunComplete.lean) | 140 | T | Supporting proof
[KeyAheadComplete](Tests/Guards/Proofs/Section77/KeyAheadComplete.lean) | 138 | T | **Main argument**
[KeyCloseComplete](Tests/Guards/Proofs/Section77/KeyCloseComplete.lean) | 74 | T | **Main argument**
[KeyContentComplete](Tests/Guards/Proofs/Section77/KeyContentComplete.lean) | 238 | T | **Main argument**
[KeyDemandFrontier](Tests/Guards/Proofs/Section77/KeyDemandFrontier.lean) | 226 | T | Supporting proof
[KeySeqGate](Tests/Guards/Proofs/Section77/KeySeqGate.lean) | 173 | T | Supporting proof
[KeyWhiteGate](Tests/Guards/Proofs/Section77/KeyWhiteGate.lean) | 81 | T | Supporting proof
[PropertyDoubleOrigin](Tests/Guards/Proofs/Section77/PropertyDoubleOrigin.lean) | 338 | T | Supporting proof
[PropertyOriginFold](Tests/Guards/Proofs/Section77/PropertyOriginFold.lean) | 305 | T | Supporting proof
[PropertyRouteCarrier](Tests/Guards/Proofs/Section77/PropertyRouteCarrier.lean) | 261 | T | Supporting proof
[PropertySeqAtRoute](Tests/Guards/Proofs/Section77/PropertySeqAtRoute.lean) | 71 | T | Supporting proof
[PropertySingleOrigin](Tests/Guards/Proofs/Section77/PropertySingleOrigin.lean) | 135 | T | Supporting proof
[RepairedTraceCut](Tests/Guards/Proofs/Section77/RepairedTraceCut.lean) | 48 | T | Supporting proof
[TraceIndicatorRoute](Tests/Guards/Proofs/Section77/TraceIndicatorRoute.lean) | 379 | T | Supporting proof

### shape (121)

Module | Lines | Used by | Review role
---|---:|---|---
[ActualAliasSeparation](Tests/Guards/Proofs/Section77/ActualAliasSeparation.lean) | 431 | P 30, 36 | Supporting proof
[ActualAtomFollower](Tests/Guards/Proofs/Section77/ActualAtomFollower.lean) | 349 | P 30, 36 | Supporting proof
[ActualBalanceComposition](Tests/Guards/Proofs/Section77/ActualBalanceComposition.lean) | 559 | P 30, 36 | Supporting proof
[ActualBlockLineStart](Tests/Guards/Proofs/Section77/ActualBlockLineStart.lean) | 102 | P 30, 36 | Supporting proof
[ActualBlockOwner](Tests/Guards/Proofs/Section77/ActualBlockOwner.lean) | 319 | P 30, 36 | Supporting proof
[ActualBlockTopLanding](Tests/Guards/Proofs/Section77/ActualBlockTopLanding.lean) | 211 | P 30, 36 | Supporting proof
[ActualClosedSpan](Tests/Guards/Proofs/Section77/ActualClosedSpan.lean) | 263 | P 30, 36 | Supporting proof
[ActualContentBalance](Tests/Guards/Proofs/Section77/ActualContentBalance.lean) | 94 | P 30, 36 | Supporting proof
[ActualFlowSibling](Tests/Guards/Proofs/Section77/ActualFlowSibling.lean) | 525 | P 30, 36 | Supporting proof
[ActualIndentlessReceipt](Tests/Guards/Proofs/Section77/ActualIndentlessReceipt.lean) | 168 | P 30, 36 | Supporting proof
[ActualIndicatorSibling](Tests/Guards/Proofs/Section77/ActualIndicatorSibling.lean) | 397 | P 30, 36 | Supporting proof
[ActualMapFlag](Tests/Guards/Proofs/Section77/ActualMapFlag.lean) | 111 | P 30, 36 | Supporting proof
[ActualMapNodeClosure](Tests/Guards/Proofs/Section77/ActualMapNodeClosure.lean) | 273 | P 30, 36 | Supporting proof
[ActualMappingChild](Tests/Guards/Proofs/Section77/ActualMappingChild.lean) | 82 | P 30, 36 | Supporting proof
[ActualMappingKey](Tests/Guards/Proofs/Section77/ActualMappingKey.lean) | 148 | P 30, 36 | Supporting proof
[ActualParserFrontier](Tests/Guards/Proofs/Section77/ActualParserFrontier.lean) | 26 | P 30, 36 | Supporting proof
[ActualPropertyFrontier](Tests/Guards/Proofs/Section77/ActualPropertyFrontier.lean) | 122 | P 30, 36 | Supporting proof
[ActualPropertySibling](Tests/Guards/Proofs/Section77/ActualPropertySibling.lean) | 368 | P 30, 36 | Supporting proof
[ActualRearmedBodyMarker](Tests/Guards/Proofs/Section77/ActualRearmedBodyMarker.lean) | 80 | P 30, 36 | Supporting proof
[ActualSiblingPair](Tests/Guards/Proofs/Section77/ActualSiblingPair.lean) | 500 | P 30, 36 | Supporting proof
[ActualTripleSeparation](Tests/Guards/Proofs/Section77/ActualTripleSeparation.lean) | 302 | P 30, 36 | **Main argument**
[ActualUnwindFollower](Tests/Guards/Proofs/Section77/ActualUnwindFollower.lean) | 625 | P 30, 36 | Supporting proof
[ActualUnwindLanding](Tests/Guards/Proofs/Section77/ActualUnwindLanding.lean) | 297 | P 30, 36 | Supporting proof
[AliasColonContinuation](Tests/Guards/Proofs/Section77/AliasColonContinuation.lean) | 49 | P 30, 36 | Supporting proof
[AliasDispatchColon](Tests/Guards/Proofs/Section77/AliasDispatchColon.lean) | 74 | P 30, 36 | Supporting proof
[AllBlockTop](Tests/Guards/Proofs/Section77/AllBlockTop.lean) | 291 | P 27, 30, 36 | Supporting proof
[AtLevelPropertyGuard](Tests/Guards/Proofs/Section77/AtLevelPropertyGuard.lean) | 197 | P 30, 36 | Supporting proof
[BlockLoopStops](Tests/Guards/Proofs/Section77/BlockLoopStops.lean) | 109 | P 30, 36 | Supporting proof
[BlockOpeningFollower](Tests/Guards/Proofs/Section77/BlockOpeningFollower.lean) | 420 | P 30, 36 | Supporting proof
[BlockOwnerSpan](Tests/Guards/Proofs/Section77/BlockOwnerSpan.lean) | 104 | P 30, 36 | Supporting proof
[BlockParserFloor](Tests/Guards/Proofs/Section77/BlockParserFloor.lean) | 984 | P 30, 36 | Supporting proof
[BlockStartOrigin](Tests/Guards/Proofs/Section77/BlockStartOrigin.lean) | 311 | P 30, 36 | Supporting proof
[BoundaryOnlyFrontier](Tests/Guards/Proofs/Section77/BoundaryOnlyFrontier.lean) | 118 | P 30, 36 | Supporting proof
[CompletedDanglingColon](Tests/Guards/Proofs/Section77/CompletedDanglingColon.lean) | 171 | P 30, 36 | Supporting proof
[CompletedGapRefutation](Tests/Guards/Proofs/Section77/CompletedGapRefutation.lean) | 104 | P 30, 36 | Supporting proof
[CompletedParkFacts](Tests/Guards/Proofs/Section77/CompletedParkFacts.lean) | 188 | P 30, 36 | Supporting proof
[CrossedPropertyGuard](Tests/Guards/Proofs/Section77/CrossedPropertyGuard.lean) | 233 | P 30, 36 | Supporting proof
[DanglingContentRelay](Tests/Guards/Proofs/Section77/DanglingContentRelay.lean) | 129 | P 30, 36 | Supporting proof
[DanglingFlowRelay](Tests/Guards/Proofs/Section77/DanglingFlowRelay.lean) | 119 | P 30, 36 | Supporting proof
[DanglingStepCases](Tests/Guards/Proofs/Section77/DanglingStepCases.lean) | 93 | P 30, 36 | Supporting proof
[DispatchRootEnd](Tests/Guards/Proofs/Section77/DispatchRootEnd.lean) | 297 | P 30, 36 | Supporting proof
[DocumentProgress](Tests/Guards/Proofs/Section77/DocumentProgress.lean) | 226 | P 30, 36 | Supporting proof
[DocumentRaised](Tests/Guards/Proofs/Section77/DocumentRaised.lean) | 213 | P 30, 36 | Supporting proof
[EntrySiteClosure](Tests/Guards/Proofs/Section77/EntrySiteClosure.lean) | 133 | P 30, 36 | Supporting proof
[ExplicitLineClosure](Tests/Guards/Proofs/Section77/ExplicitLineClosure.lean) | 333 | P 30, 36 | Supporting proof
[FilteredRootAtomFollower](Tests/Guards/Proofs/Section77/FilteredRootAtomFollower.lean) | 81 | P 30, 36 | Supporting proof
[FilteredRootBlockFollower](Tests/Guards/Proofs/Section77/FilteredRootBlockFollower.lean) | 96 | P 30, 36 | Supporting proof
[FirstPropertyClosure](Tests/Guards/Proofs/Section77/FirstPropertyClosure.lean) | 166 | P 30, 36 | Supporting proof
[FlowAlphabet](Tests/Guards/Proofs/Section77/FlowAlphabet.lean) | 306 | P 27, 30, 36 | Supporting proof
[FlowCloseReduction](Tests/Guards/Proofs/Section77/FlowCloseReduction.lean) | 664 | P 27 | **Main argument**
[FlowCloserType](Tests/Guards/Proofs/Section77/FlowCloserType.lean) | 125 | P 27 | Supporting proof
[FlowEntryReduction](Tests/Guards/Proofs/Section77/FlowEntryReduction.lean) | 412 | P 27 | Supporting proof
[FlowFloorPayer](Tests/Guards/Proofs/Section77/FlowFloorPayer.lean) | 55 | P 27 | Supporting proof
[FlowFollowGate](Tests/Guards/Proofs/Section77/FlowFollowGate.lean) | 184 | P 27 | Supporting proof
[FlowGapRefutation](Tests/Guards/Proofs/Section77/FlowGapRefutation.lean) | 142 | P 30, 36 | Supporting proof
[FlowInterior](Tests/Guards/Proofs/Section77/FlowInterior.lean) | 92 | P 27 | Supporting proof
[FlowKeyCarrier](Tests/Guards/Proofs/Section77/FlowKeyCarrier.lean) | 274 | P 27, 30, 36 | Supporting proof
[FlowKeyOrigin](Tests/Guards/Proofs/Section77/FlowKeyOrigin.lean) | 390 | P 27, 30, 36 | Supporting proof
[FlowKeyPrevious](Tests/Guards/Proofs/Section77/FlowKeyPrevious.lean) | 544 | P 27 | Supporting proof
[FlowLoopNoSeparator](Tests/Guards/Proofs/Section77/FlowLoopNoSeparator.lean) | 26 | P 27 | Supporting proof
[FlowNodeEnd](Tests/Guards/Proofs/Section77/FlowNodeEnd.lean) | 191 | P 27 | Supporting proof
[FlowNodeFollower](Tests/Guards/Proofs/Section77/FlowNodeFollower.lean) | 69 | P 27 | Supporting proof
[FlowNodeNoKey](Tests/Guards/Proofs/Section77/FlowNodeNoKey.lean) | 118 | P 27 | Supporting proof
[FlowNodeSpan](Tests/Guards/Proofs/Section77/FlowNodeSpan.lean) | 201 | P 27 | Supporting proof
[FlowPropertyLayout](Tests/Guards/Proofs/Section77/FlowPropertyLayout.lean) | 365 | P 27, 30, 36 | Supporting proof
[FlowValueReduction](Tests/Guards/Proofs/Section77/FlowValueReduction.lean) | 375 | P 27 | Supporting proof
[FlowValueWitness](Tests/Guards/Proofs/Section77/FlowValueWitness.lean) | 1143 | P 27, 30, 36 | **Main argument**
[FrozenKeyPrefix](Tests/Guards/Proofs/Section77/FrozenKeyPrefix.lean) | 152 | P 30, 36 | Supporting proof
[FuelClosure](Tests/Guards/Proofs/Section77/FuelClosure.lean) | 96 | P 30, 36 | Supporting proof
[ImplicitValueGate](Tests/Guards/Proofs/Section77/ImplicitValueGate.lean) | 369 | P 30, 36 | Supporting proof
[InitialExpect](Tests/Guards/Proofs/Section77/InitialExpect.lean) | 35 | P 27, 30, 36 | Supporting proof
[KeyProducerOrigin](Tests/Guards/Proofs/Section77/KeyProducerOrigin.lean) | 384 | P 30, 36 | Supporting proof
[KeySiteCoordinateReduction](Tests/Guards/Proofs/Section77/KeySiteCoordinateReduction.lean) | 84 | P 30, 36 | Supporting proof
[LineBoundClosure](Tests/Guards/Proofs/Section77/LineBoundClosure.lean) | 82 | P 30, 36 | Supporting proof
[LiveRootReservation](Tests/Guards/Proofs/Section77/LiveRootReservation.lean) | 214 | P 30, 36 | Supporting proof
[NarrowFrontier](Tests/Guards/Proofs/Section77/NarrowFrontier.lean) | 39 | P 30, 36 | Supporting proof
[ParserFloor](Tests/Guards/Proofs/Section77/ParserFloor.lean) | 994 | P 27, 30, 36 | Supporting proof
[PreRootBlockEnd](Tests/Guards/Proofs/Section77/PreRootBlockEnd.lean) | 118 | P 30, 36 | Supporting proof
[PropertyIndentFloor](Tests/Guards/Proofs/Section77/PropertyIndentFloor.lean) | 154 | P 30, 36 | Supporting proof
[PropertyOrder](Tests/Guards/Proofs/Section77/PropertyOrder.lean) | 100 | P 30, 36 | Supporting proof
[PropertyParkRefutation](Tests/Guards/Proofs/Section77/PropertyParkRefutation.lean) | 163 | P 30, 36 | Supporting proof
[PropertyReservation](Tests/Guards/Proofs/Section77/PropertyReservation.lean) | 211 | P 30, 36 | Supporting proof
[PropertySiteFloor](Tests/Guards/Proofs/Section77/PropertySiteFloor.lean) | 156 | P 30, 36 | Supporting proof
[RawAliasOrigin](Tests/Guards/Proofs/Section77/RawAliasOrigin.lean) | 136 | P 30, 36 | Supporting proof
[RawRootAtomFollower](Tests/Guards/Proofs/Section77/RawRootAtomFollower.lean) | 210 | P 30, 36 | Supporting proof
[RawRootBlockFollower](Tests/Guards/Proofs/Section77/RawRootBlockFollower.lean) | 212 | P 30, 36 | Supporting proof
[ResolvedSiblingPair](Tests/Guards/Proofs/Section77/ResolvedSiblingPair.lean) | 64 | P 30, 36 | Supporting proof
[RootAliasClosure](Tests/Guards/Proofs/Section77/RootAliasClosure.lean) | 142 | P 30, 36 | Supporting proof
[RootAliasDepth](Tests/Guards/Proofs/Section77/RootAliasDepth.lean) | 83 | P 30, 36 | Supporting proof
[RootAliasPredecessor](Tests/Guards/Proofs/Section77/RootAliasPredecessor.lean) | 138 | P 30, 36 | Supporting proof
[RootAtomColon](Tests/Guards/Proofs/Section77/RootAtomColon.lean) | 125 | P 30, 36 | Supporting proof
[RootAtomNext](Tests/Guards/Proofs/Section77/RootAtomNext.lean) | 120 | P 30, 36 | Supporting proof
[RootAtomProducer](Tests/Guards/Proofs/Section77/RootAtomProducer.lean) | 214 | P 30, 36 | Supporting proof
[RootAtomTransition](Tests/Guards/Proofs/Section77/RootAtomTransition.lean) | 133 | P 30, 36 | Supporting proof
[RootAtomicParser](Tests/Guards/Proofs/Section77/RootAtomicParser.lean) | 136 | P 30, 36 | Supporting proof
[RootBlockBalanceReduction](Tests/Guards/Proofs/Section77/RootBlockBalanceReduction.lean) | 116 | P 30, 36 | Supporting proof
[RootBlockExit](Tests/Guards/Proofs/Section77/RootBlockExit.lean) | 91 | P 30, 36 | Supporting proof
[RootBoundaryGuards](Tests/Guards/Proofs/Section77/RootBoundaryGuards.lean) | 116 | P 30, 36 | Supporting proof
[RootDepthBasis](Tests/Guards/Proofs/Section77/RootDepthBasis.lean) | 72 | P 30, 36 | Supporting proof
[RootEntryDepth](Tests/Guards/Proofs/Section77/RootEntryDepth.lean) | 334 | P 30, 36 | Supporting proof
[RootFlowEntryDepth](Tests/Guards/Proofs/Section77/RootFlowEntryDepth.lean) | 354 | P 30, 36 | Supporting proof
[RootHeadDepth](Tests/Guards/Proofs/Section77/RootHeadDepth.lean) | 77 | P 30, 36 | Supporting proof
[RootIndicatorExclusion](Tests/Guards/Proofs/Section77/RootIndicatorExclusion.lean) | 120 | P 30, 36 | Supporting proof
[RootParserReduction](Tests/Guards/Proofs/Section77/RootParserReduction.lean) | 220 | P 30, 36 | Supporting proof
[RootPropertyParserDepth](Tests/Guards/Proofs/Section77/RootPropertyParserDepth.lean) | 78 | P 30, 36 | Supporting proof
[RootPropertyRun](Tests/Guards/Proofs/Section77/RootPropertyRun.lean) | 208 | P 30, 36 | Supporting proof
[RootSavedGap](Tests/Guards/Proofs/Section77/RootSavedGap.lean) | 158 | P 30, 36 | Supporting proof
[RootStreamStartUniqueness](Tests/Guards/Proofs/Section77/RootStreamStartUniqueness.lean) | 302 | P 30, 36 | Supporting proof
[S0Closure](Tests/Guards/Proofs/Section77/S0Closure.lean) | 76 | P 30, 36 | Supporting proof
[SecondPropertyClosure](Tests/Guards/Proofs/Section77/SecondPropertyClosure.lean) | 280 | P 30, 36 | Supporting proof
[ShapeFrontierAll](Tests/Guards/Proofs/Section77/ShapeFrontierAll.lean) | 17 | P 27 | Short application
[TokenLines](Tests/Guards/Proofs/Section77/TokenLines.lean) | 204 | P 30, 36 | Supporting proof
[TopBlockClosure](Tests/Guards/Proofs/Section77/TopBlockClosure.lean) | 289 | P 27, 30, 36 | Supporting proof
[TopBlockPayer](Tests/Guards/Proofs/Section77/TopBlockPayer.lean) | 32 | P 30, 36 | Supporting proof
[TopDepthBasis](Tests/Guards/Proofs/Section77/TopDepthBasis.lean) | 52 | P 27, 30, 36 | Supporting proof
[TrailingFrontier](Tests/Guards/Proofs/Section77/TrailingFrontier.lean) | 435 | P 30, 36 | Supporting proof
[TypedDepthBridge](Tests/Guards/Proofs/Section77/TypedDepthBridge.lean) | 127 | P 27, 30, 36 | Supporting proof
[TypedFlowClosure](Tests/Guards/Proofs/Section77/TypedFlowClosure.lean) | 500 | P 27, 30, 36 | Supporting proof
[TypedStackSpan](Tests/Guards/Proofs/Section77/TypedStackSpan.lean) | 24 | P 27 | Supporting proof
[UniversalShape27](Tests/Guards/Proofs/Section77/UniversalShape27.lean) | 13 | P 27 | Short application
[ValueOwnerReceipt](Tests/Guards/Proofs/Section77/ValueOwnerReceipt.lean) | 111 | P 30, 36 | Supporting proof

### scan (262)

Module | Lines | Used by | Review role
---|---:|---|---
[BareDocumentAtStep](Tests/Guards/Proofs/Section77/BareDocumentAtStep.lean) | 278 | S 36 | Supporting proof
[BlockScalarSourceAccept](Tests/Guards/Proofs/Section77/BlockScalarSourceAccept.lean) | 164 | S 0 | Supporting proof
[FlowCommentFoldLanding](Tests/Guards/Proofs/Section77/FlowCommentFoldLanding.lean) | 97 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowCommentSeparatorTransport](Tests/Guards/Proofs/Section77/FlowCommentSeparatorTransport.lean) | 257 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowCommentTypedStop](Tests/Guards/Proofs/Section77/FlowCommentTypedStop.lean) | 293 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowEofLeaf](Tests/Guards/Proofs/Section77/FlowEofLeaf.lean) | 41 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainExactMarker](Tests/Guards/Proofs/Section77/FlowPlainExactMarker.lean) | 245 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulFold](Tests/Guards/Proofs/Section77/FlowPlainSuccessfulFold.lean) | 163 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulSpan](Tests/Guards/Proofs/Section77/FlowPlainSuccessfulSpan.lean) | 110 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[FlowPlainSuccessfulStop](Tests/Guards/Proofs/Section77/FlowPlainSuccessfulStop.lean) | 93 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAcceptancePlan](Tests/Guards/Proofs/Section77/GrammarAcceptancePlan.lean) | 85 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarActualStops](Tests/Guards/Proofs/Section77/GrammarActualStops.lean) | 27 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAliasBare](Tests/Guards/Proofs/Section77/GrammarAliasBare.lean) | 99 | S 36 | Supporting proof
[GrammarAliasTrailing](Tests/Guards/Proofs/Section77/GrammarAliasTrailing.lean) | 32 | S 30, 36 | Supporting proof
[GrammarAlignedEntryPhase](Tests/Guards/Proofs/Section77/GrammarAlignedEntryPhase.lean) | 86 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAnchorJournal](Tests/Guards/Proofs/Section77/GrammarAnchorJournal.lean) | 222 | S 19, 30, 36, 41 | Supporting proof
[GrammarAtomicBoundary](Tests/Guards/Proofs/Section77/GrammarAtomicBoundary.lean) | 139 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarAtomicPlan](Tests/Guards/Proofs/Section77/GrammarAtomicPlan.lean) | 50 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBadTabLanding](Tests/Guards/Proofs/Section77/GrammarBadTabLanding.lean) | 308 | S 0 | Supporting proof
[GrammarBadTabPhase](Tests/Guards/Proofs/Section77/GrammarBadTabPhase.lean) | 180 | S 0 | Supporting proof
[GrammarBareClosure](Tests/Guards/Proofs/Section77/GrammarBareClosure.lean) | 244 | S 36 | **Main argument**
[GrammarBareOwnerTail](Tests/Guards/Proofs/Section77/GrammarBareOwnerTail.lean) | 186 | S 36 | Supporting proof
[GrammarBlockColonLine](Tests/Guards/Proofs/Section77/GrammarBlockColonLine.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockCustody](Tests/Guards/Proofs/Section77/GrammarBlockCustody.lean) | 207 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeyOrigin](Tests/Guards/Proofs/Section77/GrammarBlockKeyOrigin.lean) | 188 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeyParkedStep](Tests/Guards/Proofs/Section77/GrammarBlockKeyParkedStep.lean) | 117 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockKeySource](Tests/Guards/Proofs/Section77/GrammarBlockKeySource.lean) | 369 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerLicense](Tests/Guards/Proofs/Section77/GrammarBlockOwnerLicense.lean) | 129 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerNative](Tests/Guards/Proofs/Section77/GrammarBlockOwnerNative.lean) | 132 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerPlan](Tests/Guards/Proofs/Section77/GrammarBlockOwnerPlan.lean) | 315 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockOwnerWarrant](Tests/Guards/Proofs/Section77/GrammarBlockOwnerWarrant.lean) | 243 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainOwnedReplay](Tests/Guards/Proofs/Section77/GrammarBlockPlainOwnedReplay.lean) | 75 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainOwnerStop](Tests/Guards/Proofs/Section77/GrammarBlockPlainOwnerStop.lean) | 308 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainReplay](Tests/Guards/Proofs/Section77/GrammarBlockPlainReplay.lean) | 78 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPlainSource](Tests/Guards/Proofs/Section77/GrammarBlockPlainSource.lean) | 387 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockPropertyGuard](Tests/Guards/Proofs/Section77/GrammarBlockPropertyGuard.lean) | 203 | S 19 | Supporting proof
[GrammarBlockPropertyHistory](Tests/Guards/Proofs/Section77/GrammarBlockPropertyHistory.lean) | 548 | S 19, 36 | Supporting proof
[GrammarBlockPropertyKeyProgram](Tests/Guards/Proofs/Section77/GrammarBlockPropertyKeyProgram.lean) | 183 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertySchedule](Tests/Guards/Proofs/Section77/GrammarBlockPropertySchedule.lean) | 663 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertyScheduleNative](Tests/Guards/Proofs/Section77/GrammarBlockPropertyScheduleNative.lean) | 329 | S 19, 30, 36 | Supporting proof
[GrammarBlockPropertyStreamPlan](Tests/Guards/Proofs/Section77/GrammarBlockPropertyStreamPlan.lean) | 134 | S 19, 30, 36 | Supporting proof
[GrammarBlockScalarSuccess](Tests/Guards/Proofs/Section77/GrammarBlockScalarSuccess.lean) | 38 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBlockSuccessfulPart](Tests/Guards/Proofs/Section77/GrammarBlockSuccessfulPart.lean) | 129 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBorrowedWhite](Tests/Guards/Proofs/Section77/GrammarBorrowedWhite.lean) | 281 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarBracketReplay](Tests/Guards/Proofs/Section77/GrammarBracketReplay.lean) | 52 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarCollectionInterior](Tests/Guards/Proofs/Section77/GrammarCollectionInterior.lean) | 162 | S 30, 36 | Supporting proof
[GrammarCollectionLanding](Tests/Guards/Proofs/Section77/GrammarCollectionLanding.lean) | 93 | S 30, 36 | Supporting proof
[GrammarColonTab](Tests/Guards/Proofs/Section77/GrammarColonTab.lean) | 130 | S 0 | Supporting proof
[GrammarContextTape](Tests/Guards/Proofs/Section77/GrammarContextTape.lean) | 223 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDanglingBody](Tests/Guards/Proofs/Section77/GrammarDanglingBody.lean) | 380 | S 36 | Supporting proof
[GrammarDanglingClosure](Tests/Guards/Proofs/Section77/GrammarDanglingClosure.lean) | 114 | S 36 | **Main argument**
[GrammarDanglingSource](Tests/Guards/Proofs/Section77/GrammarDanglingSource.lean) | 151 | S 36 | Supporting proof
[GrammarDanglingStream](Tests/Guards/Proofs/Section77/GrammarDanglingStream.lean) | 252 | S 36 | Supporting proof
[GrammarDanglingTail](Tests/Guards/Proofs/Section77/GrammarDanglingTail.lean) | 404 | S 36 | Supporting proof
[GrammarDispatchChoice](Tests/Guards/Proofs/Section77/GrammarDispatchChoice.lean) | 71 | S 0, 25–26, 30, 36 | Supporting proof
[GrammarDocumentEndCut](Tests/Guards/Proofs/Section77/GrammarDocumentEndCut.lean) | 136 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDocumentWindow](Tests/Guards/Proofs/Section77/GrammarDocumentWindow.lean) | 79 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarDualFlowAccept](Tests/Guards/Proofs/Section77/GrammarDualFlowAccept.lean) | 141 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryLineHistory](Tests/Guards/Proofs/Section77/GrammarEntryLineHistory.lean) | 93 | S 19, 25–26, 36 | Supporting proof
[GrammarEntryLineTab](Tests/Guards/Proofs/Section77/GrammarEntryLineTab.lean) | 108 | S 0 | Supporting proof
[GrammarEntryMeasure](Tests/Guards/Proofs/Section77/GrammarEntryMeasure.lean) | 130 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarEntryOrigin](Tests/Guards/Proofs/Section77/GrammarEntryOrigin.lean) | 53 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryPhaseCut](Tests/Guards/Proofs/Section77/GrammarEntryPhaseCut.lean) | 30 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryPhaseGrammar](Tests/Guards/Proofs/Section77/GrammarEntryPhaseGrammar.lean) | 186 | S 19, 30, 36 | Supporting proof
[GrammarEntryPhaseTape](Tests/Guards/Proofs/Section77/GrammarEntryPhaseTape.lean) | 144 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryRenewal](Tests/Guards/Proofs/Section77/GrammarEntryRenewal.lean) | 84 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarEntryTab](Tests/Guards/Proofs/Section77/GrammarEntryTab.lean) | 215 | S 0, 19, 25–26 | Supporting proof
[GrammarExplicitHistory](Tests/Guards/Proofs/Section77/GrammarExplicitHistory.lean) | 555 | S 25–26, 30, 36 | Supporting proof
[GrammarExplicitOriginAlignment](Tests/Guards/Proofs/Section77/GrammarExplicitOriginAlignment.lean) | 148 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarExplicitSpanCut](Tests/Guards/Proofs/Section77/GrammarExplicitSpanCut.lean) | 50 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarExplicitSpanTape](Tests/Guards/Proofs/Section77/GrammarExplicitSpanTape.lean) | 196 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFirstDash](Tests/Guards/Proofs/Section77/GrammarFirstDash.lean) | 373 | S 36 | Supporting proof
[GrammarFloorColon](Tests/Guards/Proofs/Section77/GrammarFloorColon.lean) | 199 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorContent](Tests/Guards/Proofs/Section77/GrammarFloorContent.lean) | 88 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorFlow](Tests/Guards/Proofs/Section77/GrammarFloorFlow.lean) | 150 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorInterior](Tests/Guards/Proofs/Section77/GrammarFloorInterior.lean) | 416 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorQuestion](Tests/Guards/Proofs/Section77/GrammarFloorQuestion.lean) | 149 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorReplay](Tests/Guards/Proofs/Section77/GrammarFloorReplay.lean) | 315 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFloorUntil](Tests/Guards/Proofs/Section77/GrammarFloorUntil.lean) | 115 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowCloseTrailing](Tests/Guards/Proofs/Section77/GrammarFlowCloseTrailing.lean) | 66 | S 30 | Supporting proof
[GrammarFlowCommentNative](Tests/Guards/Proofs/Section77/GrammarFlowCommentNative.lean) | 469 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowCommon](Tests/Guards/Proofs/Section77/GrammarFlowCommon.lean) | 35 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowDanglingPark](Tests/Guards/Proofs/Section77/GrammarFlowDanglingPark.lean) | 274 | S 36 | Supporting proof
[GrammarFlowDirective](Tests/Guards/Proofs/Section77/GrammarFlowDirective.lean) | 23 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowFollowTape](Tests/Guards/Proofs/Section77/GrammarFlowFollowTape.lean) | 179 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowGlued](Tests/Guards/Proofs/Section77/GrammarFlowGlued.lean) | 131 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowLayout](Tests/Guards/Proofs/Section77/GrammarFlowLayout.lean) | 224 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowLayoutNative](Tests/Guards/Proofs/Section77/GrammarFlowLayoutNative.lean) | 52 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowPropertyGuard](Tests/Guards/Proofs/Section77/GrammarFlowPropertyGuard.lean) | 83 | S 19 | Supporting proof
[GrammarFlowSeparationNative](Tests/Guards/Proofs/Section77/GrammarFlowSeparationNative.lean) | 115 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowSuccessfulPart](Tests/Guards/Proofs/Section77/GrammarFlowSuccessfulPart.lean) | 116 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFlowValueReady](Tests/Guards/Proofs/Section77/GrammarFlowValueReady.lean) | 145 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarFrameRetention](Tests/Guards/Proofs/Section77/GrammarFrameRetention.lean) | 106 | S 30, 36 | Supporting proof
[GrammarFullPreprocessTab](Tests/Guards/Proofs/Section77/GrammarFullPreprocessTab.lean) | 325 | S 0 | Supporting proof
[GrammarHashReady](Tests/Guards/Proofs/Section77/GrammarHashReady.lean) | 180 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarHashReceipts](Tests/Guards/Proofs/Section77/GrammarHashReceipts.lean) | 188 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarHistorySelection](Tests/Guards/Proofs/Section77/GrammarHistorySelection.lean) | 632 | S 25–26 | **Main argument**
[GrammarIndicatorTab](Tests/Guards/Proofs/Section77/GrammarIndicatorTab.lean) | 423 | S 0, 25–26, 30, 36 | Supporting proof
[GrammarJournalAliasGuard](Tests/Guards/Proofs/Section77/GrammarJournalAliasGuard.lean) | 178 | S 41 | Supporting proof
[GrammarJournalBodyDelta](Tests/Guards/Proofs/Section77/GrammarJournalBodyDelta.lean) | 143 | S 41 | Supporting proof
[GrammarJournalBodyRun](Tests/Guards/Proofs/Section77/GrammarJournalBodyRun.lean) | 272 | S 41 | Supporting proof
[GrammarJournalFlow](Tests/Guards/Proofs/Section77/GrammarJournalFlow.lean) | 238 | S 19, 30, 36, 41 | Supporting proof
[GrammarJournalFlowNext](Tests/Guards/Proofs/Section77/GrammarJournalFlowNext.lean) | 148 | S 19, 30, 36, 41 | Supporting proof
[GrammarJournalKeyProgram](Tests/Guards/Proofs/Section77/GrammarJournalKeyProgram.lean) | 199 | S 41 | Supporting proof
[GrammarJournalLayoutEntry](Tests/Guards/Proofs/Section77/GrammarJournalLayoutEntry.lean) | 179 | S 41 | Supporting proof
[GrammarJournalNativeFlow](Tests/Guards/Proofs/Section77/GrammarJournalNativeFlow.lean) | 398 | S 41 | Supporting proof
[GrammarJournalSchedule](Tests/Guards/Proofs/Section77/GrammarJournalSchedule.lean) | 352 | S 41 | Supporting proof
[GrammarJournalScheduleNative](Tests/Guards/Proofs/Section77/GrammarJournalScheduleNative.lean) | 102 | S 41 | Supporting proof
[GrammarJournalStreamPlan](Tests/Guards/Proofs/Section77/GrammarJournalStreamPlan.lean) | 150 | S 41 | Supporting proof
[GrammarJournalStreamRun](Tests/Guards/Proofs/Section77/GrammarJournalStreamRun.lean) | 140 | S 41 | Supporting proof
[GrammarKeyInteriorReplay](Tests/Guards/Proofs/Section77/GrammarKeyInteriorReplay.lean) | 287 | S 25–26, 30, 36 | Supporting proof
[GrammarKeyLineWitness](Tests/Guards/Proofs/Section77/GrammarKeyLineWitness.lean) | 193 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarKeyStampReplay](Tests/Guards/Proofs/Section77/GrammarKeyStampReplay.lean) | 92 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutAliasBare](Tests/Guards/Proofs/Section77/GrammarLayoutAliasBare.lean) | 225 | S 36 | Supporting proof
[GrammarLayoutAliasTrailing](Tests/Guards/Proofs/Section77/GrammarLayoutAliasTrailing.lean) | 226 | S 30 | Supporting proof
[GrammarLayoutBodyRun](Tests/Guards/Proofs/Section77/GrammarLayoutBodyRun.lean) | 249 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutEntry](Tests/Guards/Proofs/Section77/GrammarLayoutEntry.lean) | 93 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutKeyProgram](Tests/Guards/Proofs/Section77/GrammarLayoutKeyProgram.lean) | 156 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutNativeCut](Tests/Guards/Proofs/Section77/GrammarLayoutNativeCut.lean) | 168 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutNativeStep](Tests/Guards/Proofs/Section77/GrammarLayoutNativeStep.lean) | 250 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutPlainFloor](Tests/Guards/Proofs/Section77/GrammarLayoutPlainFloor.lean) | 128 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutQuoteFloor](Tests/Guards/Proofs/Section77/GrammarLayoutQuoteFloor.lean) | 215 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutQuoteTrailing](Tests/Guards/Proofs/Section77/GrammarLayoutQuoteTrailing.lean) | 249 | S 30 | Supporting proof
[GrammarLayoutRole](Tests/Guards/Proofs/Section77/GrammarLayoutRole.lean) | 238 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutRoleNext](Tests/Guards/Proofs/Section77/GrammarLayoutRoleNext.lean) | 143 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutSchedule](Tests/Guards/Proofs/Section77/GrammarLayoutSchedule.lean) | 434 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutScheduleNative](Tests/Guards/Proofs/Section77/GrammarLayoutScheduleNative.lean) | 219 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLayoutStreamPlan](Tests/Guards/Proofs/Section77/GrammarLayoutStreamPlan.lean) | 134 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40, 42, 44–46 | Supporting proof
[GrammarLayoutStreamRun](Tests/Guards/Proofs/Section77/GrammarLayoutStreamRun.lean) | 221 | S 0–7, 12, 14, 16–18, 20–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedBodyCursor](Tests/Guards/Proofs/Section77/GrammarLicensedBodyCursor.lean) | 158 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedDispatch](Tests/Guards/Proofs/Section77/GrammarLicensedDispatch.lean) | 438 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedExecution](Tests/Guards/Proofs/Section77/GrammarLicensedExecution.lean) | 353 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedKeyExec](Tests/Guards/Proofs/Section77/GrammarLicensedKeyExec.lean) | 126 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedKeyProgram](Tests/Guards/Proofs/Section77/GrammarLicensedKeyProgram.lean) | 175 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarLicensedStreamRun](Tests/Guards/Proofs/Section77/GrammarLicensedStreamRun.lean) | 49 | S 19, 30, 36 | Supporting proof
[GrammarLineStamp](Tests/Guards/Proofs/Section77/GrammarLineStamp.lean) | 282 | S 19, 25–26 | Supporting proof
[GrammarLiveFlowKey](Tests/Guards/Proofs/Section77/GrammarLiveFlowKey.lean) | 287 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarMapFrameGuard](Tests/Guards/Proofs/Section77/GrammarMapFrameGuard.lean) | 148 | S 30, 36 | Supporting proof
[GrammarMapNativeKind](Tests/Guards/Proofs/Section77/GrammarMapNativeKind.lean) | 110 | S 30, 36 | Supporting proof
[GrammarMapSibling](Tests/Guards/Proofs/Section77/GrammarMapSibling.lean) | 308 | S 30, 36 | Supporting proof
[GrammarNativeEntryMark](Tests/Guards/Proofs/Section77/GrammarNativeEntryMark.lean) | 98 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativeLanding](Tests/Guards/Proofs/Section77/GrammarNativeLanding.lean) | 114 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativePhaseStack](Tests/Guards/Proofs/Section77/GrammarNativePhaseStack.lean) | 394 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativePropertyPhase](Tests/Guards/Proofs/Section77/GrammarNativePropertyPhase.lean) | 139 | S 19, 30, 36 | Supporting proof
[GrammarNativeQuoteSpan](Tests/Guards/Proofs/Section77/GrammarNativeQuoteSpan.lean) | 83 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNativeSuccessAdvance](Tests/Guards/Proofs/Section77/GrammarNativeSuccessAdvance.lean) | 120 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarNormalizedFold](Tests/Guards/Proofs/Section77/GrammarNormalizedFold.lean) | 75 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOriginAlignment](Tests/Guards/Proofs/Section77/GrammarOriginAlignment.lean) | 212 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOriginLedger](Tests/Guards/Proofs/Section77/GrammarOriginLedger.lean) | 71 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOuterTrailing](Tests/Guards/Proofs/Section77/GrammarOuterTrailing.lean) | 74 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonCut](Tests/Guards/Proofs/Section77/GrammarOwnedColonCut.lean) | 171 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonGrammar](Tests/Guards/Proofs/Section77/GrammarOwnedColonGrammar.lean) | 452 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedColonTape](Tests/Guards/Proofs/Section77/GrammarOwnedColonTape.lean) | 318 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedCut](Tests/Guards/Proofs/Section77/GrammarOwnedCut.lean) | 37 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedDispatch](Tests/Guards/Proofs/Section77/GrammarOwnedDispatch.lean) | 32 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedFlowSeek](Tests/Guards/Proofs/Section77/GrammarOwnedFlowSeek.lean) | 82 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnedQuestionAccept](Tests/Guards/Proofs/Section77/GrammarOwnedQuestionAccept.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarOwnerLandingFrame](Tests/Guards/Proofs/Section77/GrammarOwnerLandingFrame.lean) | 61 | S 30, 36 | Supporting proof
[GrammarPhaseFlowAccept](Tests/Guards/Proofs/Section77/GrammarPhaseFlowAccept.lean) | 118 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainAcceptance](Tests/Guards/Proofs/Section77/GrammarPlainAcceptance.lean) | 88 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainDispatchAccept](Tests/Guards/Proofs/Section77/GrammarPlainDispatchAccept.lean) | 55 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarPlainGuardTape](Tests/Guards/Proofs/Section77/GrammarPlainGuardTape.lean) | 26 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | **Main argument**
[GrammarPreprocessTab](Tests/Guards/Proofs/Section77/GrammarPreprocessTab.lean) | 100 | S 0 | Supporting proof
[GrammarPropertyBodyRun](Tests/Guards/Proofs/Section77/GrammarPropertyBodyRun.lean) | 336 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFlowNext](Tests/Guards/Proofs/Section77/GrammarPropertyFlowNext.lean) | 148 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFlowPhase](Tests/Guards/Proofs/Section77/GrammarPropertyFlowPhase.lean) | 289 | S 19, 30, 36 | Supporting proof
[GrammarPropertyFollower](Tests/Guards/Proofs/Section77/GrammarPropertyFollower.lean) | 196 | S 19, 30, 36 | Supporting proof
[GrammarPropertyGuardAll](Tests/Guards/Proofs/Section77/GrammarPropertyGuardAll.lean) | 212 | S 19 | Supporting proof
[GrammarPropertyHistory](Tests/Guards/Proofs/Section77/GrammarPropertyHistory.lean) | 235 | S 19, 25–26, 30, 36 | Supporting proof
[GrammarPropertyLayoutEntry](Tests/Guards/Proofs/Section77/GrammarPropertyLayoutEntry.lean) | 179 | S 19, 30, 36 | Supporting proof
[GrammarPropertyLexical](Tests/Guards/Proofs/Section77/GrammarPropertyLexical.lean) | 30 | S 19, 30, 36 | Supporting proof
[GrammarPropertyNativeFlow](Tests/Guards/Proofs/Section77/GrammarPropertyNativeFlow.lean) | 296 | S 19, 30, 36 | Supporting proof
[GrammarPropertyRunReceipt](Tests/Guards/Proofs/Section77/GrammarPropertyRunReceipt.lean) | 85 | S 19, 30, 36 | Supporting proof
[GrammarPropertyStreamRun](Tests/Guards/Proofs/Section77/GrammarPropertyStreamRun.lean) | 268 | S 19, 30, 36 | Supporting proof
[GrammarQuoteAcceptance](Tests/Guards/Proofs/Section77/GrammarQuoteAcceptance.lean) | 107 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarQuoteFloor](Tests/Guards/Proofs/Section77/GrammarQuoteFloor.lean) | 211 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarQuoteTrailing](Tests/Guards/Proofs/Section77/GrammarQuoteTrailing.lean) | 222 | S 1–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalBlockHead](Tests/Guards/Proofs/Section77/GrammarRenewalBlockHead.lean) | 57 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalBodyRun](Tests/Guards/Proofs/Section77/GrammarRenewalBodyRun.lean) | 169 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalFlowHead](Tests/Guards/Proofs/Section77/GrammarRenewalFlowHead.lean) | 81 | S 0 | Supporting proof
[GrammarRenewalNative](Tests/Guards/Proofs/Section77/GrammarRenewalNative.lean) | 134 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalQuote](Tests/Guards/Proofs/Section77/GrammarRenewalQuote.lean) | 58 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40, 42, 44–46 | Supporting proof
[GrammarRenewalScalarAccept](Tests/Guards/Proofs/Section77/GrammarRenewalScalarAccept.lean) | 127 | S 0 | Supporting proof
[GrammarRenewalScalarHeader](Tests/Guards/Proofs/Section77/GrammarRenewalScalarHeader.lean) | 156 | S 0 | Supporting proof
[GrammarRenewalSchedule](Tests/Guards/Proofs/Section77/GrammarRenewalSchedule.lean) | 333 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalStreamPlan](Tests/Guards/Proofs/Section77/GrammarRenewalStreamPlan.lean) | 106 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRenewalStreamRun](Tests/Guards/Proofs/Section77/GrammarRenewalStreamRun.lean) | 156 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleCut](Tests/Guards/Proofs/Section77/GrammarRoleCut.lean) | 34 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleFlowPlan](Tests/Guards/Proofs/Section77/GrammarRoleFlowPlan.lean) | 89 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleFlowSeek](Tests/Guards/Proofs/Section77/GrammarRoleFlowSeek.lean) | 152 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleGrammar](Tests/Guards/Proofs/Section77/GrammarRoleGrammar.lean) | 212 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleIndicators](Tests/Guards/Proofs/Section77/GrammarRoleIndicators.lean) | 325 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleNative](Tests/Guards/Proofs/Section77/GrammarRoleNative.lean) | 184 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoleTape](Tests/Guards/Proofs/Section77/GrammarRoleTape.lean) | 148 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRootFlow](Tests/Guards/Proofs/Section77/GrammarRootFlow.lean) | 24 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[GrammarRoute](Tests/Guards/Proofs/Section77/GrammarRoute.lean) | 298 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarRouteAtoms](Tests/Guards/Proofs/Section77/GrammarRouteAtoms.lean) | 296 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarRouteSource](Tests/Guards/Proofs/Section77/GrammarRouteSource.lean) | 221 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[GrammarScalarHeader](Tests/Guards/Proofs/Section77/GrammarScalarHeader.lean) | 111 | S 0 | Supporting proof
[GrammarSequenceJournal](Tests/Guards/Proofs/Section77/GrammarSequenceJournal.lean) | 117 | S 30, 36 | Supporting proof
[GrammarSequenceSibling](Tests/Guards/Proofs/Section77/GrammarSequenceSibling.lean) | 162 | S 30, 36 | Supporting proof
[GrammarSignificant](Tests/Guards/Proofs/Section77/GrammarSignificant.lean) | 96 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSourceQuote](Tests/Guards/Proofs/Section77/GrammarSourceQuote.lean) | 37 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSourceTabFloor](Tests/Guards/Proofs/Section77/GrammarSourceTabFloor.lean) | 264 | S 0 | Supporting proof
[GrammarSourceTapeSpan](Tests/Guards/Proofs/Section77/GrammarSourceTapeSpan.lean) | 69 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSpanColonAccept](Tests/Guards/Proofs/Section77/GrammarSpanColonAccept.lean) | 53 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSpanQuestionAccept](Tests/Guards/Proofs/Section77/GrammarSpanQuestionAccept.lean) | 56 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarStreamClosure](Tests/Guards/Proofs/Section77/GrammarStreamClosure.lean) | 272 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | **Main argument**
[GrammarSuccessAnchorUntil](Tests/Guards/Proofs/Section77/GrammarSuccessAnchorUntil.lean) | 77 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessPlainNoFloor](Tests/Guards/Proofs/Section77/GrammarSuccessPlainNoFloor.lean) | 125 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessPropertyUntil](Tests/Guards/Proofs/Section77/GrammarSuccessPropertyUntil.lean) | 126 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessQuoteUntil](Tests/Guards/Proofs/Section77/GrammarSuccessQuoteUntil.lean) | 144 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarSuccessfulRecipe](Tests/Guards/Proofs/Section77/GrammarSuccessfulRecipe.lean) | 85 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTagLexical](Tests/Guards/Proofs/Section77/GrammarTagLexical.lean) | 61 | S 19 | Supporting proof
[GrammarTapeAlias](Tests/Guards/Proofs/Section77/GrammarTapeAlias.lean) | 62 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeAnchor](Tests/Guards/Proofs/Section77/GrammarTapeAnchor.lean) | 39 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeDirective](Tests/Guards/Proofs/Section77/GrammarTapeDirective.lean) | 51 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeNext](Tests/Guards/Proofs/Section77/GrammarTapeNext.lean) | 39 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTapeTag](Tests/Guards/Proofs/Section77/GrammarTapeTag.lean) | 67 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedFlowAccept](Tests/Guards/Proofs/Section77/GrammarTrackedFlowAccept.lean) | 146 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedQuoteSeek](Tests/Guards/Proofs/Section77/GrammarTrackedQuoteSeek.lean) | 61 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedSpanCut](Tests/Guards/Proofs/Section77/GrammarTrackedSpanCut.lean) | 99 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrackedSpanTape](Tests/Guards/Proofs/Section77/GrammarTrackedSpanTape.lean) | 158 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[GrammarTrailingClosure](Tests/Guards/Proofs/Section77/GrammarTrailingClosure.lean) | 314 | S 30 | **Main argument**
[GrammarUnwindTrailing](Tests/Guards/Proofs/Section77/GrammarUnwindTrailing.lean) | 171 | S 30, 36 | Supporting proof
[HashBoundarySource](Tests/Guards/Proofs/Section77/HashBoundarySource.lean) | 51 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[NoFlowEndAtStep](Tests/Guards/Proofs/Section77/NoFlowEndAtStep.lean) | 254 | S 1–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[NodePropertyAtStep](Tests/Guards/Proofs/Section77/NodePropertyAtStep.lean) | 273 | S 19 | Supporting proof
[OwedSeedClosure](Tests/Guards/Proofs/Section77/OwedSeedClosure.lean) | 58 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[QuotedFloorWalk](Tests/Guards/Proofs/Section77/QuotedFloorWalk.lean) | 247 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedMarkerWalk](Tests/Guards/Proofs/Section77/QuotedMarkerWalk.lean) | 68 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedSentinel](Tests/Guards/Proofs/Section77/QuotedSentinel.lean) | 138 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedTabFold](Tests/Guards/Proofs/Section77/QuotedTabFold.lean) | 61 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[QuotedTabWalk](Tests/Guards/Proofs/Section77/QuotedTabWalk.lean) | 234 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[RefusalEndReceipt](Tests/Guards/Proofs/Section77/RefusalEndReceipt.lean) | 28 | S 0–7, 12, 14, 16–18, 20–26, 32–36, 38, 40, 42, 44–46 | Supporting proof
[RefusalFlowEnd](Tests/Guards/Proofs/Section77/RefusalFlowEnd.lean) | 17 | S 0–7, 12, 14, 16–18, 20–26, 32–36, 38, 40, 42, 44–46 | Supporting proof
[RefusalLocal](Tests/Guards/Proofs/Section77/RefusalLocal.lean) | 147 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[ScalarTabContent](Tests/Guards/Proofs/Section77/ScalarTabContent.lean) | 146 | S 0 | Supporting proof
[SkipLineSound](Tests/Guards/Proofs/Section77/SkipLineSound.lean) | 111 | S 0–7, 12, 14, 16–26, 30, 32–36, 38, 40–42, 44–46 | Supporting proof
[StreamAdjacent](Tests/Guards/Proofs/Section77/StreamAdjacent.lean) | 105 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[StreamBlock](Tests/Guards/Proofs/Section77/StreamBlock.lean) | 172 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamFresh](Tests/Guards/Proofs/Section77/StreamFresh.lean) | 105 | S 42 | Supporting proof
[StreamFusion](Tests/Guards/Proofs/Section77/StreamFusion.lean) | 52 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamGuardSource](Tests/Guards/Proofs/Section77/StreamGuardSource.lean) | 655 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | **Main argument**
[StreamGuardWalk](Tests/Guards/Proofs/Section77/StreamGuardWalk.lean) | 403 | S 0–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamHash](Tests/Guards/Proofs/Section77/StreamHash.lean) | 208 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamHistory](Tests/Guards/Proofs/Section77/StreamHistory.lean) | 49 | S 26 | Supporting proof
[StreamIndicators](Tests/Guards/Proofs/Section77/StreamIndicators.lean) | 221 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamLanding](Tests/Guards/Proofs/Section77/StreamLanding.lean) | 157 | S 22, 36 | Supporting proof
[StreamLast](Tests/Guards/Proofs/Section77/StreamLast.lean) | 91 | S 42 | Supporting proof
[StreamMarker](Tests/Guards/Proofs/Section77/StreamMarker.lean) | 135 | S 0–7, 12, 14, 16–18, 20–26, 32–35, 38, 40, 42, 44–46 | Supporting proof
[StreamPlainFloor](Tests/Guards/Proofs/Section77/StreamPlainFloor.lean) | 18 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamQuoteFloor](Tests/Guards/Proofs/Section77/StreamQuoteFloor.lean) | 24 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamQuotes](Tests/Guards/Proofs/Section77/StreamQuotes.lean) | 413 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamShield](Tests/Guards/Proofs/Section77/StreamShield.lean) | 314 | S 0–7, 12, 14, 16–26, 30, 32, 34–36, 38, 40–42, 44–46 | Supporting proof
[StreamSites](Tests/Guards/Proofs/Section77/StreamSites.lean) | 212 | S 0, 25–26, 42 | **Main argument**
[StreamStamp](Tests/Guards/Proofs/Section77/StreamStamp.lean) | 291 | S 25–26 | Supporting proof
[StreamTabSites](Tests/Guards/Proofs/Section77/StreamTabSites.lean) | 142 | S 0 | Supporting proof
[StreamTag](Tests/Guards/Proofs/Section77/StreamTag.lean) | 197 | S 1–7, 12, 14, 16–18, 20–26, 32, 34–35, 38, 40, 42, 44–46 | Supporting proof
[StreamTail](Tests/Guards/Proofs/Section77/StreamTail.lean) | 105 | S 22 | Supporting proof
[TrailingAtStep](Tests/Guards/Proofs/Section77/TrailingAtStep.lean) | 290 | S 30 | Supporting proof
[UndefinedAliasAtStep](Tests/Guards/Proofs/Section77/UndefinedAliasAtStep.lean) | 266 | S 41 | Supporting proof

