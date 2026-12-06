# Independent bounded review — source-aligned flow fold and produced key completion

Snapshot: 2026-12-06T15:49:36Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `AlignedFlow.lean` | `b3a70f3ecfc4fc4a2d33c5bb7b32454c1f273ee1c96e0b866ffc696b35060287` |
| `AlignedFlowAxioms.lean` | `2a4e982e607e9bfa6e9df6d28721c7a85f41075035eb730ecfc3e9913b321602` |
| Earlier `AlignedFlowFixture.lean` | `08b369b00d3f9b8fca6bd96d95d46dd343b69a28ebfa49010792a390836d6b4c` |
| Stronger `AlignedFlowOpeningFixture.lean` | `c86ce3276d02363d24e75dec39dbb5641cbdbdcf3a4c0b4520bda11e5611ae86` |
| `FlowCloseRuntimeControl.lean` | `ec3f44b53df579491a8f26c7e720d97315dc596a37b9444fac178cf83cd732b3` |
| Fresh independent `AlignedFlow.olean` | `e2d7c4391467207b37317b0d86b3a270f2222a0b2511a96c9adf2fbd2ab6a068` |
| Fresh independent runtime-control artifact | `5b831c275c8adf35686981168c63877f48968419cad64cd8177a82e55f7133bd` |
| Fresh independent earlier fixture artifact | `75987b49dbe514cd9d481b827e4d19936b8b256c5f05cd64aeecfe7975e35549` |

**Verdict: no correctness, source/prefix-coherence, endpoint, all-floor-cast, circularity or new-native-site defect found.** The stronger opening fixture produces content/key syntax through actual flow execution with its base fixed to the real opening and prior prefix fixed to actual token events. It does not supply manually typed flow content as that output.

## Critical / Important / Minor findings

No Critical or Important proof defect found.

**Minor — exact-set equality is read back, not hard-asserted (`AlignedFlowAxioms.lean:12`–`:24`).** The guards reject any new axiom outside the old set and reject sorryAx. Reverse containment is logged as exactSameSet rather than guarded. The independent replay reads **true** for both sets, so exact equality is warranted for this snapshot. A future strict-subset change would not fail these guards; the enforced invariant is no growth/no sorry, not permanent equality of both sets. This is a guard-strength/reporting distinction, not a defect in the current proof or its current axiom boundary.

The remaining semantic/operational limits are explicit: the current fixed separator is typed fixture syntax, universal S-key erasure is not supplied, OpenFacts is still a substantive before semantic premise generically, and the complete B/BF/strict-gap integration remains open.

## Exposed current flow invariant and Rule 8

`FlowAt` (`AlignedFlow.lean:20`–`:28`) retains the existing FlowInv data but exposes its original base, route floor m and pre-flow event prefix prior as parameters. TFlowStackK is indexed by that same base; FlowRoute uses the same base/floor/prefix; exact `ec ++ eo = prior` links the current FlowCoupled prefix to it. This is semantic source/event/route data already present in FlowInv, not a mirrored scanner stack or an old ScannerState snapshot.

`to_inv` and `of_inv` (`:54`–`:63`) merely hide/expose those parameters and the exact prefix equality. The latter intentionally yields an existential base; it alone does not identify that base with a named opening in the input. That was the limitation of the earlier fixture, addressed by the stronger opening producer/fixture below.

`ClosedFlowAt` (`:33`–`:36`) exports the actual **after cursor**, event list, TFlowContent from the retained base for every floor admitted by the **current** minContentIndentOf, and exact current token coupling `goOut = (prior ++ events, [])`. It carries no before state. Original base is a source position; floor is a grammar/route obligation bounded by current metadata; prior is tied to actual event coupling rather than an arbitrary ghost owner index.

## Actual fold, current-floor cast and event order

`FlowAt.step` (`:67`–`:204`) follows the production flow_fold_step case partition and preserves its validation gates. Actual full success rules out error branches; the in-flow allowDirectives/invariant facts rule out structural success. Flow, key and content branches invoke the same production accumulation/coupling laws. The stay-inside branches preserve the exact original base, m and prior, while appending new live events in the original order.

In the flow branch, the within-flow alternative's base equality is used explicitly. The alternative that would start a fresh base requires input depth zero and contradicts the positive input depth, so a nested flow step cannot silently select a new original opening. Key/content fallthrough similarly keep the base and fixed prefix.

The old m bound is transported through actual inside-flow indent equality. At outer close, the exact same equality gives `minContentIndentOf after = minContentIndentOf before` (`:130`–`:137`). The existing close producer's all-admitted-floor content is therefore correctly reindexed to **every current after floor**, not just the old existential m or an unbounded arbitrary n. Endpoint correspondence comes from the actual close producer. No new source location or manually supplied content is substituted.

The exported coupling is the actual close goOut equation rewritten by `ec ++ eo = prior`. Event concatenation is only reassociated: prior remains before all live flow events; existing live events remain before this step's newly produced events. The existing Depth0 result is constructed with its same route and scanner/S/trace data in addition to ClosedFlowAt. No chosen after-prefix event list or final trace is a premise.

## Generic completed-key constructor

`ClosedFlowAt.key_completion` (`:41`–`:52`) consumes the produced closed content, a real original `SSeparate (n+1) .flowOut slot base` and the current floor bound `n+1 ≤ minContentIndentOf sc`. It builds exactly the TBlockIndented n block-out key by the existing node/flowInBlock/content constructors. The off-by-one is correct: the node's floor is n+1, while the returned block-indented entry width is n.

The result keeps the actual ending correspondence and the **same** key events/current goOut equality. Arbitrary trailing SSLComments are accepted; they do not introduce semantic events. The proof body is constructor-only and its printed profile is standard-three only. It does not prove that arbitrary scanner preprocessing supplies the original separation at the desired own-row width, nor erase T syntax to S syntax universally.

## Actual opening and exact prefix selection

`FlowAt.open_of_facts` (`:210`–`:349`) receives an actual full zero-to-positive step, its actual preprocessing, actual prepared cursor correspondence at the requested base, exact prepared token events and the existing OpenFacts before obligations. It does not receive FlowInv/FlowAt at the output or completed content.

The full scanner branch/gate partition is the same as flow_open_step. Structural, block and content alternatives cannot increase the depth; errors contradict actual success. The supplied preprocessing pair is identified with the actual branch pair by deterministic Except/Option equality before its OpenFacts is used (`:260`–`:264`, `:321`–`:324`). No arbitrary other walk is substituted.

The real open accumulator supplies an opening base sb with actual prepared correspondence. ScannerSurfCorr uniqueness proves `sb = base` (`:325`). OpenFacts supplies the actual prepared goOut equation with `ec ++ eo`; comparing it with the provided actual event equation proves `ec ++ eo = prior` (`:326`–`:327`). Thus fixed source identity and prefix are derived from actual correspondence/events, rather than chosen after the fold to fit a desired content span.

The park, first-bare and actual document-suffix route cases are inherited unchanged from production flow_open_step, including separation/under-run/tab obligations and the real document-end marker for the suffix case. No new implicitContinue or marker-free restart arm is introduced. Generically, OpenFacts can carry whatever already justified source route its caller supplies; this addition does not independently certify the language restrictions of every broader original constructor. The actual fixture uses its original root-question content park.

## Baseline runtime control and substantive opening facts

`FlowCloseRuntimeControl.lean` constructs actual Depth0 at the reached question from the real root trace producer, initial S depth-0 state, actual question step and actual ScanBundle (`:10`–`:16`). Its OpenParked proof is built from **physical newest-key/last-key token observations** plus the actual right landing (`:17`–`:32`). There is no native OpenParked or native semantic source/flow invariant assertion.

OpeningFacts follows through the existing original-park producer using actual before Depth0, directive-clear/character consequences of the actual full opening and those physical token facts (`:33`–`:37`). The old production flow_open_step/fold then produce baseline FlowInv and closed Depth0. This is a useful actual runtime control, not a proof of universal OpenFacts supply.

## Stronger fixture fixes the actual source and prefix

The earlier AlignedFlowFixture derives an existential base/floor/prior from the baseline FlowInv and folds it to a close. It remains a valid control but does not itself name the actual opening base. The stronger AlignedFlowOpeningFixture is the warranted source-identity result for this fixed input.

The stronger fixture obtains before correspondence and **empty current event coupling from the aligned root-produced packet** (`AlignedFlowOpeningFixture.lean:14`–`:25`). Actual preprocessing transports both. Its only extra base observation is the real prepared cursor matching the fixed opening position. Prior=[] is derived from the root state event equation and silent preprocess; it is not a new native semantic prefix oracle.

`sourceOpen` invokes the new producer with that actual base/prefix and substantive OpeningFacts (`:26`–`:27`). `sourceClosed` traverses actual scalar and outer-close steps via the exposed fold, returning Depth0 and ClosedFlowAt at **that same fixed opening and prior=[]** (`:28`–`:31`). It does not use earlier AlignedFlowFixture.actualClose/actualContent or the baseline openedTrace/closedTrace as its output source.

`actualContent` fixes the endpoint to the real closed cursor gram via the earlier module's **cursor observation only**. The one explicit `emptyClosed` native token-event reading then fixes the produced events to [] by the exact coupling equation (`:32`–`:41`). Content itself comes from the actual close fold, for every current admitted floor; no manually typed TFlowContent or semantic native content oracle is supplied. Gram is immediately after the actual closing bracket, before trailing comments/newline/colon—not EOF.

`currentFloor` uses the actual frozen source row's nonnegative column and the actual closed Depth0 bundle's Mono/base to prove that the current top is nonnegative and hence floor 1 is admitted (`:42`–`:48`). It does not observe a native selected width or independently assume the needed bound. The frozen source and the bundle refer to the same actual closed state.

`actualKey` then consumes the generic key_completion with the original fixed typed separation and that current bound (`:49`–`:58`). It obtains TBlockIndented 0 at the original slot, through arbitrary SSLComments after gram, with the produced empty event list. This resolves the previous manually supplied flow-key **T syntax** for this fixed case. It is not yet a universal operational separator-at-own-width producer, S erasure theorem, arbitrary input key producer or a new EOF/TraceOf theorem.

The stronger fixture imports the earlier fixture for actualCursor; source inspection shows it does not consume its existential source/content result. Its source/floor/event dependence instead comes from the new matched opening/close path plus real frozen/bundle facts. Current event-prefix alignment and live flow events are retained by the FlowAt coupling, unlike the metadata-only frozen component.

## Exact inherited axiom boundary and replay

Fresh printed profiles and executed meta comparisons reproduce:

| Generic declaration | Current axiom boundary |
|---|---|
| ClosedFlowAt.key_completion, FlowAt.to_inv, FlowAt.of_inv | standard three only |
| FlowAt.step | **76**, exactly the existing flow_fold_step set |
| FlowAt.open_of_facts | **23**, exactly the existing flow_open_step set |

Both exactSameSet readings are **true**. The 76/23 profiles include existing native call sites; these laws are **not** all standard-only. No new native, custom or sorry dependency is introduced. Current non-native axiom names are only the standard three. Concrete fixture profiles additionally contain their declared physical token/cursor/flow/reach observations; actualContent/actualKey include the explicit emptyClosed token-event observation. No native desired content/key/source result is asserted.

Using Lean 4.36, freshly compiled the core, replayed its axiom/meta-guard file, freshly exported the runtime control and earlier fixture as prerequisites, then replayed the stronger opening fixture. All five processes exited **0**, without errors, warnings or sorryAx. Fresh artifact directories preceded unchanged reviewed prerequisites.

| Independent log | SHA-256 |
|---|---|
| `aligned-flow-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `aligned-flow-review-axioms.log` | `6d2e78d4a94a5fa2faa7895b04b883c88d496c915b46356f459058104ea18417` |
| `aligned-flow-review-runtime-control.log` | `728c2be58f30e492b8617c1308e0ea513effbeae43e2304c8975659c49b9eff5` |
| `aligned-flow-review-fixture.log` | `dc8dd6a6fefe9c35f565be550f32c6ffb483fb836a75e7678463cc2af1eee3e2` |
| `aligned-flow-review-opening-fixture.log` | `a3ca9f74ddd968710c1620bd14c892466c212dbf0d9b2abc79e8e095c33793e9` |

Initial namespace/Decidable/recursion and earlier elaboration failures remain separate preserved failed runs. They are not used as accepted evidence or substituted for the final exact-hash replay.

## Remaining proof boundary

Warranted: the existing semantic flow fold can preserve a fixed actual opening/floor/prior prefix and export actual outer-close T content at its real after cursor for all current admitted floors, with exact current event coupling. Real opening correspondence/events fix the source base/prefix. The concrete stronger fixture derives its key T grammar from that actual produced content and current metadata, rather than manually typing the flow body as an output.

OPEN: universal OpenFacts/source supply and remaining opening branches, operational original separation at each own width, universal S-key erasure/consumer handoff, complete joint B/BF and ancestor/history phases, every R2 root, all global gap fields and strict production integration. Zero obligations retired. No production/source/index/HEAD mutation, broad build, proof development or delegation was performed; only this report, five bounded logs and fresh review artifacts were written.
