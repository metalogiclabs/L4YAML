# Independent bounded review — flow projection and owner from actual close

Snapshot: 2026-12-06T16:03:02Z; the six proof/control files remained byte-identical through replay and the additional boundary check. Production worktree remained clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `FlowSurfaceProjection.lean` | `9acec98ab4acd9a867f1090101930a098e92039611280697ecb251b4e09af85d` |
| `FlowSurfaceProjectionAxioms.lean` | `d2f8592eea9e9ccfe3c3d8be6fcf6251dfbc00826f477124cf7df2969529ec01` |
| `FlowSurfaceControl.lean` | `1c47961accfdb2ff420ece594f6aec59c8aa86b548701472472ad8c0904820d9` |
| `FlowKeyFromClose.lean` | `41c83041716f7ca1df603c92f90306c9ca238980ac50ea1fcd5638c80a5c2fe0` |
| `FlowKeyFromCloseAxioms.lean` | `78baacad809ab9d364c1a7c402563a21fd7f72f8c2bee0ebe6fe1155f5b9893c` |
| `FlowKeyFromCloseFixture.lean` | `8a193d40ec83cd9be7138a033b8b41b8cd01c00477628d3d71a84c6e5dc065a7` |
| Additional `FlowKeyBoundary.lean` | `c59badad10f2bbd9e125a1e63616bf496a9d724fb1d35e499fe5adb38f1e7a95` |
| Fresh independent projection artifact | `51cf186c57d5e3f824d55ef5340a6121c7a655d3388cf150afe549c6cf4c1638` |
| Fresh independent key/owner artifact | `14af20c9ff1b7b3938d88fdd6e8aeb25c626ec3bac4eb551186c933d5117dea0` |
| Imported matched opening fixture artifact | `0a5e1a03fbbc0dce69c9a9d37d66db92a43b9bba0972612cab32b94a3eeb4470` |

**Verdict: no actionable projection, source-span/context, key/owner circularity, current-domain, arbitrary-tail or event-coupling defect found.** The S/T key and Owner now come from actual produced closed-flow content. The fixture does not consume the older manually typed `[a]` key or the emptyClosed event oracle. The additional two-sided boundary guard resolves the earlier exact-set-guard minor without altering that historical review.

## Critical / Important / Minor findings

No actionable defects found. Material limits remain:

- Original separation is still supplied typed syntax; there is no universal operational separator-at-own-width producer here.
- The actual root has a nonempty own mark 0, but its proper-ancestor domain `< 0` is empty. The generic ancestor callback is proved; nonempty-ancestor production qualification remains open.
- `tracePays` couples a complete typed **future EOF grammar** to actual **closed-prefix** goOut events. It does not assert final scanner-token TraceOf or prove future suffix token-event preservation.

## Exact structural annotation projection

`TCNsProperties.to_surface` (`FlowSurfaceProjection.lean:11`–`:29`) preserves tag-first versus anchor-first ordering, optional pair separation and exact indices/spans, projecting only the underlying syntax leaf fields. Assurance annotations are intentionally forgotten in the S result.

The ten mutual projections (`:32`–`:182`) structurally match all **51 flow/JSON constructors**, with the property cases handled separately. Alias, plain/quoted content, recursive sequences/maps, explicit/implicit pairs, JSON adjacent-value distinctions, empty keys/values, property content and suffix separators are sent to their matching S constructor. Every result type fixes the same n, YamlContext and source endpoints. No branch replaces those by existential or weaker indices, swaps a separator or conflates JSON and YAML key cases.

Termination is checked structurally on the input derivation across the mutual group. No fuel, recursion axiom, desired surface-output premise or native syntax assertion is used. All eleven fresh profiles are **propext only**. The later key source retains the original T witness/events alongside the projected S witness, so assurance data is not discarded from the combined result.

The nine independent paired controls (`FlowSurfaceControl.lean:6`–`:34`) build both S and T syntax before applying this projection: empty sequence/map at n=0/1/2 in flowOut/flowIn/flowKey contexts, plus alias, anchor and tag examples. They are actual paired constructor witnesses, not proof-irrelevance pins or semantic native oracles. They are finite shape/index controls; the exhaustive kernel match establishes the broader constructor coverage.

The cases-recursion and inaccessible-index attempts remain preserved as superseded sources/failure logs. They are failed elaboration evidence, not accepted axiom-bearing projections.

## The same actual content produces both named-slot keys

`ClosedFlowAt.key_source` (`FlowKeyFromClose.lean:17`–`:32`) receives actual produced content, the original SSeparate at floor n+1 and the current admitted-floor bound. It selects **one** content witness at that floor. That node supplies the projected S content and unchanged T content, wrapped at the same named slot/base/ending and correct block-indented index n versus node floor n+1.

The output has one actual ending correspondence, one event witness, both key proofs through arbitrary trailing SSLComments, and the unchanged exact goOut equation. A completed key, Owner, chosen ending or desired empty event list is not an input. Neither source identity nor assurance events are reconstructed from a later explicit-key register.

This is a generic closed-flow S/T key construction under the meaningful original-separation/current-bound obligations, rather than manually typed flow syntax for one fixed input.

## Whole-map history, current mark domains and arbitrary tails

`MapSource.owner_from_flow` (`:38`–`:56`) takes a retained whole-map source at a real current Fin row, matching typed MapPrefix to the question, the question token and actual ClosedFlowAt at that same scanner state. Its separation and bound use the **actual selected row width+1**, not an independent width or mode flag.

The new key source supplies the named-slot S/T proofs and actual cursor/events. The Owner is built from that key. Its complete callback calls source.complete on `history.complete entry tail`; its proper-ancestor callback calls source.resume on that same whole body. Thus every previously completed entry, the entire supplied current entry and arbitrary later mapping tail remain in order. No generic callback truncates the tail to nil.

Older queries are current actual marked columns strictly below the selected width. No stale mark roster or new deeper owner is copied in. Owner itself need not assert current membership of its own column—retained certificates may outlive that mark—but actual fixture membership is available from the frozen source. The typed MapSource supplies the mapping role; no universal sequence-role/row-kind identification is introduced.

All new indices are current scanner projections, source positions or grammar/event obligations. There is no old ScannerState, mirrored row list or desired after Owner/packet assumed under another name.

## Genuine actual-close factory dependency and payment

`sourceOwner` (`FlowKeyFromCloseFixture.lean:10`–`:22`) gets the original matched source/literal at the real closed state from the reviewed frozen-root path. Its actual width is derived from that literal and row-width equation. It invokes the **new** owner_from_flow with the produced AlignedFlowOpeningFixture.sourceClosed content, matching root history, fixed original separator and current floor proof.

It does not use AlignedFlowOpeningFixture.actualContent/actualKey/emptyClosed or the older frozen fixture's keyBody, sequence, traceSequence or completed payments. Events remain existential with exact actual coupling. Only separator/comments and the scalar b-value syntax are reused as static future payload.

`ownerPays` (`:26`–`:33`) identifies the produced ending with the actual closed cursor gram, then consumes this newly constructed Owner to build the real question/key/colon/b-value entry through EOF. Its S key originated from actual close content via the projection, rather than an old typed `[a]` key.

`tracePays` (`:35`–`:48`) independently consumes the new named-slot T key and matching retained T whole-map continuation. The future explicit entry has the key's actual event list, real colon, b-value events=[] and final map tail. Full typed EOF events therefore equal actual goOut at the **closed prefix**, with no emptyClosed oracle. Prior=[] was already fixed by the matched root/opening source; it is not chosen after observing the final content.

The current ending is after the actual closing bracket, before the future comments/colon/value. A complete future T grammar plus this prefix equality is useful but not final scanner-token TraceOf. No stream restart/implicitContinue is introduced; the same original bare-root context supplies both payments.

The own root mark is genuinely present upstream. However, root width 0 has no proper Nat ancestor, so this fixture is not evidence of nonempty proper-ancestor production/payment. That qualification remains open despite the universally proved callback.

## Fresh replay and exact native boundary

Using Lean 4.36, freshly compiled both new cores with `-o` into `flow-key-from-close-review-olean`, replayed both axiom files, the paired control and the new fixture serially, then replayed the separately added FlowKeyBoundary file. Fresh artifacts preceded the previously fresh unchanged aligned/frozen/root/map prerequisites. All **seven** processes exited **0**, without errors, warnings or sorryAx.

The eleven projection profiles use propext only, and both new key/owner producers use only the standard three. No new generic native/custom site is introduced. On this exact snapshot, concrete sourceOwner has 95 axioms and ownerPays/tracePays 96, including inherited aligned-flow/scanner sites and explicit physical reach/cursor/floor/park observations. These concrete results are not advertised as standard-only.

Fresh concrete profiles contain **no emptyClosed/actualContent native event oracle or arraysAtOpen site**. Direct source inspection also excludes the old keyBody/sequence/traceSequence/completed-payment proofs. Axiom-free syntax-helper names cannot meaningfully be excluded by an axiom-name grep alone; the new direct call chain establishes that distinction. Full profiles are retained in the logs.

| Independent log | SHA-256 |
|---|---|
| `flow-key-from-close-review-projection-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `flow-key-from-close-review-projection-axioms.log` | `431e0110d1d652cde282a2cd0c55c4c9c7fd1f274b1c58af04c6a3addf8a4a6a` |
| `flow-key-from-close-review-control.log` (empty; examples compiled) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `flow-key-from-close-review-owner-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `flow-key-from-close-review-owner-axioms.log` | `5576e16ef173afd56ee2e2db9dc3bd80119c61f810a44ca30de6eda604b672d6` |
| `flow-key-from-close-review-fixture.log` | `39152004590dd8fb9cf04c2849de1c4057a57872a13c8c6d4cb271d61a7812f5` |
| `flow-key-from-close-review-boundary.log` | `8afff013a9c018348307d93a80b55969cc962a13c2fb56e90a95cb32114f49a8` |

## Additional boundary guard resolution

FlowKeyBoundary (`:5`–`:16`) now enforces **both** axiom-set inclusions for the exposed flow step/opening against their old baselines, and rejects sorryAx. Independent replay reads PASS at **76/23**. This resolves the previous AlignedFlow review's minor about equality only being logged; the older source/review is preserved accurately rather than rewritten.

The new verifier also reads actual kernel inductive metadata for the ten flow/JSON kinds: counts 4,5,4,2,2,3,13,2,3,13, totaling **51**, plus the separate properties projection. It checks all eleven projection profiles are at most propext, and both key producers have only standard-three axioms. The constructor total is a verified inventory reading, not a hardcoded expected-total assertion; exhaustive compilation of the projection match checks its current full coverage. No semantic proof conclusion is taken from an unverified source-text constructor count.

The reported separate nonempty-ancestor runtime probe is not part of these reviewed files/results and is not promoted here. It remains a candidate for future source qualification.

## Remaining proof boundary

Warranted: annotated flow/JSON syntax projects to exact S grammar without changing index/context/span; actual closed content plus original separation/current bound constructs matching named-slot S/T keys and a real Owner with complete-entry/arbitrary-tail callbacks. The root fixture consumes that new S key/Owner through EOF and builds future T EOF grammar with exact actual closed-prefix events, without an old key-syntax or empty-event oracle.

OPEN: universal operational original separation at own width, nonempty proper-ancestor production qualification, other source/opening/property/history phases, future suffix scanner-event coupling, full B/BF, every R2 root, all global gap fields and strict production integration. Zero obligations retired. No production/source/index/HEAD mutation, prior-review edit, broad build, proof development or delegation was performed; only this report, seven bounded logs and fresh artifacts were written.
