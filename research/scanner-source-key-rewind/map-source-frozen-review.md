# Independent bounded review — whole-map source, question replacement and freezing

Snapshot: 2026-12-06T13:26:36Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `MapSource.lean` | `064df64d65a9afdc429cbe7801add2658089ba65ded8b11d82eda6e89cdbed93` |
| `MapSourceAxioms.lean` | `7b9f1f3befb9ff3442f5fc3d2820bfe02157e6540f6d36df2a5faef0cf374d62` |
| `QuestionReplacementControl.lean` | `091eaf9b90435b27ee5d30ebc114665038fc337ae56bd647800295a3d8569296` |
| `QuestionReplacementFixture.lean` | `2fff8f50567cd426b0118174aafbd7b8d51e3eccbb1f32f14f667478aa5e3bf1` |
| `FrozenMapSource.lean` | `76e4cf9e9c6781a3f8ad9d2214b9208d68fc4679a46266c5d0fd4881a0e7bdbe` |
| `FrozenMapSourceAxioms.lean` | `560f0efac4c1b6b6f70b9aacc7f52912ff3b9be46127a255c70a59781a1d99e4` |
| `FrozenMapSourceFixture.lean` | `52fe5ec5cdc7807a10188c8dcaad8c4d182781b5be6cc7cbbaa2024e22a4e0c3` |
| Fresh independent `MapSource.olean` | `7a3779b14c6877f2ccb53fa356f5d48ca060961bb1e581744ec7d8328cc30fe7` |
| Fresh independent `FrozenMapSource.olean` | `b466d25abff9a4c8020387e468a2a47989bd0d89cb92c858f6053d49f9c30dad` |

**Verdict: no actionable correctness, role/domain, circularity, history-loss or frozen-transport defect found within the declared contracts.** The original whole-map continuation is the appropriate separate capability for same-width question replacement: its proper-ancestor domain survives while the old own question expires, and typed completed history constructs the new own-question certificate. The concrete replacement pays a real ancestor packet through EOF. FrozenMapSource preserves that component through actual in-flow steps, including the outer close.

## Critical / Important / Minor findings

No actionable defects found. Material limits remain:

- MapSource retains a whole-map context and its **proper-ancestor** capabilities (`MapSource.lean:13`–`:25`), not the current own-question leaf or the currently completed entry history. The current MapPrefix must still be retained/supplied separately to `MapSource.question`.
- `MapSource.preprocess` derives mark-domain restriction from actual preprocessing, but still requires equality of the selected surviving real row (`:95`). It does not universally find such a row after unwinding.
- FrozenMapSource is existentially packaged original source context and proper-ancestor family (`FrozenMapSource.lean:13`–`:14`). It does not retain active key/value syntax, a current MapPrefix, event coupling or a complete BF invariant. The positive frozen fixture does not pay a completed flow-key/ancestor packet or prove T grammar/TraceOf.

## Whole-map contract and source-role separation

MapSource fixes the original `first` source position and actual row width but leaves the current question unfixed. Its `complete` consumes a full `SCompactMap` from that first position; `resume` and `retain` use current actual marks strictly below the selected width. This removes the stale own-question identity from the preserved component without discarding the original enclosing map continuation.

`of_parent` (`MapSource.lean:27`–`:40`) and `of_sequence` (`:42`–`:55`) embed the whole typed map behind the original ParentSlot or SeqSlot. Actual Mono and adjacent actual rows pay each proper ancestor. Every future mark cover is restricted through `parent width < child width` before the original retained family is reused. Neither assumes the desired MapSource or a current-question output packet.

The sequence constructor uses the proven SeqSlot grammar role, including at a mapping-kind parent row; it does not use the rejected row-kind/sequence-role identification. MapSource itself describes whole-map source syntax rather than asserting that its selected row currently has a particular kind. The later `question` constructor explicitly receives the mapping-kind equality where that equality is needed to interpret its Fill. The original source role and row choice must still be justified by the caller.

`MapSource.root` (`:57`–`:70`) constructs the bare-root route from actual root indentation/document-prefix syntax. Its noAncestor premise makes the proper-ancestor fields empty at a true root, as expected; it does not invent an older owner. The nested positive fixtures have a real proper ancestor, so the tested component is not limited to this root-vacuous case.

All complete-map entries/tails supplied to these constructors are retained within the original enclosing source route. `of_sequence` chooses a nil enclosing sequence tail through the reviewed seqEmbed; it does not expose arbitrary later enclosing sequence siblings from MapSource alone. Original enclosing sequence/map origins and current histories remain separate necessities for those future returns.

## Reindex, preprocessing and same-width question transport

`MapSource.reindex` (`:72`–`:87`) uses equality of the full actual selected row and an after-to-before cover for current queried proper-ancestor marks. Width equality rewrites both complete-map grammar and strict query bounds. Future cover is composed through actual current mark survival before the original retain field is called. No stale mark domain is copied unchanged across a transition.

`preprocess` (`:91`–`:100`) supplies that cover from the production `RegisterWitness.preprocess_markedCols` law applied to the actual before projection. Preprocessing can remove the old own mark and unwind deeper rows; the law needs neither own-mark equality nor a caller mark-cover premise. The selected surviving row equality remains explicit and is checked concretely in the fixture.

`scanKey` (`:104`–`:121`) uses the previously reviewed real scanKey row-preservation and proper-ancestor cover laws. Unlike a leaf ParentSlot/SeqSlot transport, it only requires selected width **≤** question column. Since its own query domain is strict, every queried column is still below the question column even when those widths are equal. The question's freshly written own mark is therefore excluded from the transported proper-ancestor domain, while the original map context survives unchanged. This is the consequential difference enabling same-width replacement, rather than a weakened claim of preserving the old own-question leaf.

Its operational prerequisites remain real successful block scanKey, current SlotsOk, SentinelBase, currentIndent≤col, and an after Fin row at the same index. No independent mode/columns list or saved state is added. Widths, row kind and mark domains remain actual current projections, source indices remain SurfPos, and the remaining fields are semantic obligations. The output is indexed by the actual after state; no old ScannerState is stored in it.

## Manufacturing the new question while preserving past entries and tails

`MapSource.question` (`:123`–`:155`) takes the original source, current typed MapPrefix and the actual new question token. It constructs a new ParentSlot. Its complete path uses all historical entries followed by the current explicit-empty entry; its own-column resume/retain paths expose the **whole** current explicit entry and an arbitrary later mapping tail before invoking source.complete. Its older-column paths use source.resume/retain with the corresponding strict bounds.

The own certificate is tied to the supplied new `question`/`slot`, not to the original map's first question. Future older marks are checked by the caller's inclusive ParentSlot cover and then forwarded into the source's strict ancestor family. No desired output ParentSlot, Owner, arbitrary-tail route or final stream proof is taken as a premise. Supplying the original whole-map context and completed history is still a semantic source-frame obligation; this group does not universally produce them.

The generic law preserves arbitrary existing MapPrefix entries and arbitrary caller-supplied current entry/tail. A concrete later tail need not be nonempty for that generic theorem to apply; the current fixture uses one historical entry and a nil later tail. No event-order theorem is asserted by these S-side laws.

## Actual replacement control and corrected failed model

The independently run control fixes:

```yaml
?
  ? a
  ? b
  : c
: d
```

It requires full scanner acceptance, actual present prefix states and exact pending-key/mark projections before preprocessing, after preprocessing and after question dispatch (`QuestionReplacementControl.lean:12`–`:30`). Replay reproduced:

| Actual phase | Marked columns | Pending key lines |
|---|---|---|
| Prefix 3, after a | `[0,2]` | `[none, some 0, some 1]` |
| Prepared before the next question | `[0]` | `[none, some 0, none]` |
| Prefix 4, after the new question | `[0,2]` | `[none, some 0, some 2]` |

Thus preprocessing expires the old own mark before scanKey installs the new question's mark at the same width. It is not correct to equate the prepared state with the old mark projection merely because their indent rows agree.

The retained `question-replacement-preprocess-mark-failure.log` explicitly rejects the former false prepared-state assertions and contains error-recovery sorryAx profiles downstream. That log is failed evidence, not a warranted proof result; it was preserved unchanged (SHA `061a8565d20916033f8941e36473d37d397227920dc8bf5aaf927c759b48cd2e`). The corrected current source and fresh logs have no errors or sorryAx. This finite control checks one accepted source; it is not universal question-domain coverage.

## Concrete forward source, nonempty history and EOF payment

The fixture reads actual prefix 3 without a default, preprocesses it to the next question and constructs the actual dispatch result. A separate full scanNextToken equality proves the result is actual prefix 4 (`QuestionReplacementFixture.lean:48`–`:71`). Actual prepared/after widths, marks, pending-line replacement and prepared cursor are pinned (`:72`–`:85`); first/new question positions are distinct.

`originalBefore` (`:97`–`:112`) constructs the original root ParentSlot, real landed width-2 map opening and whole-map source **at the actual before state**. Actual prefix Bundle supplies Mono. The native observation here is selected-row equality across preprocessing; a source frame or output grammar is not asserted natively.

`originalForward` then transports that source through actual preprocessing (`:113`–`:115`), and `transported` uses actual question scanKey, actual preprocessed SlotsOk/base, top/width bounds and the same selected index (`:116`–`:122`). It does not use the separately provided convenience `original` source constructed at prepared, nor assume the target source as input. The corrected native projections are compatible with the strict proper-ancestor interface.

`history` (`:123`–`:127`) contains the entire old `? a` entry with its empty value, followed by actual same-width indentation to the new `? b`. It is built from typed a-scalar syntax and `.explicitEmpty`, not from a guessed old owner. `newSlotSource` constructs the new question certificate from this real retained history. `newQuestionRoute` (`:133`–`:135`) explicitly retains that history, the full new entry and an arbitrary later mapping tail.

`ancestorPaid` (`:136`–`:141`) actually consumes source.resume at current mark 0 with `0 < 2`, the full historical old entry plus actual new `? b : c` entry and nil final mapping tail. `grammar` (`:142`–`:143`) then spends that real ancestor packet at the actual root `: d` to reach the true EOF. Mark 0 is present, and the applied body syntax is fully constructed, so this is a nonvacuous payment. No assumed owner, packet, trace, fresh document or marker-free restart is used. The root route is the previously reviewed single bare-document construction.

Actual acceptance, cursor and full-step controls are separately compiled observations; they are not all transitive dependencies of the final S grammar proof. This is a fixed-source grammar construction coupled to actual scanner snapshots, not yet a universal scanner-to-source transition field.

## Frozen component and the outer close

`FrozenMapSource.transport` (`FrozenMapSource.lean:16`–`:26`) preserves the same original `first`, selected row and entire MapSource capability under exact actual indents/pendingKeys equality. It reindexes a real after Fin row and derives the current marked projection equality from the two actual field equalities. It does not replace the proper-ancestor family by a trivial Prop or drop complete/resume/retain.

`flow_step` (`:28`–`:32`) applies existing full scanNextToken indent equality and the previously reviewed full pendingKeys preservation law from FrozenMapHistory. Its only flow premise is `before.inFlow=true`; it does not require after.inFlow and therefore includes the step closing the outermost flow collection. The preserved block-source component remains meaningful after that close, but this law alone does not thaw active syntax or produce a full BF/FlowInv.

The positive source `?\n  ? [a]\n  : b\n: c\n` reaches actual opened flow prefix 3 (`FrozenMapSourceFixture.lean:7`–`:20`). Direct root syntax and actual landed opening construct a genuine width-2 MapSource at that reached state, with Mono derived from its actual prefix Bundle (`:21`–`:33`). Marks `[0,2]` and the explicit `nonemptyAncestor` at `:34`–`:35` show a real queried proper ancestor 0, beyond an empty root-family example.

Two actual successful next-token results transport it through the a-scalar and outer flow close (`:36`–`:45`). The starting/middle in-flow and final flowLevel=0 controls compile. Exact operational row/mark preservation keeps the original proper-ancestor capability; no native equality of the desired frozen source is assumed. This fixture constructs the source directly at the opened state rather than proving a universal flow-opener source producer, and does not supply the completed flow-key entry/event syntax needed for a later packet payment or T trace.

## Fresh replay and axiom evidence

Compiled fresh MapSource and FrozenMapSource cores with Lean 4.36 `-o` into `map-source-frozen-review-olean`. Replayed both axiom files, the executable replacement control and both fixtures serially using those fresh cores before previously fresh unchanged question/sequence/frozen-history/owner/geometry prerequisite artifacts. All seven processes exited **0**. Fresh logs contain no errors, warnings or sorryAx.

All nine generic profiles are standard-only. MapSource of_parent/of_sequence/root/reindex/question and FrozenMapSource.transport use `[propext, Quot.sound]`; MapSource.preprocess/scanKey and FrozenMapSource.flow_step use the standard three. No generic native site is added. Both concrete fixtures use their explicit local reach/row/mark/control observations plus existing lexical native sites inherited by the actual prefix Bundle. Full concrete profiles are preserved, rather than described as native-free.

| Independent log | SHA-256 |
|---|---|
| `map-source-frozen-review-map-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `map-source-frozen-review-map-axioms.log` | `390a6a309d6992a8b6093e1318fea52688adef8562866687376aa676c7bf9335` |
| `map-source-frozen-review-control.log` | `5a0eb4db9de10bca11b260cda107faf511ec58a252bc2da76ff246b04ed1c683` |
| `map-source-frozen-review-replacement-fixture.log` | `ff413189d9640a97074bd372b2e5442ac9dc18f8ba19b06aa9669ecda8d6801a` |
| `map-source-frozen-review-frozen-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `map-source-frozen-review-frozen-axioms.log` | `3b8f8d3aae2648ba23149bc73c794cc476b0857127c159585de51875f1e98ebb` |
| `map-source-frozen-review-frozen-fixture.log` | `aaa9b5ab96ee38f688f343390c4dea79e553607a4f24851118e2351b0c5a83a6` |

Unchanged prerequisites checked by hash include QuestionAncestorTransport `a2c0245b2a26af0d191172f30225bd2ea229f1704e848a341a95629227d07ba2`, SequenceMapPrefix `ea534699c81774e0f6a9b64a738acf392de865578108d22f7893cc22f1133159` and FrozenMapHistory `2921d71fcb861087f292fbeaffb0c3f47a1f77c727619dcedc6cf7cfc6bbe460`. Their established review boundary was reused; no broad dependency build was performed.

## Exact remaining boundary

Warranted: a whole-map context can preserve its original grammar route and all current proper-ancestor capabilities across actual preprocessing and successful same-width question scanKey; typed prior-entry history then constructs the fresh own-question certificate without retaining a stale old question identity. The concrete old/new question replacement is modeled correctly and pays ancestor 0 through EOF. A full such proper-ancestor component survives every actual successful inside-flow step, including the outer close.

Still OPEN: universal supply of original source frames, selected surviving rows, current entry histories and grammar-role alignment; all other block/sequence/property/frozen phases, complete active ancestor-family evolution, event coupling and operational receipts within a full invariant; universal B/BF, every R2 root and the full gap. No existing strict production caller is changed, and zero obligations are retired. Integration must still avoid a StreamAccum-to-StreamBridge back edge by splitting or inlining the relevant S declarations/proofs before their strict consumers.

No source/repository/index/HEAD mutation, broad build, new proof development or agent delegation was performed. Only this requested report, independent bounded logs and fresh review artifacts were written.
