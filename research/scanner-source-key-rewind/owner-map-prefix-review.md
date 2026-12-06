# Independent bounded review — actual-row owner mapping-prefix port

Snapshot: 2026-12-06T11:45:54Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| `OwnerMapPrefix.lean` | `7f15cddd84a7977be8ef391ba7345a0c9ac0d55e89790c640381351b24ab2aa8` |
| `OwnerMapPrefixAxioms.lean` | `3dc6f5d3b5b6c23c1d5d34ea207cbbe6ebb152237cf4d152c7a6873c9f0b861a` |
| `OwnerMapPrefixFixture.lean` | `457f11c1f58594e6ef3ca1409480a9e98ed70c43e280e989ff28819eaefdfc3f` |
| Unchanged reviewed `OwnerSource.lean` | `d95923eaf81ffd5b2c6eb6fa25c9bba7c1e35a7f98a23b77aca3621ce5440632` |
| Fresh independent `OwnerMapPrefix.olean` | `723c2d1e1598dbb7ed852214278fbff81470ebc65b3ceae4809ffe2b2fee0812` |

**Verdict: no correctness, entry/tail loss, own/ancestor-bound confusion, stale-domain reuse or circularity defect found.** The earlier bounded S-side mapping-family construction is compatible with the actual-row/current-domain representation under its explicitly stated ancestry conditions. This is compatibility qualification of that family law, not new universal owner coverage.

## Critical / Important / Minor findings

No actionable defects found in the bounded port. The standing sequence/indentless grammar-role qualification from the OwnerSource review remains open.

## Original entries and arbitrary tails

`MapPrefix` uses actual row width in existing grammar combinators. `complete` and `push` preserve all completed entries and their actual following indentation in original order (`OwnerMapPrefix.lean:9`–`:30`). `complete` retains the arbitrary current entry and arbitrary supplied mapping tail; it does not replace the earlier prefix or final tail with nil.

`MapOpening` (`:32`–`:38`) uses actual parent/child Fin-selected rows. Its compact case explicitly ties the grammar offset to their projected widths; its landed case includes actual comments, indentation and strict width separation. `deeper` follows from those declared source facts. `one` and `embed` (`:43`–`:67`) respect the actual parent row kind, adding a nil sequence tail only when embedding the completed current node into a sequence parent's Fill. This is the same “one completed parent item” embedding capability as before; it does not remove the arbitrary tail of the nested child map.

The mapping child kind is an explicit premise of both family constructors. They do not silently identify arbitrary actual row kinds with mapping grammar roles.

## Own column versus ancestor domains

`throughMapPrefixQuestion` (`:69`–`:111`) accepts a real original parent interface, source map opening, complete history, actual question literal and the explicit condition:

`marked column < child width → column ≤ parent width`.

That strict premise correctly leaves room for the newly owned child column. The output's `resume` splits the inclusive queried domain into the own-column case and strictly older columns. The own case builds a complete explicit entry with arbitrary value/tail and routes it through the full original history and parent `complete`; the older case uses the original parent's `resume` with the proved parent bound.

Its `retain` capability is preserved for the whole domain, not one previously selected owner. The newly owned column gets a genuine key certificate, complete entry/tail continuation and strict-ancestor payments. Every future strict ancestor is first brought into the current mark domain by the explicit cover, then into the original parent's domain by `ancestors`. Existing older owners are obtained from the original parent's own `retain` using a correctly weakened future cover. No desired owner or current-entry route is assumed as a substitute for this work.

`throughMapPrefixValue` (`:113`–`:139`) uses the stronger **inclusive** condition:

`marked column ≤ child width → column ≤ parent width`.

Because the child is strictly deeper, this excludes a still-marked child column. That is the correct contract for the consumed explicit-value phase demonstrated by the fixture. Replacing this with the question law's strict bound would leave the value-side own-column obligation unsupported. The proof embeds the completed current explicit key/colon/value entry together with every preceding sibling, then transfers all original parent capabilities on the surviving domain. Its internal nil child tail closes that current completion; it does not erase history or claim automatic support for an unconsumed key/new future sibling without new source construction.

`ParentSlot.owners` (`:141`–`:146`) only upgrades the bounded parent family to all current marks after an explicit `top` proof that every current mark lies at or below the selected row. It does not claim a lower parent covers arbitrary newly deeper marks. `Owner.colonAncestorReturn` (`:148`–`:158`) preserves the full actual entry and arbitrary supplied mapping tail and pays only strict ancestors, exactly matching the original owner contract.

## Actual state-7/state-9 family fixture

The source is constructed directly as actual character suffixes for the depth-3 question/map example, with explicit S constructors for its empty key, `w`, `h`, `i`, `y`, `z`, indentation and comments. No `firstEntry`, `keyValue` or old R2 parser helpers are used to obtain grammar witnesses.

At actual `prefixAt input 7`, native metadata pins the real row indices 1/2/3, widths 0/2/4, mapping kinds and current marks `[0,2,4]` (`OwnerMapPrefixFixture.lean:62`–`:75`). The root source continuation is built from true root syntax. `parentSlot` introduces width 2, `history` stores the complete prior width-4 entry through its actual indentation into `? h`, and `returnedSlot` preserves the original width-2 parent while introducing the returned width-4 question (`:77`–`:106`). `allOwnersAtH` covers all three actual marks with actual `h` completion (`:107`–`:115`). It is not an empty family or a width-4-only owner.

At actual `prefixAt input 9`, the real rows still include widths 2 and 4, while current marks are `[0,2]` (`:117`–`:126`). `sameParent` pins structural equality of the actual selected width-2 rows. `parentAtI` reindexes the **original width-2 parent**, using actual mark survival; it does not reapply a stale width-4 question owner after that mark was consumed (`:127`–`:133`). The previous mark at width 4 was already outside this parent's bounded local domain; the concrete reindex demonstrates a changed scanner mark set and equal relevant row, not deletion of an owner at or below width 2.

The source history is transported by its actual equal width, the complete `h` key/colon is retained, and the value family uses the inclusive post-consumption ancestor condition established from `[0,2]` (`:134`–`:145`). `allOwnersAfterI` covers both surviving owners with actual `i` completion (`:146`–`:154`). Newly deeper marks are allowed by the generic reindex interface, but this specific example demonstrates removal of the consumed child mark rather than a new deeper-mark birth.

The actual width-2 `: y` and width-0 `: z` are then paid using the full-entry/tail owner consumer, reaching `SLYamlStream start eof` for the complete fixed source (`:156`–`:165`). This is the complete S grammar endpoint, not merely an unspent ancestor promise. The root route is `nodocMapRouteF`/`single`; the original entries remain within that same document. There is no new `implicitContinue`, fresh-document restart, detector fallback or empty bank branch used to discard history.

The scanner cursor and full acceptance checks are separately compiled native controls. They are not assumptions of the grammar constructors. In particular, their absence from the final grammar axiom profile is expected; source spans and scanner states are separately pinned rather than an entire semantic trace being assumed.

## Actual-row discipline and scope

Widths/kinds come from current actual rows, and all owner domains come from current `markedCols` queries. The new MapOpening uses actual row selectors, source coordinates and a grammar-offset equality; it does not restore a mirrored List Nat, independent Bool mode or saved scanner snapshot. Reindexing still requires its actual row/domain evidence. The port imports current `OwnerSource`, not conflicting old R2 definitions.

This is S-side owner/source semantics. It does not establish event/handle coupling to token events or an event-indexed trace. The root/mapping fixture matches its row kinds; sequence/indentless source roles still need appropriate actual-row grammar embeddings. No general equivalence with every old Bool-indexed Slot, or universal selection of the right actual row, is implied.

## Fresh independent replay and axioms

Compiled the exact core with `-o` into a separate review directory. Both the new fresh core and the previously fresh unchanged OwnerSource review artifact were placed before the campaign path for the serial axiom/fixture replays. All three processes exited **0**, with no errors or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `owner-map-prefix-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `owner-map-prefix-review-axioms.log` | `0478b1a3fd614bce82aa6a15650c553e1e0cea280b53d938eee379f162b2ccd3` |
| `owner-map-prefix-review-fixture.log` | `2fff5a31267b6b0ddb104c334cfb62da45a95669707a8ad886f28fc9193990df` |

The nine generic profiles are independently reproduced: the first eight use `[propext, Quot.sound]`, and `Owner.colonAncestorReturn` uses `[propext]`. No generic proof uses native scanner observations. The concrete `allOwnersAtH` has eight visible native row/mark/reachability sites. `allOwnersAfterI` and the final `grammar` have thirteen visible native row/mark/reachability/row-equality sites. The grammar fragments themselves are direct kernel S proofs; there are no hidden reader-helper native axioms.

## Remaining boundary

Warranted: actual-row/current-domain compatibility of the retained mapping-prefix owner family, correct own-versus-ancestor bounds before and after an explicit value, concrete parent reindexing between the actual states 7 and 9, complete current owner families 0/2/4 then 0/2, and a complete S grammar derivation through EOF for this fixed input.

Still OPEN: universal row/source selection and grammar-role compatibility, sequence/indentless cases, production of the ancestry/coverage premises at arbitrary transitions, universal owner births/preservation, T-event and handle alignment, full B/BF, every R2 root and all gap fields. The earlier bounded family law has been represented compatibly here; no new universal invariant or R2 retirement follows.

No source/repository/index/HEAD edit, broad build, new proof development or agent delegation was performed. Only this report, fresh review artifacts and bounded replay logs were written.
