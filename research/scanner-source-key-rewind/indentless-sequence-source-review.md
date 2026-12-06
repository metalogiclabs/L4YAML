# Independent bounded review — implicit-value indentless sequence source

Snapshot: 2026-12-06T12:40:42Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| `IndentlessSequenceSource.lean` | `234b036859d7d45b2b37dc8152a2b03b0f146f37e044fe57abc93ed2315011e1` |
| `IndentlessSequenceSourceAxioms.lean` | `3a432fe3d0d5a7ebd1ca4e487fb597e087efe500e4e62c0e60b3ae01bb46a83e` |
| `IndentlessSequenceSourceFixture.lean` | `65f4dca5acf47c0e510d55a50f1b5f1bf4cd1a0260d2f9c5cb5f0f1d12f32990` |
| Fresh independent `IndentlessSequenceSource.olean` | `5a468f7065b43e48cade5ffba8214e81a59a5a34437e03ecffc9445f353ff3df` |

**Verdict: no correctness, grammar-context, tail-loss, mark-domain or circularity defect found in this bounded case.** The new sequence obligation separates grammar role from row kind, correctly reconstructs an indentless sequence inside an implicit mapping value, and supplies the original outer owner continuation. It resolves one actual source case behind the earlier rejected universal role identification, not every sequence source phase.

## Critical / Important / Minor findings

No actionable defects in the reviewed laws/fixture. Enclosing mapping-sibling continuation and universal source production remain explicit residuals, as detailed below.

## Role separation and arbitrary sequence tails

`SeqFill` (`IndentlessSequenceSource.lean:13`–`:15`) is a fixed grammar obligation: a `.blockIn` item plus an arbitrary `SCompactSeqTail`, at the selected actual row's width. It does **not** branch on that row's `isSequence`, copy a Bool mode, or assert the row must be sequence kind. The actual source dash/implicit-value construction establishes the role.

`SeqSlot` (`:17`–`:29`) retains complete/resume/retain capabilities over this fixed grammar shape. Width is still projected from a real Fin-selected row; nonnegativity avoids interpreting a sentinel column as a usable source width. Current queried owners are actual marks bounded by that width; future covers are explicit and use the same bound. No independent column roster or scanner snapshot is introduced.

`SeqSlot.reindex` (`:31`–`:50`) correctly converts the Fill using actual selected-row equality and width equality, then composes future cover with current mark survival before invoking the original retained owner family. It does not carry stale owners with an unchanged ancestor domain. Row equality is stronger than mere width equality, but it is a safe sufficient input; SeqFill itself intentionally ignores the row kind.

`implicit_sequence_entry` (`:52`–`:62`) is the decisive grammar-context step. It reconstructs **all** sequence entries from the actual first dash, its negative lookahead, the supplied item and arbitrary supplied sequence tail. The result is a `SBlockNode (width+1) .blockOut` in the implicit map's value. The `seqSpaces` identity at that block-out value context is what permits entries at the same mapping width with offset zero. It does not wrongly read the sequence as an ordinary block-in node one column deeper. The actual parsed implicit key and `:` then produce the complete mapping entry.

`implicit_sequence_embed` (`:64`–`:72`) places that whole entry behind all previously completed mapping entries and embeds the resulting map in the original outer grammar slot. The supplied arbitrary sequence tail is kept inside the implicit entry. The nil tail here is an **enclosing mapping tail**, not the sequence tail.

## Owner domains and constructor premises

`implicit_value_indentless` (`:77`–`:99`) receives a genuine original outer ParentSlot, actual map opening/history, parsed key, colon/comments, actual dash/indent/lookahead, current Mono, adjacent selected rows and actual absence of the selected mapping-width mark. It does not receive the desired SeqSlot, owner, bare sequence packet or trace as a premise.

The inclusive query `column ≤ selected width` is paid by `adjacent_value_ancestors`: the actual own-width mark is absent, so every queried surviving mark is a proper ancestor and lies within the original parent's domain. This absence is a real input; the theorem does not invent a width-level owner for an implicit mapping entry. `complete`, `resume` and `retain` all use the same fully embedded source fragment. In the future-retention field, a mark below the original parent is correctly covered below the deeper mapping width before applying the caller's cover.

`SeqSlot.owners` (`:101`–`:106`) requires a separate proof that **all** current marks are within the selected width before exposing all current owners. It does not silently extend a bounded parent family to newly deeper marks. Reindexing likewise requires survival for every queried after-mark; new marks outside the bound may be ignored, but new queried marks need source evidence.

No mapping-kind premise is missing from the sequence constructor: its purpose is precisely to permit a sequence grammar role at an actual mapping row. The enclosing ParentSlot role is still whatever its actual row and source opening justify. This is not a universal conversion of every row/grammar role.

## Actual positive fixture

The fixed source is `?\n  k:\n  - a\n: b\n`, with actual suffix positions for the root question, implicit `k:` entry, same-width dash, sequence item and outer colon. The parsed key, dash lookahead, indentation/comments and scalar grammar are built directly with S constructors.

At actual `prefixAt input 4`, the fixture gets a reached state without a default and pins real selected rows 1/2, widths 0/2, current marks `[0]`, an actual emitted `blockEntry`, cursor at the real sequence slot and successful full scan (`IndentlessSequenceSourceFixture.lean:46`–`:58`). Its `topKind` control at `:53` is specifically an assertion about the selected row 2; the generic constructor does not require that row to be the back row or require any kind. The earlier actual-back-row role control is separate evidence for the same source pattern.

Mono is derived from the actual prefix bundle rather than asserted as a native semantic invariant (`:59`–`:60`). The root ParentSlot and landed inner mapping source are constructed; absence of width-2 marks is read from the actual `[0]` projection. The constructor then gives the real sequence source and a nonempty queried bare sequence packet for mark 0 (`:61`–`:75`). No owner/packet output is assumed.

At actual scalar-`a` state 5, the current row equality, width and mark projection are checked, then SeqSlot is reindexed with real mark survival (`:77`–`:88`). Actual `.blockIn` scalar completion and a nil sequence tail give the current owner 0 (`:89`–`:98`). The proof supplies the real root `: b`, its completed value through the last newline and the actual empty EOF, obtaining `SLYamlStream start eof` (`:100`–`:106`). The original implicit mapping entry and its sequence remain within the same root document; `nodocMapRouteF`/`single` supply the root route, with no fresh-document restart or implicitContinue escape.

The source family and bare packet accept arbitrary sequence tails, but this concrete final application uses the one-item sequence and a nil later tail. The generic grammar proof—not an empirical multi-item sweep—establishes arbitrary-tail preservation. Mark 0 is present, so the exercised owner domain is not empty.

Native cursor/kind/dash/acceptance guards are separately compiled observations, not all transitive dependencies of the final grammar proof. The resulting S grammar is not a claim of event/handle coupling or a universal scanner-to-grammar producer.

## Rule 8 and native boundary

The new semantic distinction is a Prop describing actual sequence syntax, not a saved mode register. Width comes from the current selected real row, and all owner domains come from current marks. Source positions and grammar/continuation obligations are retained; there is no free width, mirrored list or saved ScannerState. As before, actual row selection and source correspondence must be produced in future universal callers rather than inferred from the mere Fin bound.

All five generic profiles independently reproduce **`[propext, Quot.sound]`**, with no native or sorry dependencies. Concrete `barePacket`, `ownersAfterA` and `grammar` use the standard three plus their explicit local reach/row/mark/row-equality observations and existing lexical native sites inherited by derived Mono through `ScanBundle.step`. The implicit key and scalar grammar fragments add no firstEntry/keyValue reader-helper native assumptions. The full printed profiles are preserved in the replay log; no fixture-purity claim is made.

## Fresh independent replay

Compiled the exact core with `-o` into a separate review directory using Lean 4.36. Replayed the axiom file and fixture with that fresh artifact first, followed by the previously fresh unchanged owner/geometry prerequisites. All three processes exited **0**, without errors or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `indentless-sequence-source-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `indentless-sequence-source-review-axioms.log` | `339d24406fff0497561515930e58ec8766152878d75005c7533f457b165aee2a` |
| `indentless-sequence-source-review-fixture.log` | `c3ecc3c77c2bfc5e24a61c4854615b3d22352ddb054dc09bf2d9386d006db2a7` |

## Exact remaining boundary

Warranted: a grammar-certified implicit mapping value can host an indentless sequence at its actual row width independently of row kind, with arbitrary sequence tails preserved; an original outer parent supplies all bounded surviving ancestor capabilities; this actual dash/a/outer-colon fixture reaches full S grammar EOF with owner 0 retained.

**The enclosing mapping context must still be retained separately for later mapping siblings.** SeqSlot captures a sequence completion and its owner continuations; the current embedding closes the enclosing map after the current implicit entry. SeqSlot alone does not expose enough original opening/history/key metadata to reconstruct a later same-width mapping sibling. This is not an arbitrary-map-tail preservation theorem.

Also OPEN: a universal raw `scanBlockEntry`/preprocessing-to-source constructor; production of original parents, parsed keys, openings/history, mark absence and row adjacency for every relevant prefix; direct root and other explicit-value/sequence contexts not covered by this implicit nested constructor; complete ancestor families across later phases; event/handle coupling, full B/BF, every R2 root and the full gap. No existing strict caller is changed, and zero critical obligations are retired. The previous StreamAccum/StreamBridge import-layering constraint still applies before production integration.

No source/repository/index/HEAD edit, broad build, new proof development or agent delegation was performed. Only this requested report, fresh review artifacts and bounded replay logs were written.
