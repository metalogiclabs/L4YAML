# Independent bounded review — bare root question source bootstrap

Snapshot: 2026-12-06T14:13:31Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `RootQuestionMappingSources.lean` | `c6be9d1fa9633fe5ee7132122fb78feb1514538c5ef967d3855e11b05a49eebb` |
| `RootQuestionMappingSourcesAxioms.lean` | `9a509703cb1a1c89c2a3e6471ba9172514aeae770729aabdf9581ad4a34f2982` |
| `RootQuestionMappingSourcesFixture.lean` | `24b92890df475adf6a89b8bdaac8fb69791bf9e041ef43f185c03825bce39377` |
| Fresh independent core artifact | `dc215293553d9796fbc3e7124aeec1ee28a8b65accd4529a20260095007162e1` |

**Verdict: no actionable correctness, root-prefix, sentinel/mark-domain, circularity or actual-dispatch defect found.** The constructor bootstraps a genuine first bare-root mapping without a nonnegative parent source. The two-space indented fixture verifies full next-token identity and actually spends the newly created own-width-2 source through EOF.

## Critical / Important / Minor findings

No actionable defects found within the declared scope. Two boundaries remain explicit:

- The core consumes a real bare-document prefix/indentation proof and actual root-phase stack fields; it does not derive those syntax/phase facts universally from raw scanner success.
- Its marked-column argument proves every after mark is at the newly created root width. The concrete `[2]` observation additionally proves that mark exists; the generic output does not itself assert an exact markedCols array equality.

The result is a specific bare-root source constructor, not directive/explicit-document root coverage, a universal root-phase invariant or a completed TraceOf.

## Root source semantics and sentinel exclusion

`root_question_sources` (`RootQuestionMappingSources.lean:13`–`:24`) receives exactly the actual singleton sentinel indents and singleton none pendingKeys fields, actual cursor correspondence/peek/block question dispatch, and typed source prefix/indentation at column-zero `land`. It does not receive a ParentSlot, new MapSource, Owner, desired after family or current-entry route.

The source prefix is `GStar SLDocumentPrefix start land`. In the current grammar SLDocumentPrefix is comments or BOM-plus-comments, not an arbitrary earlier document, directive list or document-start marker. The real SIndent from that landing reaches the actual question named by ScannerSurfCorr. These inputs are substantive source evidence and constrain the first bare-root route; sentinel fields alone would not establish that route for every scanner state.

The implementation derives SentinelBase, Mono and SlotsOk directly from the exact actual stack/pending fields (`:25`–`:33`). Its currentIndent is -1, so a Nat scanner column always gives a strict real push (`:34`–`:38`). No sentinel is converted to Nat 0 and treated as an owner. The old MappingSources family is empty because its only row has negative Int column (`:55`–`:60`).

The new actual row is read at real after Fin index 1 and proved equal to `{column := before.col, isSequence := false}` (`:39`–`:46`). This yields its width from the actual Nat scanner column and its mapping kind from production metadata; neither is an independent mode/width field. The actual size increase partitions every after row into the old sentinel or the unique new root row (`:61`–`:67`).

Initial markedCols is genuinely empty because pendingKeys is `[none]`. The production scanKey marked-column cover then bounds every after mark to the actual question column (`:47`–`:50`). That makes any strict ancestor of the new root impossible, correctly discharging MapSource.root's proper-ancestor domain. It does not invent an owner at physical column 0 when the root is indented.

The constructed source (`:51`–`:54`) retains the complete map and arbitrary supplied mapping tail behind the real prefix/indentation. MapSource.root calls the existing nodocMapRouteF, which explicitly constructs `SLYamlStream.single` with the first bare document. It uses no implicitContinue or marker-free restart. A generic caller must still connect the correct original stream start and bare prefix to the actual root phase; directive/explicit-document contexts require their separate routes as the source comment says.

Actual dispatch provides the real `?` literal, key slot and after correspondence (`:68`). MapSource.question then uses that literal, actual new mapping kind and nil first-entry history to construct the own-question ParentSlot. Nil history is appropriate for this new first map entry. No desired output frame is hidden in the root-phase field or syntax assumptions.

## Actual indented fixture and corrected dispatch identity

The fixed source is:

```yaml
  ? a
  : b
```

Its root question and colon are at width 2, not width 0. `start` is the real input start at column 0; actual two-space SIndent reaches the question (`RootQuestionMappingSourcesFixture.lean:11`–`:24`). This is a useful nonzero root-width test of the guard/mark contract.

The fixture starts at the actual scanSeed, reads successful actual preprocessing without a default and transports scanner/source correspondence through that preprocessing (`:25`–`:39`). It then applies the **exact** production allowDirectives/documentEverStarted update to obtain dispatchState (`:40`–`:42`). The existing correspondence update lemma preserves source position through precisely those flag writes.

The question dispatch result is read from that dispatchState. A separate native full-step equality verifies `scanNextToken seed = .ok (some after)`, and afterAt identifies the same result as actual prefix 1 (`:48`–`:57`). This is full-state equality, not merely the same cursor, token kind or isolated arm success.

Actual root-phase fields, column 2, new-row width/kind and mark array `[2]` are checked (`:43`–`:47`, `:58`–`:62`). `producer` uses those inputs plus actual dispatch correspondence and direct source indentation/prefix syntax to invoke the new root factory (`:63`–`:67`). No output source family is asserted natively.

The preserved `root-question-mapping-sources-dispatch-state-failure.log` (SHA `80e4f51b7c91c0f778c69519b261ed245d77bce997230e6a3511763650eb4dbe`) explicitly rejects the earlier direct-prepared-dispatch full-state identity. That failed run also had an unsolved true 2≤2 payment bound; neither failure is a successful proof reading. The current dispatchState matches the actual production update, and the current full-step and bound proofs independently compile cleanly.

## T/S co-inhabitation and genuine own-mark payment

The fixture constructs an actual empty T stream prefix and checks exact TokenEvents.goOut equality for dispatchState.tokens (`:69`–`:72`). Its T route is built from the same real indented root map using `TLYamlStream.single` and a bare document (`:73`–`:80`). There is no invented beginDocument event or assumed finished T trace.

`traceProducer` calls actual StreamBridge.TPendingNode.question_step and constructs TDepth0 from its returned state, pending node and correspondence (`:84`–`:87`). `combined` pairs that with the root factory output at the same fixed after state. The separately compiled afterAt/fullStep lemmas establish actual prefix-1 identity; those reachability facts are not themselves part of combined's statement or transitive axiom profile.

`createdSlotPays` (`:99`–`:106`) destructs **the newly created ParentSlot from producer**, identifies its slot from the actual question literal and supplies a directly constructed a-key Fill. It queries source.resume at actual current mark 2 with exact bound 2≤2. Thus the informative own-column branch is genuinely reached; the application is not vacuous through an empty ancestor domain.

That packet is then spent at the real width-2 colon and typed b-value through the true EOF. The proof does not use an older completed grammar or assumed later Owner/packet. The generic root continuation permits arbitrary mapping tails; this concrete payment uses its fixed one-entry source. Scan and TokenParser acceptance both independently compile as true (`:107`). This does not promote the S EOF grammar plus TDepth0 prefix to a completed TraceOf.

## Axioms and fresh independent replay

Using Lean 4.36, freshly compiled only the new core with `-o` into `root-question-mapping-sources-review-olean`, then replayed the new axiom file and fixture serially against that fresh artifact and the previously reviewed unchanged prerequisites. All three processes exited **0**, with no errors, warnings or sorryAx.

The generic profile is exactly the standard three plus the **two existing dispatchBlockKey_full_prod native sites**. No new generic native site is introduced. Concrete producer/combined/createdSlotPays profiles add their explicit local reach, preprocessing/cursor/dispatch, actual field and event/floor observations. No native site asserts the desired source, packet or completed grammar; full profiles are retained in the replay log.

| Independent log | SHA-256 |
|---|---|
| `root-question-mapping-sources-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `root-question-mapping-sources-review-axioms.log` | `5be6d3edc6e4d243769fe7d4364b45fdb67368d1a987af459c37ddf9eb3f6029` |
| `root-question-mapping-sources-review-fixture.log` | `af33cc282cc8f7b0b862d9ff184d7eb62a36fcd5e48932389f7bb36d376346d9` |

Rule 8 indices remain actual current Fin rows/column projections, source positions and grammar obligations. The exact sentinel/pending arrays are actual root-phase field assumptions, not saved mirror state stored in the output. No source/repository/index/HEAD mutation, broad build, new proof development or agent delegation was performed; only the requested report, three replay logs and a fresh review artifact were written.

## Exact remaining boundary

Warranted: actual sentinel-only bare-root question dispatch, supplied real bare prefix/indentation and actual correspondence bootstrap a new whole-map source, its own-question ParentSlot and the whole mapping family without a nonnegative parent source. The nonzero-width actual fixture matches full scanner dispatch, co-inhabits TDepth0 and genuinely pays its new own mark through S grammar EOF.

OPEN: universal production of the correct root-phase source prefix/metadata, directive/explicit-document and other root forms, implicit-colon and all other block/sequence/property/frozen phases, current histories and full active ancestor-family/event evolution, universal B/BF, every R2 root and the full gap. No strict production consumer is changed; zero obligations retired. The existing downstream-import split/inline boundary before StreamAccum integration remains unchanged.
