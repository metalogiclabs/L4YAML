# Independent bounded review — sequence-role mapping prefixes and indentless returns

Snapshot: 2026-12-06T13:10:19Z. Production worktree remained clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e` before and after review.

| Reviewed source | SHA-256 |
|---|---|
| `SequenceMapPrefix.lean` | `ea534699c81774e0f6a9b64a738acf392de865578108d22f7893cc22f1133159` |
| `SequenceMapPrefixAxioms.lean` | `3af74c6d44bf738e9ae7e15979820d899131158ed4493f8b3530031f4533f746` |
| `BareSequenceQuestionFixture.lean` | `c0ff41f269adb516464763b09fea190141e746410b9372c5141c00eb349e5afb` |
| `IndentlessReturnQuestionFixture.lean` | `96933a6d37ebb53600f4521a7fffd5745169191b7ee3867825518eb8efabd89d` |
| `IndentlessReturnControl.lean` | `fd51db8b06dbc75a9cdf12db1115b596f46c9f626d06ac5aafe0444b454e7530` |
| Unchanged prerequisite `IndentlessSequenceSource.lean` | `234b036859d7d45b2b37dc8152a2b03b0f146f37e044fe57abc93ed2315011e1` |
| Fresh independent `SequenceMapPrefix.olean` | `1a9b5b869e57db64c558466820060fd20e02425f5edf3f66da5fc906a03d2105` |

**Verdict: no correctness, circularity, owner-domain, history-loss or source-role defect found within the stated conditional scope.** Both concrete fixtures construct nonempty owner families and consume a proper-ancestor packet at the real outer colon to obtain S grammar through EOF. The source families remain conditional capabilities, with universal source production and production integration open.

## Critical / Important / Minor findings

No actionable defects found in these five generic laws or the two fixed-input constructions. The following scope limits are material and are not discharged by a green replay:

- `SequenceMapPrefix.lean:15` closes the enclosing sequence after the constructed mapping item with a nil **sequence** tail. Arbitrary **current mapping** tails are retained by the packet laws. This is not a theorem exposing arbitrary later enclosing sequence siblings from the returned ParentSlot alone.
- `BareSequenceQuestionFixture.lean:25`–`:33` is a dash-only sequence item inside the value of nested implicit `k:` in a root question mapping. It is not a new universal root-sequence producer.
- `IndentlessReturnQuestionFixture.lean:73`–`:85` keeps the original outer ParentSlot and enclosing map history, rather than recovering the later mapping sibling from a SeqSlot capsule alone. That is the required additional context, not a closure of universal frame supply.

## Grammar role, full entries and arbitrary tails

`MapOpening.seqEmbed` (`SequenceMapPrefix.lean:12`–`:23`) converts an actual compact/landed map opening and a full `SCompactMap` into the fixed `.blockIn` sequence-item shape at the actual parent-row width. It reads no parent kind Bool. Its landed branch uses the proper block-in `nestedBlockMap` and the actual comments/indentation; its compact branch preserves the `parent width + 1 + offset` relationship. The actual mapping row at the indentless sequence width can therefore carry a genuine sequence grammar obligation without being identified with a sequence-kind stack row.

The embedding includes all passed map entries and tails before choosing the nil outer sequence tail. It does not erase the arbitrary map tail supplied to `history.complete`. A larger invariant must keep the original sequence/map origins and history when a future transition returns to enclosing siblings, as the source comment at `:9`–`:11` already states.

`SeqSlot.throughMapPrefixQuestion` (`:25`–`:65`) retains the original sequence completion/resume/retain capabilities, original actual opening and all completed child-map entries. A real child mapping-kind equality permits the child Fill to be read as `.blockOut`; no equivalent assumption is made about the parent row. The own-column case builds the actual explicit question entry and leaves its value and arbitrary mapping tail in the CPS continuation. The older-column case forwards the entire embedded source fragment to the original SeqSlot. In both cases, the supplied original continuation is an intentional semantic frame premise, not the desired output ParentSlot/Owner/packet assumed under another name.

`SeqSlot.throughMapPrefixValue` (`:67`–`:93`) additionally retains the real question, completed key, indentation and colon. It embeds the whole explicit entry around any future supplied value completion. The absence of the child-width mark is explicit at `:72`; it is needed for the inclusive ParentSlot query domain, and prevents manufacturing an own-column value owner after that mark was consumed. It is not omitted or inferred merely from a role name.

The proper-ancestor packet laws (`:95`–`:120`) expose the strict consumer shape directly. They quantify over every current marked column strictly below the child width, the complete current mapping entry (or key/colon plus a future value), and an arbitrary later mapping tail. `history.complete entry tail` occurs before embedding and resuming; past entries, the full current entry and the exact caller-supplied tail remain ordered. These strict packets do not need a child-kind or child-mark-absence premise: they already receive typed `.blockOut` map-entry/value syntax, and their domain excludes the own column.

## Current owner domains, geometry and Rule 8

All queried widths remain projections of actual `sc.indents[level]` at real Fin-selected rows. Ancestor domains come from actual current `markedCols sc`; there is no independent width list, copied grammar-mode Bool or saved state. Source positions and typed syntax/continuation obligations supply the other indices.

The question constructor separates equality with the child width from strict ancestry (`:45`–`:51`, `:55`–`:65`). Proper ancestors are paid by actual Mono plus adjacent actual rows, not by an assumed column difference of one. The value constructor uses the inclusive geometry law with the explicit consumed mark. Every future cover is restricted through `parent width < child width`; the original current/future mark cover is composed before reusing its retained owner family. No new queried lower mark is silently admitted.

As with the reviewed OwnerSource interface, a Fin bound alone is not a universal source-row selector. Future operational producers must establish the selected row, grammar role, original continuation/history and mark relationships for their actual transitions. This group does not claim that arbitrary raw scanner transitions satisfy those semantic premises.

## Actual bare-item fixture and packet payment

`BareSequenceQuestionFixture` fixes:

```yaml
?
  k:
  -
    ? h
    : i
: b
```

At actual reached prefix 6, the fixture pins real selected widths 0/2/4, child mapping kind, marks `[0,4]`, cursor at the real `h` grammar endpoint and full scanner acceptance (`BareSequenceQuestionFixture.lean:53`–`:68`). `seqRowKind` is a separate checked observation that row 2 is mapping kind, consistent with the role counterexample; the generic sequence construction does not depend on that Bool. Mono is derived from the actual prefix Bundle, not assumed as a native global invariant.

The root question slot, real first map opening, actual implicit `k:` plus dash/lookahead and the landed width-4 child-map opening construct `seqSource` and `questionSlot` (`:69`–`:83`). Actual marks make `allOwnersAtH` contain owners 0 and 4, so this use is not vacuous. The child MapPrefix is nil in this fixture; generic nonempty history preservation follows from the supplied MapPrefix and its existing completion law, not from a nonempty-history experiment here.

At actual reached prefix 8, marks are `[0]`, the real parent sequence-role row survives by equality, and the scalar-i cursor is checked. `seqSource.reindex` is supplied the actual mark-survival proof; no stale width-4 owner is carried into the new current family (`:94`–`:129`). The value source and actual scalar completion retain owner 0.

The direct `grammar` proof pays the surviving owner at the real outer `: b`. Separately, `valuePaid0` (`:137`–`:142`) invokes the new `SeqSlot.map_value_ancestors` at actual mark 0 with the actual proper inequality `0 < 4`, completed `h : i` entry and its mapping tail. `grammarViaPacket` (`:143`–`:144`) actually consumes that resulting `ExplValueLine` with the real width-0 indentation, colon and b-value, then closes through EOF. The packet is not merely declared and left unused.

## Actual indentless return and retained history

`IndentlessReturnQuestionFixture` fixes:

```yaml
?
  k:
  - a
  ? h
  : i
: b
```

Here `previous` is the full real implicit `k:` entry, including the same-width dash, typed `.blockIn` a-item and its sequence tail (`IndentlessReturnQuestionFixture.lean:78`–`:81`). `MapPrefix.push` retains that entire completed entry and actual width-2 indentation before the returned question (`:82`–`:83`). The original root ParentSlot and real enclosing map opening then produce the new question slot with this nonempty history (`:73`–`:85`). This concretely uses the separately retained enclosing mapping context which the prior SeqSlot-only interface could not expose.

At actual prefix 7, selected rows have widths 0/2, marks `[0,2]` and the real h-cursor; at actual prefix 9, marks are `[0]` and the cursor is the real i endpoint (`:59`–`:72`, `:96`–`:107`). Reindexing restricts the original root parent using actual row equality and current mark survival, then reuses the full historical implicit sequence entry under the equal actual child width (`:108`–`:123`). Owner families before/after payment are nonempty and include exactly the tested current marks.

Its `valuePaid0` (`:140`–`:145`) uses the previously reviewed ordinary `map_value_ancestors` with this nonempty retained history, actual mark 0, and `0 < 2`. `grammarViaPacket` (`:146`–`:147`) spends that packet at the real width-0 colon and b-value through EOF. It does not bypass the proper-ancestor packet by using the independent `grammar` proof.

Both sources stay within the original bare document rooted at the constructed root question. The new laws introduce no stream-continuation constructor, marker-free restart or implicitContinue arm. A generic supplied original continuation can of course depend on whatever broader grammar route its caller has established; this group does not certify all possible original continuations. The concrete root route is the already reviewed `root_question` construction.

## Scanner coupling, controls and axiom boundary

The fixture states use successful actual `prefixAt` results via `.get reached`, with no default state. Their cursor/kind/acceptance observations compile separately; not every such guard is a transitive dependency of the final grammar proof. The typed S syntax is constructed for the same fixed source and positions. This establishes a concrete source grammar plus actual scanner snapshots; it is not a universal next-token-to-source-frame producer, and it does not assert T-event/anchor/tag coupling.

The independently run native control checks both exact source strings (`IndentlessReturnControl.lean:13`–`:23`). It requires full scan success and exact `Some` mark arrays at both sampled prefixes, failing if a prefix is absent or marks differ. Replay output reproduced:

| Fixed source case | After key | After value | Full scan |
|---|---|---|---|
| Returned width-2 mapping question after `- a` | `[0,2]` | `[0]` | accepted |
| Width-4 mapping question inside dash-only item | `[0,4]` | `[0]` | accepted |

These are two fixed accepted controls, not exhaustive transition coverage. Their executable does not itself assert token kinds or cursor positions; those source-position checks are separately proved by the fixture lemmas. Actual accepted controls therefore support the intended geometry without strengthening their declared finite scope.

All five generic axiom profiles freshly reproduce **`[propext, Quot.sound]`**, with no native or sorry dependencies. Concrete source/owner/EOF proofs use the standard three plus explicit local reach/row/width/mark/equality observations and existing lexical native sites inherited through actual-prefix Mono from ScanBundle. `grammarViaPacket` does not acquire the native child-kind premise used by the broader ParentSlot value proof; the strict packet law does not require that kind premise. Neither packet payment imports an assumed owner/packet/final TraceOf as input. Full printed profiles are retained in the two fixture logs.

## Fresh independent replay and evidence

Using Lean 4.36, compiled the exact core with `-o` into the separate `sequence-map-prefix-review-olean` directory. Replayed the axiom file, both fixtures and the executable control serially, with that fresh artifact first and the earlier fresh unchanged prerequisite artifacts before the campaign directory on LEAN_PATH. All five processes exited **0**. Logs contain no errors, warnings or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `sequence-map-prefix-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `sequence-map-prefix-review-axioms.log` | `6c5d837d66551f318349a0573d92c5b4bbdebe0d14972c258a69faf5fdee7c10` |
| `sequence-map-prefix-review-bare-fixture.log` | `09a548a1c9274910c3030d0cc67e0f384b075f0d77c82eb885a74374c3f6d496` |
| `sequence-map-prefix-review-return-fixture.log` | `7f1b2352edded5cd256f9c21af490c536df59f58f65b22e8cc5c7eb1edb4dee2` |
| `sequence-map-prefix-review-control.log` | `7c5aa10b4f0f58ee6999a5ec38dbb27851aaef202fce244359ccaf5013c1495f` |

## Exact remaining boundary

Warranted within the supplied contracts: a sequence-role original source can host a real child mapping question/value and preserve all supplied child map history and arbitrary current mapping tails; every applicable current marked proper ancestor receives the full strict continuation packet. A same-width mapping sibling after a completed indentless sequence can be reconstructed when the original enclosing map parent/opening/history is separately retained. Both fixed sources reach complete S grammar via actual outer-colon packet payments.

OPEN: universal production/retention of those original semantic frames and histories for all accepted prefixes; arbitrary later enclosing sequence/map sibling transitions from the leaf capability alone; root/other explicit-value and flow/frozen/property cases; event coupling and full ancestor-family evolution; universal B/BF, every R2 root and the full gap. No existing strict production consumer is changed and **zero obligations are retired**.

The private import chain still runs through OwnerSource to StreamBridge and then StreamAccum. Production integration into strict StreamAccum consumers must split or inline the S declarations/proofs before those consumers; importing these current downstream modules back into StreamAccum would create a cycle.

Declined as outside this bounded review: new invariant/proof development, broad builds/censuses, changing production callers, proving universal detector/source coverage, and claiming the full scanner-to-trace theorem. Only the requested report, independent replay logs and fresh review artifacts were written; no source/repository/index/HEAD mutation or agent delegation was performed.

## Follow-up — event-bearing sequence route and actual question runtime

Additional bounded group inspected and freshly replayed on the same clean production HEAD. The runtime fixture gained operational receipt transport during inspection; the independently compiled and reviewed final snapshot is the `ebe615…` source below, including those receipt declarations. No result is attributed to the earlier intermediate runtime snapshot.

| Additional reviewed source/artifact | SHA-256 |
|---|---|
| `SequenceTracePrefix.lean` | `3471a388e699236aa031efdc49e49f1e14532102b311e5f57a5cb26de23aa8e1` |
| `SequenceTracePrefixAxioms.lean` | `8b45b95929292833b3afc5599229d9c6ad5aa107ba2b6b3e690101e6e2aaa788` |
| `SequenceTraceRuntimeFixture.lean` | `ebe615bced599967e29bb5d7e6357be5c04a4c48b38c638a08e2871c9ec20712` |
| Unchanged previously reviewed `TracePrefix.lean` | `44944901b8ad2d7f4113332f13e1bd5d22b9c6b3cbb05aab544939dfdf59ef6a` |
| Fresh independent `SequenceTracePrefix.olean` | `65c22d66ad2ed8af3a98cbc5237cfa75860659c4db6e0382f7249a693f70547d` |
| Fresh independent prerequisite `BareSequenceQuestionFixture.olean` | `528d5eb8c4f750837d4649dac72483b4a9bdd2880cacf95612540415d93464bd` |

**Additional verdict: no actionable defect found in the conditional event-bearing bridge or this concrete runtime fixture.** This adds actual dispatcher use and co-inhabitation at prefix 5, not a finished TraceOf or an inductively supplied universal B frame.

### Source and event preservation

`TSeqFill` (`SequenceTracePrefix.lean:13`–`:16`) retains a typed `.blockIn` item and arbitrary typed sequence tail at the selected actual row width, with the exact event equation `events = before ++ after`. It does not identify grammar role with row kind.

`MapOpening.traceEmbed` (`:18`–`:27`) preserves all events and actual source endpoints when embedding the complete child map into a typed indented node; its arbitrary grammar context parameter is the existing syntax constructor's parameter, not an asserted scanner mode. `traceSeqEmbed` (`:29`–`:33`) places that complete event-bearing item into a sequence fill with nil outer sequence tail. As in the S-side helper, arbitrary child-map contents/events are preserved, while later enclosing sequence siblings require their separate retained context.

`implicit_sequence_trace_entry` (`:35`–`:47`) keeps the actual implicit key, colon, comments, indent, dash/lookahead, item and arbitrary sequence tail. It reconstructs the same indentless block-out mapping-value context as the S law. Its event result is exactly key events followed by item events followed by sequence-tail events; no entry/tag/anchor metadata is discarded or commuted. Actual spans are linked by the grammar's typed source endpoints. The current runtime fixture has empty key events, so this generic ordering result is not a new nonempty-event runtime stress control.

`sequence_question_step_from_history` (`:53`–`:74`) receives the original full event-bearing sequence context and completed child-map history. It derives the current-map route through `opening.traceSeqEmbed` and calls the previously reviewed `question_step_from_history`, which calls actual `StreamBridge.TPendingNode.question_step`. The exact coupling `closed ++ openEvents = prior ++ past` is retained. It does not assume the desired current-entry route, output pending node, TDepth0 or final TraceOf. Supplying the original semantic context/history remains an explicit caller obligation; this theorem does not produce them for arbitrary accepted prefixes.

The generic `sc`/Fin row selection describes the source context's projected width and is not constrained by this theorem alone to equal `before` or `after`. This is a safe general grammar/dispatcher composition law, not evidence of universal current-row selection. The fixture explicitly instantiates those source indices with `after`. A future invariant must keep its actual current-state alignment and must not store an unrelated old ScannerState merely to obtain a width projection.

### Exact runtime path and co-inhabitation

The runtime fixture uses the same dash-only source from the S fixture. Actual prefix 4 is read without a default; actual preprocessing yields the reached question and prepared cursor `q` (`SequenceTraceRuntimeFixture.lean:38`–`:60`). `prefix_corr` proves scanner/source correspondence from the real seed by induction over actual successful next-token steps (`:14`–`:25`), and preprocessing transports that correspondence before the native cursor observation identifies its position. Correspondence is not introduced as a new axiom.

Actual question dispatch gives `after`. The native full-step equality checks **full** `scanNextToken before = .ok (some after)`, not just the isolated question arm. `afterAt` then proves that this exact dispatcher result is actual prefix 5 (`:61`–`:69`). The output selected widths 2/4, parent mapping-kind observation and marks `[0,4]` are actual projections (`:70`–`:78`).

`seqRoute` (`:84`–`:102`) is a constructed original root-question / implicit `k:` / indentless dash context. Given any typed sequence completion and its events, direct T constructors rebuild the implicit entry, enclosing mapping and original root question, ending in a single bare document. No current child question route is supplied as an input; it follows later from the map opening/history. No implicitContinue/restart constructor is used.

`actualState` (`:104`–`:108`) pairs a genuinely constructed empty prefix stream with an explicit native equality for `TokenEvents.goOut prepared.tokens`. The existing runtime question producer proves the silent key/mapping tokens preserve that coupling. Thus the event-state premise is coupled to actual scanner tokens, rather than assumed to match a desired final trace. In this fixed example the prefix events and map history are empty. The generic law permits nonempty histories/events, but this fixture does not test such metadata dynamically.

`producer` (`:114`–`:119`) applies the actual question bridge to that original context, real opening, nil history and exact coupling. `combined` (`:128`–`:131`) places the resulting TDepth0 and S ParentSlot at the **same actual prefix-5 state**.

There is an important provenance limit to the S half of `combined`: `sourceSlot` (`:121`–`:127`) reindexes the already fully constructed S question slot from the scalar-h fixture at actual prefix 6 back to prefix 5, using checked selected-row equality and current mark cover. That is valid for this interface, whose grammar/source obligation does not read the current cursor, and introduces no assumed output. It demonstrates concrete co-inhabitation, not a forward step theorem constructing the S ParentSlot from an earlier B/source frame. That forward universal production obligation remains open.

`prefix_receipt` (`:27`–`:36`) reuses the accepted scan's existing success premise to seed RunReceipt and transports it over actual prefix steps. `combinedReceipt` (`:133`–`:136`) adds that separate operational suffix receipt at the same prefix-5 state, conditional on the exact existing scanner-success antecedent. It adds no semantic source assumptions to that antecedent and does not prove a missing frame family from the receipt alone.

### Additional axiom/replay boundary

Fresh profiles confirm the three syntax laws use only `[propext, Quot.sound]`. The runtime bridge uses the standard three plus exactly the two previously existing `dispatchBlockKey_full_prod` native sites. The concrete producer additionally uses its explicit local prefix/preprocess/cursor/dispatch/floor/event observations. `combined` also inherits the S fixture's actual-prefix Mono/lexical native sites and the row-equality observation used by sourceSlot. `prefix_receipt` has standard-three axioms only; `combinedReceipt` adds no native sites beyond the combined fixture. Full profiles are preserved in the log.

Compiled the new core with a fresh review `-o`, replayed its axiom file, exported the exact freshly reviewed BareSequenceQuestionFixture to the review directory, then replayed the latest runtime fixture using those fresh artifacts. All four additional processes exited **0**, with no errors, warnings or `sorryAx`.

| Additional independent log | SHA-256 |
|---|---|
| `sequence-map-prefix-review-trace-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `sequence-map-prefix-review-trace-axioms.log` | `1af426d3d7d2e30622a46ddbfddfe8f55c447f97e7cfb3f2ca4c2b8b94e34502` |
| `sequence-map-prefix-review-bare-fixture-export.log` | `09a548a1c9274910c3030d0cc67e0f384b075f0d77c82eb885a74374c3f6d496` |
| `sequence-map-prefix-review-trace-fixture.log` | `2cb01a5ae47c4d91fbd3bbed0615192dc7aff80c2ecfdabb680c79ad82e52444` |

The preserved `sequence-trace-runtime-initial-failure.log` and `sequence-trace-runtime-namespace-failure.log` are earlier elaboration failures, not the reviewed final replay. No finished TraceOf, universal B/BF, R2 retirement or gap closure follows from this conditional runtime case. All prior import-layering and universal source-supply boundaries above remain in force; zero obligations retired.
