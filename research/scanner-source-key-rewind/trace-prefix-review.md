# Independent bounded review — event-indexed mapping history

Snapshot: 2026-12-06T10:11:08Z. Main worktree clean at `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed file | SHA-256 |
|---|---|
| `TracePrefix.lean` | `de411b72e73cfec558538c9a5f970d2a86b369ef02025d74fbb0f75eec9e253b` |
| `TracePrefixFixture.lean` | `d89f8ac40b3ae0634d4bed12841964f07768e21738e67a1402a47d15e096575b` |
| `TracePrefixAdversarial.lean` | `8726ef954273d750adc6c35438b9a157fc2a7d19cb6ae09334d61de0cb0137e4` |

Verdict: **no correctness, metadata-loss, commutation, source-span or circularity defect found in the six generic lemmas or the root fixture**. The generic component preserves exact ordered event lists; the concrete grammar proof through EOF is independent of native scanner computation. Actual scanner coupling is supplied by one explicit fixed-input native event equality, not by an assumed trace.

## Critical

None found.

## Important

None found in the reviewed implementation. Universal source-frame construction and scanner coupling remain outside its statement, as described below.

## Minor

1. **The native perturbation control should distinguish an event change from scanner refusal, and label its actual mutation precisely.** `TracePrefixAdversarial.lean:18`–`:19` use `events variant != some expected`; this also passes if the mutated source stops scanning and returns `none`. They do not pin successful scans and specific changed event lists for the two variants. Also, `erased` at `:10` removes the `&a` property while retaining the previous `g`/`w` mapping entry; the output label at `:21` calls it “erasing-prior-entry.” This is a valid metadata-loss perturbation, but is not literal deletion of the entire earlier entry. Pin variant scanner success/actual event lists if the intended claim is ordered trace mutation, and name the anchor-property removal accurately. This is a test/reporting qualification, not a counterexample to the kernel lemmas.

## Event and source preservation

`TMapPrefix` (`TracePrefix.lean:11`–`:12`) uses the existing `TStar (TSeq (TBlockMapEntry width) (Lift (SIndent width)))`. Every historical step therefore carries an actual complete grammar entry, its actual following indentation, and its exact event list. In the current definitions, `Lift` requires `ev = []`, `TSeq` emits its left list followed by its right list, and `TStar.cons` preserves that order (`TraceOf/Leaves.lean:40`–`:57`). No new history datatype or unordered metadata collection is introduced.

- `prependMapEntry` (`:14`–`:20`) reconstructs the previous entry followed by the entire existing compact map. It uses only associativity of append; it neither swaps the previous/current entries nor discards the existing tail.
- `TMapPrefix.complete` (`:22`–`:32`) folds the entire historical prefix in front of the arbitrary current entry and arbitrary mapping tail. The event conclusion is exactly `past ++ live ++ rest`. The lifted indentation's event list is explicitly eliminated as empty; this does not erase entry metadata.
- `TMapPrefix.push` (`:34`–`:43`) appends the completed current entry at the end of the original prefix. Its event index is `past ++ live`, in source order. The nil and nonempty cases retain the same exact source endpoints.
- `TMapPrefix.compact` (`:45`–`:51`) embeds the complete history/current/tail at the original compact indentation and correct width `parent+1+offset`. It carries the entire event list unchanged.
- `compactMap_to_blockNode` (`:53`–`:61`) handles both equal and deeper root widths by the genuine arithmetic identity `base+(width-base)=width`. The existing `StreamBridge.mapEntries_of_tail` preserves first-entry events followed by the complete tail (`StreamBridge.lean:1430`–`:1436`). The new outer collection has no properties, as witnessed by `.none`; the supplied comments and indentation cover its actual source span. Existing entry events are not treated as absent properties.
- `TMapPrefix.landed` (`:63`–`:68`) respects the `TBlockIndented.node` index shift: its node base is `parent+1`, and `fits : parent+1 ≤ width` supplies exactly the helper's bound. Actual comments, indentation and all event indices are retained.

No proof invokes list commutativity, filtering, `tokenEvents` replacement, an empty-history assumption, or a finished-stream route. The generic statements handle arbitrary finite prefix length and arbitrary historical/current/tail event lists. Their use of empty lists is restricted to genuinely silent lifted syntax or absent optional properties.

## Fixed source fixture

The root input is definitionally `? &a g\n: w\n? !t h\n: *a\n`, with source positions built from its actual suffixes (`TracePrefixFixture.lean:9`–`:30`). The first anchor starts at column 2 and ends at column 4; `g` then occupies column 5 through 6. The second primary tag similarly spans columns 2 through 4; `h` occupies columns 5 through 6. The alias spans columns 2 through 4, ending immediately before the final newline. The explicit one-character whitespace and newline grammar moves these positions to the actual colons/next entry/EOF.

`anchorSyntax`, `tagSyntax` and `aliasSyntax` include lexical boundary checks against the actual following space or newline (`:44`–`:60`). Their event leaf equations are kernel `decide` proofs over those spans, not native assumptions. The primary tag `!t` correctly contributes handle-use event `.useTag "!"`, not the full tag text as a handle.

The previous entry carries nonempty event history `[defineAnchor "a"]` (`:80`–`:85`). The current entry retains its key tag before its value alias, `[useTag "!", useAlias "a"]` (`:82`–`:83`). `history.complete` constructs their ordered full body (`:86`–`:87`). Thus the historical entry is materially observable: its anchor definition is not present merely as an unused proof or an empty event prefix.

`stream` (`:91`–`:93`) is a `TLYamlStream.single` containing one actual bare document. It uses neither `implicitContinue`, `suffixContinue`, an unconnected source position, nor a fresh-document restart to dispose of the historical entry. It derives the complete actual source through `eof = ⟨[],0⟩`.

The expected three-event list contains no invented `beginDocument`. This matches the current grammar: `TLBareDocument.mk` preserves its node events, while `TLExplicitDocument.withContent` adds `beginDocument` only with actual `SCDirectivesEnd` syntax (`TraceOf/Document.lean:34`–`:48`). The preserved `trace-prefix-invented-bare-boundary-failure.log` records the earlier wrong expectation; the corrected control is consistent with both the grammar and scanner.

## Actual scanner coupling and proof boundary

`accepted` and `scannerEvents` (`TracePrefixFixture.lean:95`–`:96`) are separate fixed-input native checks. `scannerEvents` asserts a successful result with exactly the expected events; its `some expected` conclusion prevents the actual trace theorem from being rescued by an absent scan result. `trace` (`:97`–`:105`) takes the actual `scan input = .ok tokens`, derives the event equality by substituting that result into `scannerEvents`, then uses the independent full grammar derivation. It does not assume `TraceOf` or call the desired universal scan-trace theorem.

The imported current `StreamBridge` does contain the conditional trace-fold skeleton, but these new proofs use its grammar-only `mapEntries_of_tail`; they do not invoke an unpaid `ScanTraceGap`, old `R2Retained`, or the final trace claim to justify their premises. No circularity was found.

The pure `stream` proof has only `[propext, Quot.sound]`. The actual fixed-input `trace` adds the standard `Classical.choice` dependency and exactly `scannerEvents._native.native_decide.ax_1_1`. The separately compiled `accepted` guard is not silently promoted into a pure kernel scanner-coupling proof.

The deep-3 native control verifies that its original nested input scans and parses, and its actual event list is the same ordered anchor/tag/alias list. Its perturbations distinguish the expected original result under their current predicates, subject to the Minor qualification above. That runtime control does **not** build a deep-3 event-indexed source-frame family or exercise every compact/landed integration in a scanner fold. The formal root fixture uses prefix push/complete and the block-node conversion; the other generic lemmas have their universal kernel proofs but no claimed universal scanner producer.

## Independent replay

Ran the four bounded files serially with `/tmp/lean-4.36.0-linux/bin` and `LEAN_PATH` extended only with `/tmp/r2-producer-campaign`. All processes exited **0**; no errors or `sorryAx` appeared.

| Check/log | SHA-256 |
|---|---|
| `trace-prefix-review-core.log` (empty clean compile) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `trace-prefix-review-axioms.log` | `2b365c2c719e473854313cfd6d930d29405d2bb2e3f6c6e318e4c2c8a9f53fa8` |
| `trace-prefix-review-fixture.log` | `77d40ca9e5ce19566e52e361811d08a8ee18673b027d2edc38dcb62a7e1795cb` |
| `trace-prefix-review-adversarial.log` | `219e6e42cec4469aa76ff08d4579f1a175613ed224eae4f841cd2451b84c820a` |

Profiles independently reproduced: `prependMapEntry`, `TMapPrefix.complete`, `.push` and `.compact` use `[propext]`; `compactMap_to_blockNode` and `.landed` use `[propext, Quot.sound]`; the fixture profiles are exactly those described above.

## Remaining residual

Warranted here: exact ordered event preservation for arbitrary grammar-certified mapping history; a concrete full source grammar trace whose historical entry defines the anchor later used by the alias; and a fixed-input scanner-event coupling with one explicit native equality.

Still open: retaining this event-indexed parent/history family in B/BF for every applicable accepted scanner path, coupling `past/live/rest` to the actual scanner event/handle projections, preserving all ancestor families through the other transitions and source contexts, constructing the five actual gap fields, and proving the universal event-indexed scan trace. This component alone does not construct B/BF or g, retire R2, or discharge its root obligations. The accepted-run receipt domain remains CANDIDATE, and a receipt alone still does not supply semantic frames.

No source, repository, index or HEAD edits, broad builds, or agent delegation were performed. Only this review and its bounded replay logs were written.

---

## Final follow-up — 2026-12-06T10:27:54Z

This section reviews the new real question-step bridge and resolves the earlier Minor control finding. The previous reviewed sources, failure observations and hashes above are preserved as history.

| Current source | SHA-256 |
|---|---|
| `TracePrefix.lean` | `44944901b8ad2d7f4113332f13e1bd5d22b9c6b3cbb05aab544939dfdf59ef6a` |
| `TracePrefixFixture.lean` | `cff3cfca460c11a9cdbf61257b5956e5fcfae63f437cb002f4515f67ed54e6dd` |
| `TracePrefixAdversarial.lean` | `1218ae70df783bb552485d81af0409242a0d06063ab99e17ade38ab9762044c6` |

### Findings

No Critical, Important or new Minor defect found. The earlier Minor native-control issue is resolved in this snapshot. The bridge is a sound conditional application of the existing producer; universal production of its original context, history and coupling premises remains open.

### New producer bridge

`question_step_from_history` (`TracePrefix.lean:73`–`:93`) calls the actual `StreamBridge.TPendingNode.question_step`, whose current-entry route premise is at `StreamBridge.lean:1093`–`:1094`. The new helper does **not** ask the caller for that current-entry route again. It derives it from:

1. The original whole-map continuation at the original `first` source position (`TracePrefix.lean:79`–`:80`).
2. The actual event-indexed historical entries through the current question position (`:81`).
3. The exact scanner/grammar event-prefix equality `closed ++ openEvents = prior ++ past` (`:82`).

For any supplied current entry, `history.complete entry nil` reconstructs the entire original map prefix followed by that entry (`:92`). The original continuation then yields `prior ++ past ++ events`; the coupling equality and append associativity put this into the producer's required `closed ++ openEvents ++ events` form (`:90`–`:93`). There is no lost historical event, commutation, fabricated metadata, or reliance on append cancellation. The nil mapping tail is appropriate to this producer's current-entry route; the six underlying grammar laws still accept and preserve arbitrary tails.

The new `original` premise is a whole-map continuation, so semantic origin production has not disappeared. It is a reusable earlier context rather than the desired current-entry conclusion, and the bridge composes it noncircularly with actual history. Its production for every relevant state is still a proof obligation. An arbitrary caller-provided original continuation might itself use a broad inherited stream route; this helper does not independently certify every possible origin's language restriction.

The existing `question_step` reads the real dispatch to obtain the actual `?` literal and successor correspondence (`StreamBridge.lean:1099`–`:1101`), and proves that `blockMappingStart`/`key` are silent in the actual token/event pair (`:1102`–`:1118`). It returns the preserved trace stream and a genuine pending key node (`:1119`–`:1122`). Thus the new helper's conclusion is tied to the supplied actual scanner dispatch, not only an abstract grammar closure.

Its domain remains explicit: a `TSLYamlStream` with empty pending handles, scanner/source correspondence at the question, actual peek and dispatch, the retained original map/history/coupling, successor indentation floor, and `NextIsSep`. It does not derive preprocessing, these operational side conditions, a remaining-run receipt, or B/BF. It returns the existing question producer's components, not all of `TDepth0`, a new total source frame, or a `ScanTraceGap` field.

No `implicitContinue` or fresh-document escape is introduced. The concrete fixture's `originalMap` (`TracePrefixFixture.lean:92`–`:97`) is fully constructed at the actual bare root using `compactMap_to_blockNode`, `TLBareDocument`, and `TLYamlStream.single`. The source span starts at the actual first entry; every supplied whole-map completion remains in that same document. `stream` now uses that actual original continuation (`:98`). The fixture does not yet instantiate `question_step_from_history` with a concrete reached `TSLYamlStream`, dispatch state, coupling, floor and separator proof; that future runtime instantiation should not be conflated with the kernel-checked generic bridge.

### Axiom and scanner-coupling boundary

The original six grammar lemmas retain their previous profiles: four use only `propext`, and the block-node/landed helpers use `propext` plus `Quot.sound`.

The new runtime bridge uses the standard three axioms plus exactly two **existing** native sites from `L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod`: its `_native.native_decide.ax_1_2` and `_native.native_decide.ax_1_3` sites. Source inspection at `StreamAccum.lean:21716`–`:21717` identifies the existing native literal checks distinguishing `?` from `-` and `:`. The bridge adds no authored axiom or new native equality. This profile is consequently different from the six pure grammar laws and is reported separately.

The updated fixture's `stream` remains `[propext, Quot.sound]`; its fixed-input actual `trace` still adds only the one explicit `scannerEvents` native equality beyond standard foundations. Its new `parsed` control separately checks actual parser success. Neither that control nor the generic runtime bridge is used to smuggle a trace assumption into `stream`.

### Resolved perturbation controls and retained negative lineage

The new deep-3 source keeps the earlier `&a` definition fixed, then contains two subsequent entries: `? !u h : z` and `? !t k : *a` on their actual separate source lines (`TracePrefixAdversarial.lean:9`). `erased` deletes the entire later `!u` entry (`:10`), and `reversed` exchanges the two later entries while leaving the anchor before its alias (`:11`). These are genuine whole-entry deletion/order perturbations.

The checks now require exact `some` event arrays (`:17`–`:19`), so scanner refusal cannot satisfy them. Deletion yields `[defineAnchor "a", useTag "!", useAlias "a"]`; reversal yields `[defineAnchor "a", useTag "!", useAlias "a", useTag "!"]`. The original has `[defineAnchor "a", useTag "!", useTag "!", useAlias "a"]`. The alias's position makes this order check observable even though the two primary tags use the same handle. The original scanner/parser acceptance guard also passes. Variant parser success is not asserted; the promised successful scanner event comparisons are asserted exactly.

The earlier anchor-erasure/order variants are retained in `TracePrefixAdversarialRefuted.lean`, with the strengthened successful-trace expectations failing in `trace-prefix-invalid-alias-controls-failure.log`. They must remain recorded as rejected perturbations, not be presented as accepted alternate event traces. The requester identified their actual refusal as `undefinedAlias`; this follow-up did not rerun those unchanged rejected inputs. The earlier invented bare-document boundary failure is also preserved. These retained failures constrain interpretation of the current positive controls rather than weakening the now-correct controls.

### Independent bounded replay

Replayed only the changed core, its axiom listing, fixture, and current native control, serially. All exited **0**. The fresh source hashes still match the snapshot above. No error or `sorryAx` appeared.

| New replay log | SHA-256 |
|---|---|
| `trace-prefix-review-final-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `trace-prefix-review-final-axioms.log` | `522b8b0ae895c8ee202098100f5c1de6034fd0005afe2bc024a1736b2f656887` |
| `trace-prefix-review-final-fixture.log` | `77d40ca9e5ce19566e52e361811d08a8ee18673b027d2edc38dcb62a7e1795cb` |
| `trace-prefix-review-final-adversarial.log` | `cac934e7965db373fd3c3fe1e4fca1cee16536efa94c42d92d7d9442ce0d2689` |

The core build's earlier namespace-resolution failure remains in the old logs; it is superseded by this clean replay and the current `StreamBridge.TPendingNode.question_step` call. Old and new logs are not interchangeable snapshots.

### Remaining boundary

The new warranted consequence is an actual question-producer application **conditional on a retained original map continuation, exact grammar history and exact event-prefix coupling**. It removes that producer's separate current-entry route premise by deriving it from those earlier components. It does not universally construct those components, preserve the entire source-frame family through all transitions, or prove accepted-run coverage. A concrete reached runtime invocation of the bridge also remains to be supplied beyond the root continuation fixture.

Universal B/BF, every R2 root obligation and the full gap remain OPEN. The receipt-domain design remains CANDIDATE; an operational receipt alone still cannot provide the semantic frames or their event alignment.

Main HEAD/worktree remained unchanged. No broad build or source edit was performed; this pass wrote only the new replay logs and this appended review section.
