# Independent bounded review — current mapping-source family and preprocessing rows

Snapshot: 2026-12-06T13:43:23Z. The reviewed production worktree remained clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`. The reported prior-group carrier commits were not used as substitutes for the exact local source/artifact checks below.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `PreprocessRows.lean` | `3011ac4ad055c472612cef2c9f5d03b1c729e133725fb419f8918a7f5c81812b` |
| `MappingSources.lean` | `a6366f2744e9d0f7eb6dd947e20c5d901843b37ffa79a9aff99e5fbf415e859b` |
| `MappingSourcesAxioms.lean` | `ab1eb25c27f80a6f4d4767fa77ed03451d062e7fafc01b7e6e357c5087154c9a` |
| `MappingSourcesFixture.lean` | `dbfc9eee5cfe3782c2fc2e8cd60ac447652f17e0fba089d38102ed257178da38` |
| Unchanged prerequisite `QuestionReplacementFixture.lean` | `2fff8f50567cd426b0118174aafbd7b8d51e3eccbb1f32f14f667478aa5e3bf1` |
| Imported prerequisite `QuestionReplacementFixture.olean` | `f57ab4a0bc0b33f0a01620b8baa59f66b2a26ad8f80cc7d23b51cab4063a9a72` |
| Fresh independent `PreprocessRows.olean` | `008456c3476ab797e5d059e37a4236c0b0a2181674089e5e1594b7da644999bc` |
| Fresh independent `MappingSources.olean` | `1ced026e153c88bee32bcf794ffe652602e606286f5c505fea59dc8ffd571623` |

**Verdict: no actionable implementation, index/domain, circularity or source-preservation defect found within the stated component.** The family covers every eligible current row rather than one selected source; actual preprocessing now derives its own surviving-row selection and mark restriction. Same-width question preservation remains correctly limited to no-push transitions, and source birth for newly pushed rows remains open.

## Critical / Important / Minor findings

No actionable code defect found. One important reporting boundary is precise:

**The post-pop fixture preserves the root whole-map source and actual mark 0; it does not by itself prove an `Owner … 0` certificate.** `MapSource.resume/retain` have a strict proper-ancestor domain. Once only the root mapping row of width 0 remains, that row's proper-ancestor domain is empty. The actual root mark 0 is the root row's own mark. Reconstructing its current own-question Owner still requires the separately retained current question/history and grammar completion. `MappingSourcesFixture.allUnwound` plus `actualPop` should therefore be described as family/root-context and mark preservation, not completed own-owner preservation or a new packet payment.

This is a scope distinction in the current result, not a failure of the asserted Lean contracts. The earlier QuestionReplacementFixture separately pays ancestor 0 through EOF; this new post-pop family fixture does not repeat or strengthen that payment.

## Metadata cover direction and exact indices

`RowsFrom after before` (`PreprocessRows.lean:12`–`:13`) states that every actual after row was present at the **same numeric index** with the same complete IndentEntry before. It is an after-to-before restriction, not a claim that every old row survives. It neither maintains a second stack nor stores a row roster. Its Option lookup is a Prop premise/conclusion over actual array fields; the family restriction later extracts a real bounded Fin index from the successful lookup.

`of_eq`, `trans` and `pop` (`:15`–`:28`) have the correct direction. Array.pop can remove a trailing row but cannot reorder surviving rows. Transitivity composes the later surviving lookup through the intermediate stack to the original one. No assumption of unique columns or a one-unit indentation gap is used.

`unwind_rows` (`:30`–`:38`) proves this relation for the actual unwindIndentsLoop by fuel induction, including fuel zero and every succession of actual pops. It needs no Mono, positive-size or lexical hypothesis because the relation only asks about rows that remain present. The lemma does not claim that arbitrary malformed stacks retain a sentinel or any particular old row.

`preprocess_rows` (`:43`–`:70`) follows actual successful preprocessing, including skip-to-content, the real unwind call at its exact fuel, saveSimpleKey and closeStaleExplicitKey. It composes actual indent-preservation equalities and actual pop restriction; it does not assume the desired semantic frame or selected-row equality. The no-unwind/flow branch has exact row preservation, and the unwind branch can remove arbitrarily many deeper rows within the actual loop. Clearing marks does not falsely become row deletion or replacement.

## Family guards and inheritance of source capabilities

`MappingSources` (`MappingSources.lean:13`–`:15`) quantifies over actual current Fin-selected rows with two explicit guards: Int column nonnegative and `isSequence=false`. The nonnegative guard excludes the -1 sentinel before conversion to Nat width, avoiding an accidental width-0 semantic source for a negative sentinel. The mapping-kind guard describes the row family being supplied; it does not identify all sequence grammar roles with sequence-kind rows, and it does not supply the separate SeqSlot needed by an indentless sequence role.

Each witness is the original whole-map MapSource with its complete/resume/retain capabilities. Source `first` positions may differ by row. Current completed MapPrefix history, own-question identity, active syntax and event coupling are intentionally absent. This is an actual quantified component, but its definition alone is not a proof that every scanner state or accepted prefix inhabits it.

`seed` (`:17`–`:32`) reads the actual one-element sentinel stack on both BOM and non-BOM scanSeed branches. The guarded family is empty there. This is a valid vacuous seed for this component; it does not produce the first real source frame or resolve a subsequent row-birth obligation.

`transport` (`:36`–`:44`) reindexes every current row under exact stack equality, transports both guards through equality of the complete row and uses the supplied actual after-to-before mark cover to reindex the chosen MapSource. The global mark-cover premise is stronger than each individual strict proper-ancestor cover, but safe.

`restrict` (`:48`–`:61`) performs the same operation under RowsFrom. An actual after lookup first yields a successful same-index before lookup and its real bound; that bound constructs the old Fin. Full row equality then transfers nonnegativity and mapping kind before the old family is queried. Deleted rows are never queried or regenerated. It preserves the selected old source's full syntax continuation and all applicable current proper-ancestor capabilities, not merely the source existence flag.

`preprocess` (`:63`–`:68`) discharges both former caller chores from actual operational lemmas: preprocess_rows supplies every surviving row, and preprocess_markedCols supplies the current mark-domain restriction. There is no caller row-survival, mark-cover or output-frame premise. The original before family is still a substantive semantic input; the law does not construct missing original contexts.

`flow_step` (`:70`–`:77`) uses full scanNextToken indent and pending-key equality when the **before** state is in flow. Its contract includes the outermost close because after.inFlow is not required. Exact fields preserve all current row guards and domains; it does not add active flow syntax, events or a BF thaw theorem.

## Same-width no-push question law

`scanKey_noPush` (`MappingSources.lean:82`–`:107`) requires an actual successful block scanKey plus current SlotsOk, SentinelBase, Mono and `currentIndent = col`. That equality proves pushMappingIndent does not push, so the after stack has exactly the same actual rows and kinds. For each eligible after row, the old family provides its whole-map source at the same real index.

Mono bounds every selected old row's Int column by the actual last row/currentIndent. SentinelBase supplies the nonempty stack bound used to select the last row; the transferred nonnegative guard and actual Nat scanner column justify conversion to the needed Nat width bound. There is no off-by-one adjacency assumption or invalid reversal through Int.toNat. The resulting selected width is ≤ the actual question column.

The reviewed MapSource.scanKey then derives the actual proper-ancestor mark cover. Its strict query domain excludes the newly written own mark even when a selected width equals the question column. New own marks are not forced into an old proper-ancestor family. Supplying Mono and atTop is meaningful: without them a new question mark could lie below an arbitrary selected deeper source width and would need a new owner argument.

No newly pushed mapping source is assumed or manufactured here. Such a row would not be covered by exact stack equality and needs its own active-parent source constructor. This law cannot bridge the empty seed to arbitrary new map rows by itself.

## Nonempty actual fixture and the genuine pop

The fixture reuses the exact previously reviewed replacement source `?\n  ? a\n  ? b\n  : c\n: d\n` and its actual prefix-3/preprocess/dispatch definitions. It directly constructs original whole-map contexts for both real nonnegative row indices 1/2 at widths 0/2 (`MappingSourcesFixture.lean:7`–`:22`). The root context uses real root syntax; the child context uses a constructed root ParentSlot and actual landed opening with actual prefix-derived Mono.

`allBefore` (`:23`–`:38`) covers the entire actual size-3 stack by exact bounded indices: rows 1 and 2 receive those real contexts, and index 0 is excluded by its checked -1 column. Its supply at indices 1/2 does not rely on ignoring a mapping-kind premise; it constructs each whole-map context directly. This is not a universal assertion hidden behind an empty family domain.

Actual preprocessing transports the whole family without any supplied selected-row equality (`:39`). `allAfter` uses actual question scanKey, actual preprocessed lexical/stack invariants, actual Mono and a checked same-width atTop condition (`:40`–`:46`). The current actual marks `[0,2]` are pinned. This preserves both original contexts across own mark replacement; it does not retain the old own-question certificate.

At actual prefix 7 after c, checked exact row equality and the actual mark restriction from `[0,2]` to `[0]` reindex the whole family (`:48`–`:59`). This is an explicitly observed transport across those intervening content/colon steps, not a newly proved generic preservation law for every such phase.

The actual subsequent preprocessing is read without a default and identified as the root colon (`:60`–`:68`). `allUnwound` applies the generic preprocess family law, **without** a selected-row-survival premise (`:69`). `actualPop` independently checks the genuine size reduction 3→2 and surviving current mark `[0]` (`:70`–`:71`). The child row is removed, while the root whole-map context is selected through the new operational RowsFrom proof. No after frame is assumed natively.

After that pop the family still contains a real root context; the family itself is not empty. Its remaining root proper-ancestor query domain is empty, however, and mark 0 is an own mark. The scope distinction in the findings above is therefore necessary. Neither actualPop nor allUnwound constructs an Owner0 or spends a new ancestor packet.

## Rule 8, circularity and native boundary

All family indices are real current Fin rows or source positions, and source fields are grammar/continuation obligations. The metadata relations quantify over actual indices and fields; no mirrored widths/kinds list, independent mode flag, saved scanner state or optional semantic detector is stored in the family. The operational lemmas use before/after arguments to prove transport, not as an extra persistent invariant snapshot.

The original source-family premise remains explicit. No desired after family, current-entry route, TraceOf or universal B is assumed as input under another name. The fixture supplies original contexts from direct typed grammar and prefix-derived lexical invariants. The new source family contains no event-bearing syntax, so source/event coupling remains separate rather than being silently discarded by a claimed T theorem.

Fresh axiom output contains eleven generic profiles. RowsFrom.of_eq/trans have no axioms; RowsFrom.pop uses propext; unwind_rows and family transport/restrict use propext/Quot.sound; seed, preprocess_rows and family preprocess/flow_step/scanKey_noPush use only the standard three. **No generic native or sorry dependency is introduced.** Concrete profiles use explicit local actual-stack/mark/reach observations and existing lexical native sites of the actual prefix Bundle; they are not advertised as native-free.

## Fresh independent replay

Using Lean 4.36, freshly compiled PreprocessRows and MappingSources with `-o` into the separate `mapping-sources-review-olean` directory, then replayed the axiom file and fixture serially with those fresh cores first. Reused the previously independently checked unchanged owner/map/sequence/frozen prerequisites and the exact imported QuestionReplacementFixture artifact recorded above. All four processes exited **0**, with no errors, warnings or sorryAx.

| Independent log | SHA-256 |
|---|---|
| `mapping-sources-review-rows-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `mapping-sources-review-family-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `mapping-sources-review-axioms.log` | `38015cf79c8c3d05a02063b07f24d141e58695264ce318b086bf16ae1a2606b8` |
| `mapping-sources-review-fixture.log` | `2580cfc964b27c62b449c966b7ec7729e92bb3bc9b70e3af10bf51badd338ea3` |

## Exact remaining boundary

Warranted: actual pop/unwind/preprocessing preserves the identity and same-index provenance of every surviving row; a supplied full current mapping-source family restricts through actual preprocessing without caller row/mark covers, survives actual inside-flow steps including close, and survives successful no-push block question scans under the declared current stack invariants. The finite replacement/pop fixture demonstrates the full family on two real source rows and a real child-row deletion.

OPEN: source birth for newly pushed rows; current history and own-question certificate supply/retention; other block and sequence/property phases, indentless role embeddings and active syntax; event coupling, receipts within a full semantic invariant, complete B/BF, every R2 root and the full gap. No strict production consumer changes and zero obligations retired. Current downstream imports still require the previously identified split/inline work before StreamAccum integration.

No production/source/repository/index/HEAD mutation, broad build, new proof development or agent delegation was performed. Only the requested report, four bounded replay logs and fresh review artifacts were written.
