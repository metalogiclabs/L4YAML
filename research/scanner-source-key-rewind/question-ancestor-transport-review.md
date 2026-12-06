# Independent bounded follow-up — actual question ancestor transport

Snapshot: 2026-12-06T13:18:08Z. Production worktree clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `QuestionAncestorTransport.lean` | `a2c0245b2a26af0d191172f30225bd2ea229f1704e848a341a95629227d07ba2` |
| `QuestionAncestorTransportAxioms.lean` | `869e3d04024ef30c48de2d143eb1b0fd78304987d98e10af9b2ff472c3b5e1db` |
| Revised `SequenceTraceRuntimeFixture.lean` | `c779c0f036f582f296641b18cab16746377daef26436cf5a1ef5a4e025b69778` |
| Unchanged `SequenceTracePrefix.lean` | `3471a388e699236aa031efdc49e49f1e14532102b311e5f57a5cb26de23aa8e1` |
| Unchanged `IndentlessSequenceSource.lean` | `234b036859d7d45b2b37dc8152a2b03b0f146f37e044fe57abc93ed2315011e1` |
| Unchanged `BareSequenceQuestionFixture.lean` | `c0ff41f269adb516464763b09fea190141e746410b9372c5141c00eb349e5afb` |
| Fresh independent `QuestionAncestorTransport.olean` | `2c6daa3c22d156635668cc26b59bfb904f8412c1871db35525447fa1c4f58aa1` |

**Verdict: no actionable correctness, circularity, source-role or mark-domain defect found.** The revised fixture resolves the prior bounded runtime provenance limitation: its S source is now constructed at the prepared pre-question state and transported forward through the real question scanKey. No later scalar-h questionSlot is used as the source of that construction.

## Critical / Important / Minor findings

No actionable defects found in this snapshot. Three exact scope restrictions matter:

- `QuestionAncestorTransport.lean:29`–`:30` proves an **after-to-before domain cover**: every surviving after-mark below the question column was already a before-mark. It is not a claim that every old lower mark has been individually transported to the after state. The stated direction is exactly what ParentSlot/SeqSlot reindex needs.
- Both transport interfaces require `width before oldLevel < before.col` (`:45`, `:65`). They transport a proper-ancestor source frame, not a source at the newly written question's own column. Construction of the new own-column frame remains a separate source-opening operation.
- The revised runtime source context is explicitly constructed for this one fixed source. Generic source-context supply across every accepted prefix remains open; the local forward transport does not establish universal B/BF.

## Existing-row preservation and actual mark cover

`scanKey_existing_row` (`QuestionAncestorTransport.lean:10`–`:20`) reads the production `scanKey_indents` equality, whose only indent-stack change is the actual `pushMappingIndent` at the question column. In its push branch, every old bounded index remains below the appended element; in its no-push branch the whole array is unchanged. The result preserves the complete actual row, including its column and kind, at every pre-existing index. It does not assert pending-key-array equality or preservation of a top mark's original line.

This row law needs only actual successful block `scanKey` and the old array bound. It needs neither Mono nor positive-row/base assumptions, because those facts are not needed to establish that append does not replace an old row. It does not manufacture a new Fin bound: callers still supply a bounded after-row with the same numeric index.

`scanKey_ancestor_survival` (`:24`–`:36`) applies the production `RegisterWitness.scanKey_markedCols` to the actual before marked-column projection. That existing operational law receives the required preprocessed SlotsOk, SentinelBase and `currentIndent ≤ col` hypotheses, and covers the output projection by the question's actual column plus the old marked projection. The new lemma rules out the question's own new column by the caller's strict inequality. The Nat-cast/toNat simplification is legitimate because scanner `col` is Nat; no reflection from truncated negative Int columns is used.

Consequently an arbitrary new own mark is not silently treated as an inherited proper ancestor. The law makes no claim for a mark equal to the question column and does not require a guessed mirror list of all ancestor widths.

## Parent and sequence-role transport contracts

`ParentSlot.scanKey` (`:38`–`:56`) and `SeqSlot.scanKey` (`:58`–`:76`) derive actual selected-row equality from the existing-row law and same numeric index. That equality gives actual width equality; a current queried mark bounded by the after selected width is therefore strictly below the question column by the explicit proper-ancestor premise. The operational domain-cover law then discharges the mark-survival argument to the previously reviewed reindex law.

There is no caller mark-cover premise hidden under a changed name. The caller provides actual scanKey success and its lexical/stack conditions, source-frame existence, current selected indices and the strict proper-width relation. All complete/resume/retain capabilities, including their future cover obligations, are transported by the actual row/mark restriction already proved by reindex. No source entry/tail is rebuilt or discarded by this transport.

The SeqSlot variant does not read a parent kind Bool to decide its grammar role. It preserves the original typed sequence obligation at that actual row. The ParentSlot variant preserves the entire actual row equality, so its existing Fill mode is preserved exactly. Neither makes the rejected universal identification of a sequence-entry grammar role with stack-row kind.

Rule 8 remains satisfied within this use: indices are bounded actual array positions, widths and mark domains are current projections, and the retained source positions/continuations are semantic obligations. The output frame is indexed by `after`, with no saved before ScannerState field. The theorem's before/after arguments express an actual transition; they are not an extra stored invariant snapshot.

## Revised concrete S construction is forward

The runtime source is still:

```yaml
?
  k:
  -
    ? h
    : i
: b
```

The unchanged operational path reads actual prefix 4, preprocesses to its reached question state `prepared`, invokes actual question dispatch, checks the full next-token equality and proves the result is actual prefix 5 (`SequenceTraceRuntimeFixture.lean:39`–`:70`). The source positions, event-bearing original route and real dispatcher producer are unchanged from the prior reviewed runtime snapshot.

The revised `sourceSlot` (`:122`–`:149`) now works as follows:

1. At the **prepared before state**, actual rows 1/2 have widths 0/2 and the current marks are `[0]` (`:123`–`:128`). The real original root ParentSlot, landed implicit-map opening, typed `k:` grammar, actual dash/lookahead and empty preceding map history construct `SeqSlot start seqSlot prepared parent` (`:131`–`:141`). No ParentSlot/Owner/packet for the new question is assumed.
2. The actual prefix Bundle at `beforeAt` supplies lexical invariants. Actual preprocessing transports Mono, SlotsOk and SentinelBase (`:129`–`:130`, `:142`–`:143`). These are genuine scanner invariants from the actual seed/steps, not the desired semantic B invariant or a native assertion of its existence. The concrete top bound and proper width `2 < question col 4` are local native observations (`:144`–`:145`).
3. Actual dispatcher inversion gives the real successful `scanKey prepared = .ok after`. `SeqSlot.scanKey` forwards the prepared sequence source to the same actual row 2 in `after`, deriving row equality and current lower-mark cover generically (`:146`–`:147`). There is no native row-equality or mark-cover input at this handoff.
4. The real child map opening at width 4, checked child mapping kind, actual after-prefix Mono, adjacent actual rows, nil preceding child history and actual question token construct the new child ParentSlot (`:148`–`:149`). This is the separate own-question constructor required after preserving the proper-ancestor source frame.

The mark-0 domain is nonempty before transport, and the actual after projection is `[0,4]`. The original width-2 source receives only its applicable proper-ancestor domain; the new question constructor handles the own width-4 branch separately. It does not try to force the new mark 4 into the transported width-2 family.

The runtime still imports BareSequenceQuestionFixture for static source positions and direct syntax helpers such as `parsed`, indentation/comments and lookahead. Its revised sourceSlot does **not** call `BareSequenceQuestionFixture.questionSlot`, access that fixture's scalar-h reached state, or reindex from that later state's source frame. The current `combined` axiom profile no longer contains the prior BareSequenceQuestionFixture reach/mark/row/width/native-kind dependency chain. This is both a source-level and fresh dependency-profile confirmation of the change.

`combined` (`:150`–`:153`) therefore genuinely co-inhabits the real prefix-5 state with the actual question producer's TDepth0 and an S ParentSlot produced by this local forward path. It is still a concrete construction, not a universal block-transition field or an entire inductive B family.

## Event, language and receipt boundaries

The event-bearing `seqRoute`, actual prepared token-event equality and real question producer are unchanged (`:85`–`:120`). They retain the constructed root-question/implicit-value/indentless-sequence source and call the existing runtime question bridge. No current-entry route, TDepth0, final TraceOf or desired output source frame is an input assumption. The original root route uses a single bare document; no new implicitContinue or marker-free restart is introduced.

The new transport laws do not change events, grammar history or tails at all; they transport an existing semantic capability under a proved actual row/domain restriction. They do not supply missing event coupling for arbitrary source frames. This concrete runtime prefix still has empty prior/history events, as recorded in the previous review.

`prefix_receipt` remains a standard-three operational induction from the exact existing scanner-success antecedent and actual prefix steps (`:28`–`:37`). `combinedReceipt` (`:155`–`:158`) conjoins that receipt with the concrete T/S state. It does not infer a semantic source context from a receipt alone or add a new assumption to the accepted-scan-to-trace target.

## Fresh replay and axiom evidence

Compiled only the changed core with Lean 4.36 and `-o` into the independent `question-ancestor-transport-review-olean` directory, then replayed its axiom file and the revised runtime fixture serially. LEAN_PATH placed that fresh core before the previously independently compiled, unchanged SequenceTracePrefix, SequenceMapPrefix, BareSequenceQuestionFixture and indentless/owner/geometry artifacts, followed by the campaign directory. All three processes exited **0**. No errors, warnings or `sorryAx` occurred.

All four generic profiles freshly reproduce **`[propext, Classical.choice, Quot.sound]`**, with no native dependencies. The runtime producer retains its existing explicit local observations and exactly the two old dispatchBlockKey_full_prod native sites. The revised concrete combined source adds its local actual prepared row/width/mark/kind/top/proper observations and inherits the lexical native sites of the actual-prefix Bundle; it is not advertised as a native-free fixture. The generic transport itself adds no native site. `prefix_receipt` remains standard-three only, and combinedReceipt adds no native dependencies beyond combined.

| Independent log | SHA-256 |
|---|---|
| `question-ancestor-transport-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `question-ancestor-transport-review-axioms.log` | `206e7165615bf572bfdc78c50be98681e3f4cf55287f918f820330c63d68091b` |
| `question-ancestor-transport-review-runtime.log` | `959a4510d31149e5d92adb3230f1f60bff333b9cb256d1cba841bcee4b8004f8` |

## Lineage and remaining boundary

The previous `sequence-map-prefix-review.md` describes runtime SHA `ebe615bced599967e29bb5d7e6357be5c04a4c48b38c638a08e2871c9ec20712`. Its statement that sourceSlot reindexed the later scalar-h fixture was accurate for that snapshot. The present SHA `c779c0f036f582f296641b18cab16746377daef26436cf5a1ef5a4e025b69778` supersedes that specific provenance limitation; the earlier report and evidence remain historical rather than being rewritten to describe the new code.

Warranted: all pre-existing actual indent rows survive successful block scanKey; its surviving current proper-ancestor marks come from the actual prior projection; an already supplied proper-ancestor ParentSlot/SeqSlot can be transported without a caller mark-cover assumption; the fixed runtime fixture constructs its prepared sequence source directly and forwards it to the actual reached question state.

Still OPEN: universal production and retention of original source contexts/history for every relevant accepted prefix; same-width/own-column and other grammar phases beyond this proper-ancestor transport; complete ancestor families, later enclosing siblings, flow/frozen/property cases, event coupling across the full run, universal B/BF, every R2 root and the full gap. No existing strict production caller consumes these laws; zero obligations retired. The downstream StreamBridge import chain still requires splitting or inlining before strict StreamAccum integration.

No source/repository/index/HEAD mutation, broad build, new proof development or agent delegation was performed. Only the requested report, three independent logs and a fresh review artifact were written.
