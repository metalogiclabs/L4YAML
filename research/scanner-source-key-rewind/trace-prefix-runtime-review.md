# Independent bounded review — reached producer and operational receipt

Snapshot: 2026-12-06T10:52:48Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source | SHA-256 |
|---|---|
| `TracePrefixRuntimeFixture.lean` (current receipt extension) | `1e60cdbb8797c30a3a8f5a3140f197a7c01ff2c6e0e323fef3d1d4687137c711` |
| Earlier producer-only runtime snapshot | `d44a04bdafde7d7b0ae1c585492fb51e5d2e903d7060a32adda53eec9b33e085` |
| `TracePrefix.lean` | `44944901b8ad2d7f4113332f13e1bd5d22b9c6b3cbb05aab544939dfdf59ef6a` |
| `TracePrefixFixture.lean` | `cff3cfca460c11a9cdbf61257b5956e5fcfae63f437cb002f4515f67ed54e6dd` |
| `RunReceipt.lean` | `e3b1d92f11e5d76aa53ac000a6611b1a852657aad1c01a87f925675b6e3e6628` |
| `RunReceiptAdversarial.lean` | `43f918b4700d6fd4c07275a834c46d6d4ca580a630bc06d6144cefe6085a999f` |

**Verdict: no correctness, circular route/trace assumption, reachability mismatch or closure overclaim found.** The fixture now instantiates the actual history-fed question producer at a reached full scanner step. The later receipt extension correctly transports the existing scan-success premise as a separate operational claim. It does not derive the semantic frame from that receipt.

## Critical / Important / Minor findings

None found in the bounded implementation. The finite negative control's fuel-bound limitation is recorded below as a scope boundary, not as a defect in the generic receipt laws.

## Actual full-step reachability

`stateAt` starts from the current production `StreamBridge.scanSeed input`, including its existing BOM handling, then follows actual `scanNextToken` calls. Its helper lemmas convert successful optional results to exact `.ok (some ...)` equations; they do not choose arbitrary states or use default fallbacks.

The step-5 state exists by the explicit native `reached` check and is obtained with `Option.get`. Preprocessing succeeds and supplies the actual pair with character `?`; `prepEq` is derived from that result. The `prepared` state is therefore an actual preprocessing output, not a hypothetical landing.

`stateAt_corr` is proved by induction using the production seed correspondence and `scanNextToken_corr`. The UTF-8-aware `afterBytes` function is justified on byte-sized character prefixes by `afterPrefix`; `cursor_eq` uses the real `ScannerSurfCorr.input_prefix` certificate and column equality. The native check locating the prepared cursor at `secondQ` is then transported into genuine `ScannerSurfCorr prepared secondQ` using the existing preprocessing correspondence theorem. No arbitrary byte-boundary assumption is introduced.

The actual prepared-state block dispatcher supplies `after`. Crucially, `fullStepSome` separately checks that **the entire `scanNextToken before` returns that same complete state**; `fullStep` converts this to the exact scanner equation. `after_at` then proves `stateAt 6 = some after`. This closes the distinction between an isolated dispatcher call and the actual full scanner path, including preprocessing and any dispatcher-state reset.

The geometry is the second root `?` in `? &a g\n: w\n? !t h\n: *a\n`: step 5 has completed the earlier `w`; preprocessing reaches `secondQ`; full step 6 scans that actual question. The producer's literal and successor correspondence refer to that same source span.

## Original route, metadata and produced trace state

`actualState` constructs exactly the production `TSLYamlStream` fields: a valid empty closed prefix at `start` and the **actual prepared tokens'** event/handle pair `([defineAnchor "a"], [])`. The open anchor event is not discarded by choosing the closed boundary at start. `TSLYamlStream` is a closed stream plus precisely this `goOut` equation (`DocBridge.lean:781`–`:784`); it does not assert that the unfinished open mapping already has a complete derivation.

That mapping origin is supplied constructively. Imported `originalMap` embeds any actual complete map at the actual bare root through `TLYamlStream.single`. Imported `history` retains the original earlier anchored key/value entry through `secondQ`. Their event coupling is definitionally `[] ++ [defineAnchor "a"] = [] ++ [defineAnchor "a"]`. The concrete `producer` (`TracePrefixRuntimeFixture.lean:115`–`:119`) uses these components through `question_step_from_history` and the real `TPendingNode.question_step`.

No desired `TraceOf`, already-finished whole-input trace, current-entry route premise, `ScanTraceGap`, or B/BF hypothesis is assumed to justify this application. Its printed dependencies contain neither the fixture's final `scannerEvents` equality nor its full-input `trace` theorem. The source continuation and history were constructed independently. No `implicitContinue`, fresh-document restart or unconnected source position is introduced.

The output floor is an explicit check of the actual output state. `NextIsSep` follows from the existing question-dispatch lemma and actual no-flow/peek/dispatch facts. The returned existential slot is tied to the actual question literal and successor correspondence.

`reached_depth0` (`:121`–`:123`) packages these producer outputs with the full-step reachability equation into exactly **`TDepth0`**. Its false directive flag is legitimate. It does not claim the larger `Depth0` conjunction, which has additional S-side/bundle components, nor a preserved B frame or a complete gap. This resolves the previous review's missing concrete runtime instantiation for this fixed source and step only.

## Receipt extension

`RunReceipt` is exactly `∃ fuel, scanLoop sc fuel = .ok tokens` (`RunReceipt.lean:10`–`:11`). All three new laws are correct:

- `seed` (`:13`–`:15`) reuses `scan input = .ok tokens` at the exact unchanged `(input.utf8ByteSize + 1) * 4` seed budget. The BOM-aware production seed agrees definitionally. There is no extra acceptance assumption or fuel increase.
- `step` (`:17`–`:23`) rules out zero fuel and directly inverts the successor `scanLoop` equation under the actual successful next-step equation. It preserves the same final token array and existentially carries the smaller remaining fuel.
- `no_next_error` (`:25`–`:29`) contradicts an immediate scanner error by unfolding the successful receipt, again handling zero and successor fuel. It states immediate-error exclusion, not a semantic trace or past-reachability theorem.

The new `stateAt_receipt` (`TracePrefixRuntimeFixture.lean:125`–`:134`) inducts over actual `stateAt` reachability, seeding with the same accepted scan and applying the step law to the genuine transition from `stateAt_succ`. It works for any such n/state of this fixed input; it does not rely on the concrete native step-5/step-6 controls. `reached_depth0_receipt` (`:136`–`:139`) simply combines the already constructed concrete `TDepth0` with that operational suffix receipt, conditional on the original scan-success antecedent. There is no circular use of a trace or semantic owner to obtain scan success.

This receipt adds no new moving fuel parameter, open-time scanner snapshot or mirrored frame list. It is a Prop obligation about the current state with a fixed final output parameter. That is consistent with the previously reviewed domain architecture. The whole B/BF representation and its semantic frame indices still need their own Rule 8/coverage proofs.

The optional finite receipt control independently replays all five sample acceptances and observed prefixes n=0..6, plus the reached in-flow prefix of `-\n[a]: b\n` whose later scan is refused. Its missing states are intentionally ignored under “observed” prefixes. The negative check is failure at the tested budget, not by itself a kernel proof that **every** fuel fails or that no receipt exists. The generic immediate-error law, together with actual reached transitions to a refusal when proved, provides the logical exclusion route; this finite control is not substituted for it.

## Native axiom boundary

The concrete producer has the standard three axioms, nine local native sites (`reached`, `prepFound`, `prepChar`, `prepCursor`, `peek`, `noflow`, `blockFound`, `floor`, `events`), and the two existing `dispatchBlockKey_full_prod` native literal-discrimination sites. `reached_depth0` adds the explicit local `fullStepSome` site. These are visible fixed-run field, event, reachability and full-state-equality checks, not a pure-kernel scanner-execution claim.

The three generic receipt laws and `stateAt_receipt` use only `[propext, Classical.choice, Quot.sound]`, with no native or `sorryAx` dependency. `reached_depth0_receipt` retains exactly the concrete `reached_depth0` profile; the receipt adds no new native trust. The underlying event-history grammar laws and root continuation retain their separately reviewed pure standard-axiom profiles.

## Independent replay

All checks used Lean 4.36 with `/tmp/r2-producer-campaign` appended to `LEAN_PATH`, serially, without a broad build. Every process exited **0**; the logs contain no error or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `trace-prefix-runtime-review.log` (initial producer-only snapshot) | `bf6fe56ff79d4206d818575b25ab5b71cde7636b186101817d9d750293b87d96` |
| `run-receipt-review-core.log` | Empty clean compile |
| `run-receipt-review-axioms.log` | `e33f2e5c3a00abf8a7cb695d818e32965ed395e8632e23e151b1a1e2bdd7515a` |
| `trace-prefix-runtime-receipt-review.log` (current extended fixture) | `0bce0410682696e5ef7bb5e011253732acbb08b597995463a571fcfb2aa120be` |
| `run-receipt-review-adversarial.log` | `b86839c37fd43b939fa80dd97cdbe4ee62bc83044f69f91b66789ab5ac11d4d0` |

The unchanged producer was checked both before and after the receipt extension. The current replay covers all four printed fixture profiles and the three generic receipt-law profiles.

## Exact remaining boundary

Warranted: this actual reached sixth scanner state has a history-derived pending-node trace state retaining the earlier anchor event; its isolated dispatch result equals the actual full step; successful remaining scans seed/transport/exclude immediate errors as proved; and the concrete state has that operational receipt whenever the same full scan succeeds.

Still open: constructing and preserving the semantic source-frame family for every applicable accepted prefix; coupling its event indices/handles at arbitrary transitions; preserving all ancestor families through other contexts; B/BF production; every R2 root; and all five gap fields/full universal event trace. The operational receipt laws are now proved, while the combined receipt-plus-semantic-frame domain remains CANDIDATE. A receipt alone still does not supply semantic frames.

No repository/source/index/HEAD mutation, broad build, proof development or agent delegation was performed. Only this requested report and the bounded independent replay logs were written.

---

## Refusal-witness follow-up — 2026-12-06T10:56:39Z

The earlier one-budget negative-control limitation is now resolved **for the concrete refused prefix** by an actual bounded refusal witness plus a universal exclusion theorem. The old finite-budget observations remain valid history; the new conclusion is stronger for this stated reason, not because a larger scanner fuel was tried.

| Current source | SHA-256 |
|---|---|
| `RunReceipt.lean` | `08da10896c4c5d7f40c194b48b616559c883b05db627a30260d5791145008e48` |
| `RunReceiptAxioms.lean` | `c7e199b7c0426e34239bd2be551fbccff6e95ab0277d52b46566c7aa1c4ac061` |
| `RunReceiptRefusalFixture.lean` | `d36e9e12a73763ad1f673cc3916ef162b82df7a5e096aafc11301f6e5c41404e` |
| `TracePrefixRuntimeFixture.lean` (unchanged; not rerun in this pass) | `1e60cdbb8797c30a3a8f5a3140f197a7c01ff2c6e0e323fef3d1d4687137c711` |

No correctness or scope defect found in the new laws/fixture.

`refusesWithin` (`RunReceipt.lean:33`–`:38`) inspects the actual `scanNextToken` function. It reports true only on an observed `.error`; an actual successful successor recurses with one fewer observation, and `.ok none` terminates the query as false. The observation bound is not an alternative `scanLoop` fuel or a new grammar/state carrier.

`RunReceipt.no_refusal` (`:40`–`:51`) correctly inducts over this observation bound. The immediate-error branch contradicts the already proved `no_next_error`; the successor branch transports the same final-token receipt using `receipt.step`, then applies the induction hypothesis. It does not assume grammar acceptance, a semantic frame, a trace or an already proved absence of later errors. It proves a necessary condition of a successful receipt for every observation bound; it does not claim the converse. In particular, the query does not replace `scanLoop`'s terminal validation checks, and false at one bound does not establish acceptance.

The fixture starts with actual input `-\n[a]: b\n`, proves the actual step-2 prefix exists, and obtains that state with `Option.get`, not a default (`RunReceiptRefusalFixture.lean:7`–`:9`). A separately compiled native guard checks that this prefix is already in flow (`:10`). `actualRefusal` checks an actual scanner refusal within ten next-token observations (`:11`). This is a finite observed refusal path, rather than absence of success at one fuel.

`no_receipt` (`:15`–`:19`) then rules out **every** final token array and **every existential successful-loop fuel**: any proposed `RunReceipt tokens state` would force `refusesWithin 10 state = false`, contradicting the concrete true witness. The bound ten limits only the finite witness used in the contradiction; the excluded receipt's fuel is unbounded. The statement does not pin the exact refusal kind/location or the smallest refusal bound, and no stronger such diagnostic is claimed here.

I independently replayed only the changed receipt core, its axiom listing and the new refusal fixture, serially. All exited **0**, with no errors or `sorryAx`:

| Independent log | SHA-256 |
|---|---|
| `run-receipt-refusal-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `run-receipt-refusal-review-axioms.log` | `5da23e47ecb28bc1f90758edde4580d4cdc9f7c2d73a3a0edd1a5a76f56f25db` |
| `run-receipt-refusal-review-fixture.log` | `32965f5150e0b5a3a96fc37d52150f7871e4527e50d62d426ad550a5eb75517c` |

The four generic receipt laws use only `[propext, Classical.choice, Quot.sound]`. The concrete `no_receipt` adds exactly the visible `actualRefusal` and `reached` native sites. Its separately checked in-flow guard is not needed by the generic contradiction and is not silently part of its dependency profile.

Warranted improvement: this real later-refused reached flow prefix cannot inhabit any successful-run receipt, for any output or fuel. This now formally distinguishes that negative raw prefix from the proposed accepted-run domain. It still does not construct or preserve semantic source frames, prove accepted-run owner coverage, produce B/BF, close an R2 root, or construct a gap. Those previously stated residuals remain OPEN.

Production HEAD remained `488b334a67c0737c86e72f0b011035efbcd6a42e`, with a clean worktree. This pass wrote only its three independent replay logs and this appended note; no source/repository edit or broad build was performed.
