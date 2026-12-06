# Independent bounded review — actual-row geometry and proper-ancestor packets

Snapshot: 2026-12-06T12:00:36Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source | SHA-256 |
|---|---|
| `OwnerRowGeometry.lean` | `df0427d50546b581cd9736f5c42ac19c98eba959f2f032bc01633c6e72e51bdc` |
| `OwnerRowGeometryAxioms.lean` | `e12c58d1c456c053d62629f336fc5b1be6b8fb5419677a5e8373682c860912b2` |
| `OwnerRowGeometryFixture.lean` | `b951e4837f6f1986445763c8a7b6c44a98a48a531682cbb4d68a2eeb4cc96b55` |
| `OwnerContinuation.lean` | `74245b5c4254bc8068505f5b662a24395237e017ca324617d5ba742ef33822e8` |
| `OwnerContinuationAxioms.lean` | `5c14b6e23d592bd2bc3bc8ec3ca9e7458c7a0841a011ebba9d3a3d05e964bd4e` |
| `OwnerContinuationFixture.lean` | `ddbb0f1a69c27cc5f9a257b03be8c13169fa8664d4a3cca37e29bacb951f048c` |

**Verdict: no correctness, Nat-conversion, missing-bound, history/tail-loss or circularity defect found in the bounded laws/fixtures.** The geometry pays the formerly caller-supplied ancestry bound for adjacent actual rows under actual scanner monotonicity. The continuation laws then produce the exact proper-ancestor entry/value packets from an existing source parent/opening/history. They do not produce that source frame universally, and no strict production caller is changed or obligation retired here.

## Findings

No Critical, Important or Minor code defects found within the private experiment. The production import-order issue below is an explicit integration constraint, not a failing private build.

## Geometry, bounds and Nat conversion

`marked_row` (`OwnerRowGeometry.lean:8`–`:20`) reads the current `markedCols_mem` witness, then converts its actual `indentColumns` lookup into an actual in-bounds indent-row lookup. The resulting `Fin sc.indents.size` indexes a real row whose projected Nat width is exactly the queried mark. It does not invent an unaligned row or assume `SlotsOk`/nonnegativity unnecessarily; the marked projection already contains the actual matching row lookup.

`adjacent_ancestors` (`:25`–`:42`) splits that real row's index relative to the child:

- Below the child, actual index adjacency forces the row at or below the parent. `Mono.le_last` gives the corresponding Int-column inequality, and `Int.toNat_le_toNat` preserves its direction.
- At/above the child, monotonicity gives child width ≤ the mark's width, contradicting the strict premise that the queried mark is below the child.

There is no illicit reflection of Nat order back into Int order, or assumption that negative columns convert injectively. Only monotonicity of `Int.toNat` is used. Sentinel/negative edge cases therefore do not require an unstated positivity hypothesis for this Nat-valued result. Parent/source nonnegativity remains provided by the source interface where required.

Adjacency means **actual row-index adjacency** `child.val = parent.val + 1`, not numerical width difference one, nor adjacency merely among marked rows. It is a real premise. Monotonicity does not itself select the source-relevant rows or prove this premise for every scanner context. In particular, these laws do not cover arbitrary skipped intermediate rows by fiat.

`adjacent_value_ancestors` (`:44`–`:52`) correctly adds actual absence of the child-width mark to turn an inclusive queried bound into a strict one before applying the first lemma. It neither assumes the desired parent bound nor silently drops an own-column obligation.

## Actual prefix monotonicity

The geometry fixture's `prefix_bundle` (`OwnerRowGeometryFixture.lean:18`–`:26`) derives `ScanBundle` by induction on actual `prefixAt` success: the real seed supplies the base, and actual next-step inversion plus `ScanBundle.step` supplies every successor. `monoH` and `monoI` are projections of those derived bundles at the actual reached states 7 and 9 (`:28`–`:31`). They are not native assertions of monotonicity, assumptions of the ancestor packet, or consequences of an owner theorem being justified.

`questionDomain` uses the actual adjacent selected rows. `ownConsumed` uses the current actual projected width/marks to prove the child mark absent, and `valueDomain` uses that absence with actual state-9 monotonicity (`:33`–`:40`). The concrete consumed-mark fact remains a finite native metadata input through `iWidths`/`iMarks`; a universal scanner transition theorem producing it is not newly supplied here.

This derivation is noncircular. The production seed/bundle and lexical step invariants do not depend on these private OwnerSource modules or the new proper-ancestor packets.

## Full entry/value and arbitrary tail preservation

`map_entry_ancestors` (`OwnerContinuation.lean:14`–`:24`) receives the actual source parent, opening and full completed sibling prefix. For any current complete `SBlockMapEntry` and arbitrary later `SCompactMapTail`, it:

1. Reconstructs the whole original child map with `history.complete entry tail`.
2. Embeds that whole map into the original parent Fill at its original source coordinates.
3. Applies the original parent's `resume` to the queried actual mark, using the proved adjacent-row geometry for its domain.

The previous entries, current entry and **the same arbitrary tail** all survive. No nil tail, optional lookup, empty owner bank, finished-stream substitute or assumed output packet is introduced. The theorem needs only the source parent's resume capability for this target; it does not claim to manufacture a total owner family.

`map_value_ancestors` (`:26`–`:39`) reconstructs the whole explicit question/key/colon/value entry and forwards the unchanged arbitrary map tail to that first theorem. It does not prove only a value-at-own-column close.

Both packet conclusions are strictly **proper-ancestor** statements (`column < child width`). Consequently the value packet does not need the inclusive value-domain/no-own-mark premise used by the broader value-side `ParentSlot` constructor. It never promises the consumed own-column owner. The absence of that premise is justified by the narrower conclusion, not a lost obligation. Likewise, a separate child mapping-kind premise is unnecessary for this conditional packet: its caller supplies actual map-entry grammar and an opening embedding, rather than asking to reinterpret a child row's Fill or create a child ParentSlot. Universal source/role alignment remains outside the helper.

The original semantic parent/opening/history are still caller premises. None is replaced by the desired output, a TraceOf claim, detector hit or universal successful-prefix assumption. Thus the packet is a useful derived interface, not proof that every real strict consumer already has its semantic inputs.

## Concrete packet fixture and non-vacuity

The prerequisite fixture retains the actual source and states previously reviewed: real state 7 at the completed `h` key has marks 0/2/4; state 9 after `i` has marks 0/2 and the unchanged selected width-2 parent row. Grammar fragments are direct typed S constructors, not firstEntry/keyValue reader outputs.

`entryPacket` and `valuePacket` (`OwnerContinuationFixture.lean:9`–`:18`) instantiate the generic laws with that actual parent/opening/history, derived `monoH`/`monoI`, and actual row adjacency. `actualEntry` constructs the complete current width-4 `? h` / `: i` entry from actual source spans. Both packets are then applied at the real marked proper ancestor width 2 (`:20`–`:27`). The domain is therefore nonempty, and both entry/value grammar hypotheses are inhabited; the result is not merely an implication that was never exercised.

These applications use the actual end of the child map with a nil later tail. The arbitrary-tail generality is proved by the generic laws, which pass the supplied tail directly through history and embedding; the fixture does not additionally instantiate a nonempty new suffix tail. Its endpoints are `ExplValueLine start 2 tailEnd`, awaiting the actual ancestor colon. The earlier prerequisite fixture's full S grammar through EOF remains separate evidence; the new packet fixture is not itself a production consumer integration or a new universal full trace.

## Native profiles and fresh independent replay

Freshly compiled **both cores with `-o`** into a separate review directory before checking their axiom files. To avoid stale fixture dependencies, also freshly compiled `OwnerMapPrefixFixture.olean`, then `OwnerRowGeometryFixture.olean`, before checking `OwnerContinuationFixture`. Review outputs had precedence over campaign artifacts, including the previously fresh unchanged OwnerSource/OwnerMapPrefix cores.

All seven bounded processes exited **0**. No error or `sorryAx` appeared.

| Independent log | SHA-256 |
|---|---|
| `owner-row-geometry-review-core.log` | Empty clean compile |
| `owner-row-geometry-review-axioms.log` | `a7c28328533f625fbe20e7025532a25cde618c9bebfbd82ab6708ebc74fc585d` |
| `owner-row-geometry-review-fixture.log` | `bc914e53633dc15225939a0cb304d6a739b9593d27009adbcae42587f1ca5a3b` |
| `owner-continuation-review-core.log` | Empty clean compile |
| `owner-continuation-review-axioms.log` | `539d807f4ac819bfd06ffd55dbfeece3b9a254bfb40c1e62909a50550edbcf99` |
| `owner-continuation-review-fixture.log` | `7dd016ca759af9a053f0c42cfc791a86a4a6a876869aaee8a53b026fc4b7bbd8` |
| `owner-map-prefix-prerequisite-review.log` | `2fff5a31267b6b0ddb104c334cfb62da45a95669707a8ad886f28fc9193990df` |

Fresh core artifact hashes are `d8381b8f238dbc3062e5baa8458a779dac4557ce66ea59200e850c3a43a6f6fe` for OwnerRowGeometry and `495cc01a85712ceea903431ec4919bde7fad7aa6f86ae9ccaf9532df552bb6a4` for OwnerContinuation. Fresh prerequisite artifacts are `e2fa700913fffa09a7888f4ad25b23994c1b6f6a05192c5c4590fe039f16e1e3` for OwnerMapPrefixFixture and `900a0764037df5d87e6695b9341129e6072744c15cdd1ad88d05769a5ecb02ab` for OwnerRowGeometryFixture.

All five generic profiles are independently reproduced as `[propext, Quot.sound]`. Concrete geometry/continuation results add standard `Classical.choice`, explicit local reach/row/mark/row-equality observations, and existing lexical native sites inherited by actual `ScanBundle.step` derivation. In particular, derived Mono is not a new native axiom, but its production lexical proof dependencies still contain their printed native character/newline/space/indicator facts. The packet's S grammar fragments add no reader-helper native sites. The full lists are retained in the independent logs; no claim of fixture purity or standard-only profiles is made.

## Production integration and remaining boundary

There is an explicit import-order constraint before production use. Current private dependencies include:

`OwnerContinuation → OwnerMapPrefix/OwnerRowGeometry → OwnerSource → StreamBridge → StreamAccum`.

An existing strict consumer inside StreamAccum cannot simply import OwnerContinuation: that would create a StreamAccum→StreamBridge→StreamAccum cycle. Integration must inline the required S-side declarations/proofs before the consumers, or split an appropriate S foundation before adding those callers. The successful private-module build does not resolve this layering constraint.

Warranted here: geometry derives actual-row proper-ancestor bounds from Mono/adjacency, inclusive value bounds from actual consumed-mark absence, and the conditional source packets retain the complete original history/current entry/value/arbitrary tail. Concrete actual-prefix states instantiate nonempty width-2 payments.

Still OPEN: supplying the needed SourceFrame/ParentSlot/opening/history and actual adjacency universally at strict producers; actual row/source-role selection and sequence/indentless cases; production of consumed-mark facts where required; event/handle alignment and active/frozen phase transitions; full B/BF, every R2 root and all gap fields. **No existing strict production caller consumes these new helpers, and zero obligations are retired by this group.**

No source/repository/index/HEAD edit, broad build, new proof development or agent delegation was performed. Only this report, independent logs and fresh bounded review artifacts were written.

---

## Actual row-kind/sequence-role control — 2026-12-06T12:11:18Z

Independently reran `OwnerRoleControl.lean` with Lean 4.36 and the campaign import path. It exited **0** and reproduced all four actual scanner observations:

| Source (escaped newlines) | Accepted scan | Actual block-entry reached in block | Top `isSequence` | Observed marks |
|---|---|---|---|---|
| `- a\n` | true | true | true | `[]` |
| `k:\n- a\n` | true | true | false | `[]` |
| `? a\n:\n- b\n` | true | true | false | `[]` |
| `?\n  k:\n  - a\n: b\n` | true | true | false | `[0]` |

Source SHA-256: `3412774e9f72244b7938615a8baab7411f2a6f8ca20d15eeb3f3926d947ebbb0`.

Independent log: `/tmp/r2-producer-campaign/owner-role-control-review.log`, SHA-256 `5b81dc9505b1879d323f60a3b66a53a79558e34c407170c7b41dacbacdeb5328`.

The control follows real `scanNextToken` transitions from the actual seed, stopping on an emitted `blockEntry`; acceptance, block context and exact `some expectedKind` are guarded, so missing/unreached states cannot produce a green result. The mark arrays are printed observations rather than additional asserted pins; `[0]` in the last case is independently reproduced at this snapshot. This is scanner execution evidence, not a new full grammar/trace or parser-acceptance proof.

These concrete accepted indentless cases **REJECT the universal identification of an active sequence-entry role with the selected/top row's sequence kind**. The last example additionally shows that a surviving outer mark remains relevant when the active sequence entry rests on a mapping row. This confirms the standing need for a separate sequence/indentless grammar embedding or role-alignment argument.

It does not refute the restricted row-indexed ParentSlot contract, its root mapping constructor, the conditional mapping-prefix laws, or the adjacent-row geometry. Those statements do not assert that every active sequence-entry fragment already has a sequence-kind row. No source/caller/proof change was made, no R2 obligation was retired, and universal SourceFrame/B/BF/gap supply remains OPEN. Production HEAD/worktree remained unchanged; only the independent replay log and this appended note were written.
