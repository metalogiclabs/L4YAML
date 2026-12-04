# Flow keys into block mappings

5 December 2026 NZDT. Isolated research branch `feature/flow-block-handoff`; no production branch or census pin changed. Universal block invariant B is UNKNOWN. Production R2 retirements: 0 of 3.

## Checked results

The current source has compiled locally with Lean 4.36.0. `Audit.lean` independently replayed all 119 nonstandard axiom claims and checked the final theorem's transitive dependencies. No `sorryAx` or unvalidated axiom was admitted.

- `TraceKeyLift` converts all TEN annotated flow grammar types to key context, preserving the exact event list. The only residual is a line break or exhausted input.
- `FlowInvAt` retains the opening cursor and pre-open events. The actual opening and flow-step proofs preserve those indices through arbitrary nested interiors and return completed annotated content at the base close.
- `Producer.key_of_keyWalkB_named` derives the key from a real first-open flow walk, with its actual opening and closing cursors and scanner events. No grammatical key is supplied. Scope: the first scanner step opens flow, the whole input has no CR/LF, and an immediate colon follows the base close. Eleven positive cases and five scope controls compiled. The anchor/alias case produces exactly `[defineAnchor "x", useAlias "x"]`.
- `MappingOrigin` stores the pre-key mapping continuation and optional property head. `MappingFlowInv` carries it alongside the fixed-origin flow invariant; `mapping_flow_step` proves preservation through actual flow steps. `MappingOrigin.thaw` constructs the completed key and calls the actual colon production. Its additional producer debts are the restored-key column equation and the local no-break fact. Reachability of every property-head producer is not proved.
- `EndToEndWitness.traceThroughFold` proves `[a]: b` through the existing `scan_trace_of_gap`, with every field of its finite `ScanTraceGap` constructed. The colon spends `MappingOrigin.thaw` and the owner's `close_of_walkB` bundle; value and EOF spend the generated key. The final dependency graph includes the real opening, pinned flow fold, owner close, colon production and capstone fold. It excludes `Concrete.key`, `Concrete.grammar` and `Concrete.depthAfterColon`.

The finite B still enumerates this input's actual block states. This is the first decisive witness and a general continuation slice, not the missing universal B.

## Qualification boundary

[Run 47438054956](https://github.com/metalogiclabs/L4YAML/actions/runs/47438054956) is SUCCESS at exact source `dec0fdda4502bee691455ac2864821edffa32cb9`:

- fresh Lean 4.36.0; default build 2,652 jobs;
- eight research modules compiled; 106 nonstandard claims independently replayed;
- keyword, import closure, serialization hygiene, dead-census and census-dashboard gates passed;
- artifact 15897997555, SHA-256 `2d2d81c8917f5ff4132aa0a3c2a03ca99554aca882121b11d846a9474ed33e31`;
- source hashes match the retained local commit d742ab12.

That hosted source precedes the new MappingContinuation module and the stronger generated-key dependency requirement. Its finite witness used the older hand-built key. The clean-source boundary must not be extended to the newer source until its own run passes.

The newer source is locally checked against the retained compiled environment; its fresh qualification is pending. The local cache agrees on scanner, surface and production proof sources; unrelated Types/tag-helper, parser-state and Dump/Config differences were recorded in the earlier boundary. The new workflow builds exact source and adds fresh collect-stats/check-hygiene, gate vocabulary, closure-log and documentation graph gates. Current source hashes and local logs are retained with the receipt.

## Negative result and lineage

The stronger dependency guard initially rejected the EOF witness: `Concrete.scanTrace.1` referenced an opaque conjunction whose unused second component contained the old grammar/key proof. Scanner acceptance is now a standalone checked `scanSuccess`; the unchanged dependency guard passes. The rejected path is retained in `evidence/lineage/rejected-coupled-scan-result.log`.

The earlier consumer-only `Continuation.lean` is superseded by ProofPacket and MappingContinuation; its source remains in parent commit `607f3bfc822ccf2162de688cc1e04b756a540c69`. OwnerWitness reproduces Nicolas's P158/P159 witnesses with attribution; those are not new contributions. `CONVERSION_EXPERIMENT.md` records the before-proof prediction and the correction from eight to ten mutually dependent types.

## Remaining production work

See `RESIDUAL.md`: supply the mapping origin and demanded-column coverage at every reachable block producer, tie restored key ownership to its real grammatical start, replace the whole-input single-line check with a local span result, and cover later/top-level property-prefixed opens. The R2 direct-or-enclosing packet domain is already proved by the concurrent writer work; incoming coverage remains open.

Upstream #411 was rechecked at `62c923029f94f921579127c9cf55bcd06cccd599`. Items 560–562 are still unpublished. No production integration or maintainer message is claimed; reconciliation is required before overlapping production work.
