# Sequence key slots after the guarded tail

Source 4ea3baed8333217d5bfa802be3f3dc300ae606ca on the fork, based on owner 8a89fe4f. Lean 4.36.0. Use a disposable checkout of the source with its dependencies built. Each experiment below starts there.

## Passing source

The landed dash in `accum_block_on_closeThenBlock` closes `h_seqFramesV` for every surviving mark. The previous singleton projection was unused. The previous direct slot proof covered the empty domain and a sufficiently indented slot. Both still feed the construction. A resumed or nested stack can now feed it too. This changes no library statement.

Local source checks include StreamAccum, RelaySupplyCensus, OrTrueAudit and CapstonePathAudit. Against 2f74c19c the ON roster stays at 7, unresolved nested at 73 and on-path pack declines at 5. Trivial right injections fall from 439 to 436. The split tree grows from 412 to 417 leaves. PAY grows from 196 to 199 and DECLINE from 205 to 207. The two extra declines are free, closed declines remain 92. The same h_valFV premise now feeds two splits. The count of writers declining it stays at eight of eleven. No net capstone reduction is claimed.

## Negative controls

Apply patches 1 through 4 cumulatively in order. After each application run `lake env lean L4YAML/Proofs/Production/StreamAccum.lean`. Each patch deliberately demands missing evidence using `assumption`. Each compilation is expected to fail. The four rows in stages.sha256 record the resulting StreamAccum file in stage order. These counts are diagnostics in one proof attempt, neither counterexamples nor lower bounds. No experiment is a change to the qualifying library.

| Stage | Failing lines | Interpretation |
| --- | --- | --- |
| 1 | 28359, 28971, 41112, 41113 | Require key slots at both sequence parks and both block readers. Remove the two no-pack escapes. Force the content relay. The property case still requests a nonempty tail with a false open guard, or lacks both sources. |
| 2 | 28359, 28971, 41113 | Request the completed content tail only at an unchanged endpoint or an open sequence. A sibling dash proves the guard. An explicit colon uses the unchanged endpoint. This tests a different internal contract. |
| 3 | 28362, 28974, 39192 | Push the property alternative back through anchor and tag. The zero index cannot equal a successor. The mapping writer uses h_noSeq and content_back. It still needs ExplValueLine when both h_kslot and h_closeFV108 decline. |
| 4 | 28362, 28974, 39200, 39201 | A question's own marked column pays through the explicit entry. A different column with no ancestor chain and the non-question case remain separate. The first two failures are unchanged. |

The two common obligations are the compact dash with no slot chain and the landed dash without a supplied frame stack. Both demand a surviving marked column. The next test is to follow proper-ancestor supply across the explicit colon and compact map writers. Rerun stage 4 and require the original positions to disappear without adding new fallback paths.

## Compact question experiments

The direct version is preferred. Apply only `Direct.patch` to the source. It uses the old marked list and the existing step cover. The new question takes its own mark, and its parent slot consumes a compact mapping with an empty sibling tail. The second use of compact_open_map.h_chainUp changes its consumer count from one to two. Rebuild StreamAccum before running Audit.lean and CompactTest.lean. The module, OrTrueAudit with the updated count, five cases in CompactTest, six-writer reachability and axiom audit, and path classification against the source tables passed locally. The path still has 93 unrooted arms and seven active positions. Full guard qualification is separate.

### Filtered version

Apply only `Compact.patch` at the source commit. The compact question's entry already supplies a route for every marked column other than its own. Filter out that column, prove the cover by reattaching it, and give the remaining list to `h_explUp`. The fallback is still available if the chain itself is absent.

Lean accepted the full patched StreamAccum file. The attached CompactAudit checks that compact_open_map uses the filter and that the six writers remain reachable with the allowed axiom profile. CompactTest checks five valid landings on the inner, middle and outer columns. Both checks passed locally against the patched module. Rebuild the module before running each file with `lake env lean`.

This is an experiment only. The path walk against the source tables still reports seven active positions. It reports 94 unrooted arms instead of 93. The existing path guard rejects this change. The OrTrue audit counts 435 trivial right injections instead of 436. Full qualification is outstanding.

## Compact mapping key slots

Apply only `MapSlot.patch` at the source commit. Both callers already have the pending-key soundness needed by `MarkedColsIn.step_value`. The internal lemma now takes it. A colon can therefore use the inherited marks alone. A question uses the same inherited route plus its own explicit entry with arbitrary sibling tail. A first attempt that fixed this last tail to empty failed at ResumeFrames.one, which requires every tail.

The patched StreamAccum compiled on Lean 4.36.0. Audit.lean and CompactTest.lean passed against that module. **Candidate only.** OrTrueAudit reports pendingMapValue.h_kslot going from two unconditional declines and four splits to one unconditional decline and five splits. RelaySupplyCensus independently rejects the changed tally of 231 declines and 176 splits across 640 edges, previously 232 and 175. The new split still declines if the parent chain is absent. The reader count of compact_open_map.h_chainUp goes from one to two. With the qualifying source's OrTrueAudit tables the capstone guard reports 227 → 228 arms, seven active positions, 73 nested unresolved, five active declines, and 93 unrooted arms. The source guard thus fails. No guard adjustments or full qualification are included in this variant.

The remaining unconditional decline is colon_open_map_explicit. Its hvp returns a resume at the consumed column only. A proof for a surviving outer mark needs a continuation for that other column after the inner value completes. Test that stronger input at the callers before changing the opener.
