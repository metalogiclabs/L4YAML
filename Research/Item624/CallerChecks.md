# Writer callers on item 623

The source for Sentinel.patch is NASA-JPL/L4YAML d372aebcccf0f5e8c83687773c68deec065dffd4. The confirmatory experiment adds two required arguments to three helpers and supplies both at every call, with no optional alternatives. Run `git apply Sentinel.patch` with the patch's path from a disposable owner checkout and compile L4YAML/Proofs/Production/StreamAccum.lean with Lean 4.36.0. The exact file passed locally, with the existing unused h_mono warning at line 19666 of the modified source. The change is a supply test only.

| Helper | Callers | Count |
| --- | --- | ---: |
| indicator_open_map | accum_block_on_noPending, accum_block_on_closeThenBlock, accum_block_on_pendingBlockContent, accum_block_on_pendingBlock | 4 |
| colon_fires_implicit_key | accum_block_on_pendingContent, accum_block_on_pendingBlockContent | 2 |
| colon_fires_props_key | accum_block_pending | 1 |

All seven have h_base and h_mono of the same pre-step state. WriterFacts.lean checks strictness through preprocessing, directive reset and dispatch. It uses the completed guard from the writer together with its existing floor and top bound to derive a mapping on top at the given column and a false token walk. This is a downstream consequence. The independent proof direction of the guard is checked by Root624.lean on the Consumers.patch overlay. Run WriterFacts.lean on that overlay after rebuilding StreamAccum, or on the item 623 integration. Both new proofs checked locally on the overlay with propext, Classical.choice and Quot.sound.

| Local module | SHA-256 |
| --- | --- |
| Owner StreamAccum | 202e95451823e184f6f7de621efc367d726707d1a13c632b5d7950f23b579472 |
| Sentinel trial | 186de236a72da4ade442b87f0856be2d0e6e569cc79bf50b5bc05b0b5d1741d8 |
| Consumers trial | 31b21e8494758b6675e29ba2459252d0f6f5e5bc5081c55aa57cb132c4291a92 |
| Paired continuation trial | 19fbaf6d9a608cbbca232988ceec1ceebe118ba59546ed4bf93da42f56ec7069 |

## Capstone check

On the Consumers.patch overlay the unmodified CapstonePathAudit stopped at one changed statistic, streamAccum-reached=1205/1310 → 1202/1308. The two local walk helpers are gone and ValueTail.pushMap is no longer reached. CapstoneCounts.patch updates only that statistic. With this correction the full CapstonePathAudit file passed locally against the overlay and the base OrTrueAudit tables. The seven active positions, 73 nested unresolved positions, five on-path declines and 93 unrooted arms are unchanged. This is a local classification check. It does not qualify the overlay against the rest of the repository.

The original source at 4ea3baed passed [full qualification](https://github.com/metalogiclabs/L4YAML/actions/runs/48941444593) on the older 8a89fe4f owner base. Its dashboard records four directed improvements and two moves away from the targets. The split tree has 207 declines, including 115 free declines, up from 205 and 113. These are counted against the old owner base. Do not describe the proof as eliminating the seven positions or as accepted upstream.
