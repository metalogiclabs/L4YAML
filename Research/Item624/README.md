# Block mapping indicators and the saved key

This experiment applies to [the item 623 integration](https://github.com/metalogiclabs/L4YAML/commit/7e9f20aabe6253fdb32e531f98e8aa311f0978a7). The three statements come from [item 624](https://github.com/nasa-jpl/L4YAML/pull/479) at 0c99f007. The owner branch and PR are unchanged.

| Owner statement | Proof in Item624.lean | Caller in Consumers.patch |
| --- | --- | --- |
| S1, push one mapping level or keep the stack | indicator_stack | ValueTail.indicator, stack branch |
| S2, stop on the final key or value at or left of the column | stop_at_last | ValueTail.indicator, token branch |
| S3, stop through the key with no later block entry | stop_at_key | ValueTail.saved |
| S3 premises at the rewritten key slot | saved_slot | ValueTail.saved, from SavedKey.Ready |

The low-level file imports DirectiveRuns only. The scanner preserves two reserved positions for a saved key. SavedKey.Ready supplies the length bound and the exclusion of block entries in the suffix before dispatch. The key write touches its reserved positions and the appended value is not a block entry. This proves the post-state bound, key, key column and suffix exclusion even at equal columns. Ready is a premise of this application. The scanner induction that supplies it is in the base integration.

The landed route supplies the colon, question, explicit and compact writers. The saved route supplies the implicit and properties writers. Root624 checks reachability from scan_content_gives_stream_v2, the actual dependencies of both routes, and the axiom policy. ProofAudit separately accepts only propext, Classical.choice and Quot.sound for all four new theorems.

Run `bash Research/Item624/verify.sh` after building Tests.AdversarialInstantiation and L4YAML. The disposable overlay keeps the source checkout unchanged. Replay includes the P224 rows and original assertions plus pre/post suffix checks on the 162 ordinary and six property cases. The local replay used a reduced test build with the same scanner and corpus definitions. GhostIndexCensus checks the combined guarded pendingProps.h_closeFEV and pendingBlockContent.h_closeFV forms against the integration's pins. This is a focused proof check, not repository-wide qualification of the overlay.

## Separate explicit-colon trial

Apply PairTrial.patch alone to the integration's StreamAccum. It combines the earlier own-column exclusion and paired-continuation experiments from test/explicit-value-pair-transport. The complete module elaborated under Lean 4.36.0. It carries the outer value line through a landed sequence, its content and sibling, then spends it at an explicit colon. Six optional fields or parameters allow fallback. This trial is **rejected for retirement** because it introduces additional optional obligations. It is excluded from the verified overlay and from the qualifying source. None of these results establishes a reduction of the seven active capstone positions.
