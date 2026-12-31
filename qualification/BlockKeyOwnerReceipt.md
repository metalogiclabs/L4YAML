# Mapping owner and implicit value stamp: producer proof

Actual pinned source: 84c6080f04d369d0fe23b7a35df74a371939c9ca.
The combined parser frontier (47/49, 60/97 total) remains the separately
qualified candidate on proof/qualified-parser-frontier. This add-on does
not claim another leaf.

Implication chain checked in Lean 4.37.1, no sorry or new custom axioms:
- A resolved block key's colon stamps its own line.
- Across an arbitrary path of non-structural dispatches on the same
  source line, the stamp is retained, including flow collections.
- A later block indicator at that stamped line cannot succeed.
- The resolved key belongs to the actual mapping level at its saved
  key column; the floor premise is derived from the reachable
  preprocessing state. IndentReplay exposes the same owner in the
  actual raw token array.
- Using the existing Clean saved-slot invariant, the retroactive key
  position and appended value share the same mapping owner.
- resolved_block_receipt joins the positioned key, same-line
  value, mapping owner on both sides, and live stamp.
- The explicit-key and keyless-explicit-value producers have their
  own mapping owners; the explicit value cannot be on the pending
  explicit key's line.

Actual scanner replay: 514500 inputs, 139076 successful scans, zero
typed-block/flow frame refuters. The typed probe is finite evidence,
not a proof of all markers.

Remaining work: transport exact producer receipts through later
placeholder edits/filtering, link the parser's parsed key to its
correct value producer, prove the later-property indentation and
actual document-boundary facts. No claimed shape.30 or shape.36 payer.

Upstream compared at 10:03 NZDT: integration head 03550e5d80afa233d922977f608ba62f8c8d2177; newly added ContentTransports proof is the right-of-level
producer work, distinct from the checked parser source and payer list.
