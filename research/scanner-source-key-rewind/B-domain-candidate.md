# B/BF domain candidate — not an inhabited invariant

The existing target already assumes `scan input = .ok tokens`. A future gap constructor may reuse that same proof to initialize a current-state successful-suffix receipt, without strengthening the final scanner-success-to-TraceOf antecedent. The independent contract review is in `run-domain-review.md`.

Conceptual shape only:

```
B sc  := successful current scanLoop receipt AND actual retained source-frame family
BF sc := successful current scanLoop receipt AND frozen source metadata AND needed current lexical facts
```

This is not a definition or implementation of B/BF, semantic preservation, or closure result. The operational receipt itself is now implemented in RunReceipt.lean with seed/step/no-next-error/no-finite-refusal laws; receipt success alone does not supply any semantic frame or establish past reachability. RunReceiptRefusalFixture proves that the preserved later-refused control's reached flow state cannot have a receipt at any fuel, using an explicit native observation of its actual next-token refusal chain.

The seed receipt uses the exact existing scan equation and unchanged `(input.utf8ByteSize+1)*4` budget. A successful next step transports the receipt by inverting the same scanner loop. BF must carry a receipt for its current state, not a saved opening-time scanner snapshot. No fuel monotonicity or budget increase is needed.

An implication `successfulSuffix sc -> frame sc` by itself is insufficient: `ScanTraceGap.block` still demands unconditional TDepth0 output on its B domain, and flowOpen demands unconditional BF. The current receipt must actually be available. Later-refused prefixes remain negative controls; they cannot inhabit a successful-run B. This restriction is legitimate only when the gap constructor is proved from the already-existing successful-scan premise, not assumed.

The accepted same-width return missed by the old detector remains inside this successful-run domain. A receipt does not pay detector coverage, marked-owner membership, original-parent retention, eventual key consumption or event-indexed source correspondence.

The retained map frame must keep its original parent, actual opening and completed typed mapping history accessible. The returned leaf Slot alone again hides the history. Its semantic contents include original entry/parent continuations, current key/value grammar, and exact assurance-event prefix coupling. The existing source-family laws retain all ancestor owners; TMapPrefix retains the exact anchor/tag/alias event order. Actual widths/kinds/marks must be tied to scanner indents and pendingKeys, not independent mirrored lists or control flags. Source positions and grammar obligations are permitted; a saved ScannerState is not.

Trace events here are document boundaries, named tag declarations/uses and anchor definitions/alias uses. Bare documents emit no beginDocument event. The concrete trace-sensitive fixture constructs the original bare-map continuation from grammar constructors, not an assumed TraceOf. Its stream proof is kernel-only. The runtime question-step bridge derives the current-entry route from that original context, typed history and exact event coupling; it inherits two already-existing native sites from the real key production lemma. It still needs an actually supplied original context/history.

The concrete bridge instantiation now compiles in TracePrefixRuntimeFixture.lean: actual state5, preprocessing at the second question, actual full transition to state6, real event coupling and a constructed original map context/history yield TDepth0. The operational receipt transports along that same path. This is one fixed input, not B. The next experiment is an explicit source-frame representation tied to current scanner indents/pendingKeys and one preserved B/BF case whose inputs match the existing gap contract. Identify how the original parent/history is produced and which scanner projection supplies every frame index. BF flowStep receives no FlowInv/ScanBundle argument, so any lexical facts it needs must be carried or derived explicitly. Do not add an equivalent finished-trace premise or leave semantic frame production as a new assumption.

Still open: universal source-frame seed and preservation, root/sequence/property cases, frozen BF, actual strict R2 producer integration, remaining openings and all five gap fields. No critical ON position is retired. None of the private examples or helper profiles is full integrated qualification or a submission-ready closure PR.
