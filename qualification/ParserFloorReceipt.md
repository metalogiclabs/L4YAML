# Universal parser floor (qualification evidence)

Exact library source 84c6080f04d369d0fe23b7a35df74a371939c9ca. Proofs only, no library or runtime modifications.

The existing parser-state threading recursion in ParseCheckFrom is adapted to a stronger span relation: the token array is preserved, position is monotone, depth is unchanged at the exit, and at **every intermediate token boundary** the depth is no lower than at entry. Unlike the earlier conditional closure, this does not assume successful scanner output or an external floor hypothesis. ParserFloor.parseNode_floor_all, both flow loops, and FlowFloorPayer.seq_keeps_floor / map_keeps_floor compile locally under only propext, Classical.choice and Quot.sound. 405-job dependency build green. closers_of_any uses the typed proof of actual scanner outputs to make closers' types automatic.

FlowFollowGate.emits_delimiter_of_reachable_complete also compiles under standard three axioms: on an actual reachable non-directive flow prefix whose last token completes a value, a successful next scanner step emits a delimiter, not a node head. Transporting that step fact to every consecutive filtered-token pair and proving every successful parser entry ends at a delimiter are not yet completed.

New compact native sweep: 354,312 generated inputs, 100,823 successful scans, 118,049 successful flow-loop returns, zero close refuters. Prior endpoint sweep remains distinct: 84,578 successful returns, zero floor dips / close refuters. Native evidence is not proof of AnyCloser.

Only remaining flow-closer premise is that a normal adequately fuelled flow-loop return occurs at **some** closer. This document does not claim payment of shape.27, shape.30, shape.36, the trace leaf, or universal Section 7.7. No complete native integration CI run and no upstream PR. Targeted independent qualification of this exact proof candidate is requested in the companion workflow.
