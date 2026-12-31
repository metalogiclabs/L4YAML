# Universal saved flow-key reservation origin

On pinned actual source 84c6080f04d369d0fe23b7a35df74a371939c9ca,
FlowKeyOrigin.origins_of_prefix proves every active reachable positive-flow
simple key and every saved positive-depth stack key originated immediately
after a flow opener, comma or value marker. The invariant covers fresh
reservations, old-slot rewrites, nested collection stack push/pop, and
restoration. Explicit-key pending state suppresses a fresh reservation.
The new ready-tail and key transfer/preprocess lemmas use the standard
three Lean axioms. The reachability theorem uses only these and inherited
source native_decide sites.

This is not yet the final emitted-key layout theorem. The next step spends
the scanner's T833 guard to rule out the value-marker origin on a resolved
key, and combines this with explicit-key predecessor and marker phase.
No new shape leaf paid.
