# Flow-to-block handoff: bounded milestone

5 December 2026 NZDT. WARRANTED within the local verification boundary below.

`FlowBlockResearch.Concrete.milestone` compiles in Lean 4.36.0. On `[a]: b` it combines:

- the upstream `P159.W.close_of_walkB` proof (reproduced under `OwnerWitness`) at the SAME state before the colon;
- `TDepth0` after the actual colon, using the existing `TPendingNode.colon_step` production;
- the actual next-token equalities for the colon, scalar value, and EOF;
- the grammar's implicit-key derivation, complete mapping value, bare mapping through EOF;
- successful full scanning and `TraceOf` for the scanner's actual output events.

The key and value derivations are constructed for this input. They are not inferred generically from `TDepth0`. The conjunction does not establish general preservation through the value transition.

## General contribution and exact residual

`ImplicitKeyHandoff` names a block-invariant slice: completed `TImplicitKey`, actual cursor, saved key column, indentation, pre-key mapping route, token-event coupling and reserved placeholder slots. Its width is a scanner projection. `ImplicitKeyHandoff.step` proves the actual colon's resulting `TDepth0` from this slice for every key supplied by a producer. The concrete handoff is inhabited at state 3 of `[a]: b`.

This is NOT the full block invariant B: no seed theorem, no general block preservation, no general flow-close producer, and no `ScanTraceGap` field discharge is claimed. The next decisive production proof must retain the pre-key mapping route and produce `TImplicitKey` in blockKey context from a reachable flow walk. A flowOut completion alone does not supply that proof. Nested, anchored and tagged controls passed scanning; their generalized handoff proofs remain UNKNOWN.

All three retained R2 critical positions remain open. Zero global retirements. Items 560–562 were described as unpublished in PR 411; their source was unavailable. No production branches or existing hosted qualifications were modified.

## Verification boundary

Source base: NASA/JPL PR 411 head a7efe3f8f59f1a94ead7c0091ab5500c25c304ee; integration pin f33ddd21b2a483e821f31021899b22f0583e0063. `StreamBridge.lean` at that head was rebuilt locally. Owner P158/P159 source is reproduced in the packet to avoid recompiling the entire adversarial executable. It is credited upstream work, not new work.

The packet compiled with exit 0, no sorryAx, and the repository's `replayBooleanAxiom` independently validated all 88 nonstandard Boolean claims reachable from the handoff step and milestone. The standard foundations are admitted separately. This includes native evaluation, not a pure-foundations-only proof. Nine accepted and four rejected scanner controls passed, as did walk-length 0/1/2 checks.

Imports reuse a retained Lean 4.36.0 build cache. All scanner, surface grammar and production-proof sources match the pinned source. The cached source differs in Types (an additional tag-storage helper), parser State/ParseStateIx and output/config tag handling; these differences are recorded in receipt.json. Consequently this is a focused local proof qualification, NOT a complete build of the exact upstream tree or owner CI. Production census, full proof hygiene and runtime suites have not been rerun for this research file outside the production import closure.

To reproduce in an ordinary complete checkout:

```sh
lake build +L4YAML.Proofs.Serialization.TraceOf.StreamBridge
lake env lean -j1 Research/FlowBlock/ProofPacket.lean
```

## Lineage and discipline

The earlier consumer-only candidate at local commit 1cc61888 was insufficient. The final packet ties the flow-close, handoff and grammar to concrete scanner states. Initial compilation exposed missing cache objects and then incomplete DecidableEq instances in the research harness. The first independent axiom audit failed on an unreadable inherited private axiom. Importing the relevant private proof modules made the claims readable; all 88 then passed the existing replay validator. The failed audit is retained beside the passing log.

This remains an isolated research prototype. Its concrete adversarial controls were added after construction, a declared departure from the repository's before-proof rule. The generic handoff has one constructed instance, not the full producer-domain adversarial qualification required for production. No default-build census pins were changed.

## Generalization under qualification

The follow-up modules add exact-event conversion across all TEN annotated flow types (correcting prediction 1's count of eight), retained base-close evidence, a flow invariant with fixed opening position and pre-open trace, the corresponding actual transition proofs, and the opening's scanner correspondence. These have compiled locally. The complete finite ScanTraceGap for `[a]: b` has also compiled, and `traceThroughFold` runs the existing `scan_trace_of_gap` without an assumed gap.

The first-open producer and its corpus controls are CANDIDATE pending the new qualification. Its declared scope is a single-line input, a collection opened on the first scanner step, and an immediate colon after the base close. It does not accept a grammatical key as a premise. Property-prefixed top-level opens and arbitrary multiline surrounding documents remain outside that scope. A full universal B and the three R2 retirements are not claimed.

Upstream #411 was reconciled again at 62c923029f94f921579127c9cf55bcd06cccd599: only its test/documentation additions changed after our earlier a7efe3f8 pin; flow implementation unchanged. The new isolated workflow builds the exact source tree, then the research modules, independently replays their axioms, and checks the existing census and proof gates. A queued or running workflow is not a successful qualification.
