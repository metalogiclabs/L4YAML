# Universal scanner alphabet and parser-node follower
Pinned L4YAML source 84c6080f04d369d0fe23b7a35df74a371939c9ca.

Three new kernel-checked modules, no runtime or library modifications:

- FlowAlphabet.alphabet_filtered: at every position of positive flow nesting in
  every successful scanner output, the token is a scalar/alias/property,
  flow opener/closer, comma, key or value marker (the raw invariant allows
  placeholders, which the final filter removes). This derives from every
  scanner arm and all old-slot rewrites and EOF handling.
- FlowNodeEnd.positive_node_end: a successful node in actual flow ends after
  a completed token, at an inert empty follower, or through the implicit
  block entry arm. The latter is ruled out by the alphabet.
- FlowNodeFollower.node_follower: for every successful actual parser node
  at positive flow depth, the following token exists and is a flow delimiter
  (comma, either closer, key or value) or a deferred alias/property head.
  The scalar/alias/flow collection consumed-content cases all use the
  universal scanner follow relation.

The proof is independent of corpus tests; all three compile locally in Lean
4.37.1 with standard axioms and inherited native_decide sites only.
No shape leaf is claimed paid. Remaining cases: rule out deferred property
or alias heads after the property run, and distinguish key/value marker
layout within completed sequence/mapping entries. Full Section 7.7 is not
proved.
