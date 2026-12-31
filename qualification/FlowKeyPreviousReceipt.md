# Universal positive-flow key predecessor, and parser node key exclusion

Pinned library source 84c6080f04d369d0fe23b7a35df74a371939c9ca. No runtime
changes, no new axioms, no sorry.

- FlowKeyOrigin: exact origin of every active/suspended positive-flow
  reservation, and successful retroactive key resolutions originate only
  at openers/commas, spending the actual T833 validation guard.
- FlowKeyCarrier: a live positive-flow reservation's first body token is
  real; in preprocessed filled slots it is also not a key, using actual
  KeySlot provenance. This excludes retroactive insertion into another
  key's preceding placeholder gap.
- FlowKeyPrevious.key_previous: every actual positive-depth filtered key
  token immediately follows a collection opener or comma. Proof from both
  explicit dispatch and retrospective resolution, all scanner steps, EOF
  and filtering.
- FlowNodeNoKey.node_no_key: any successful actual positive-flow parseNode
  which did not start at a key cannot stop at a key. This composes the
  key-predecessor theorem with exact parser property layout and completed
  node tails.
- FlowEntryReduction: actual recursive loop induction reduces AnyCloser
  to four local entry-marker obligations.
- FlowEntryProbe: 354327 inputs (100838 scanned), 161134 actual typed sites;
  successful local entry returns by class [107505, 499539, 223208, 411510],
  total 1241762; zero boundary refuters, across 0..8 and ample fuel.

All listed modules locally kernel-checked against the pinned code. These
are reusable scanner/parser proofs, not a claim that Section 7.7 or any
complete shape leaf is closed. Remaining: value marker layout and completion
of the four local entry conditions.
