# Section 7.7 parser shape.27: unconditional proof

Pinned upstream library revision 84c6080f04d369d0fe23b7a35df74a371939c9ca.
All proof modules use actual L4YAML source, no runtime/library edits,
no new custom axioms and no sorry.

Unconditional kernel-checked endpoint:
- FlowValueWitness.frame_of_prefix: every reachable scanner state carries
  its active and suspended flow-frame key availability and quiet marker
  span, for both reserved and explicit keys.
- value_append_witness: every appended positive-flow colon has its
  same-frame preceding key and no intervening value marker or comma.
- value_witness: that invariant holds in every successful filtered scanner
  result, through exact placeholder rewrite, preprocessing, EOF and filter.
- universal_flow_closers: both actual parser flow entry loops return at
  their matching closer under the actual parser fuel budget.
- UniversalShape27.shape27 : ShapeAt 27, unconditional.

The original IffGapCensus ShapeAt 27 statement is unchanged. This is
a complete proof of one outstanding parser-shape leaf, not a full Section
7.7 equivalence proof. The other two parser-shape leaves (30, 36) and
remaining scanner obligations are not claimed closed. Kernel axiom listings
contain the three standard axioms plus inherited source native_decide sites.

Existing finite controls: 118049 and 84578 successful flow-loop returns,
no closer refuters; 1241762 successful local typed entry returns,
no boundary refuters. These are controls, not the universal proof basis.
