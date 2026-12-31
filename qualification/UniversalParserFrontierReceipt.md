# Parser shape frontier on 84c6080f04d369d0fe23b7a35df74a371939c9ca

- Existing independent alias/fuel qualification: https://github.com/metalogiclabs/L4YAML/actions/runs/51775966291.
- New independent key placement: https://github.com/metalogiclabs/L4YAML/actions/runs/51843963101.
- New shape.27 qualification: https://github.com/metalogiclabs/L4YAML/actions/runs/51845867728.
- Recovered FuelClosure and AliasFrontier are byte-for-byte the prior proof
  blobs, recompiled against the pinned source, without editing the original
  payer list. UniversalParserPaid recombines their exact payer statements with
  the new unconditional ShapeAt 27. UniversalParserCensus checks type equality
  and absence of sorryAx for all payers, not just the printed count.
- Exact local census: leaves=97 paid=60 open=37 refuted=0 scans=13/47 shape=47/49 trace=0/1.
  The original payer count is 57; the new three disjoint payers are 27, 28, 41.
  Shape.41 has 78 prior axioms and no assumptions outside existing 31/39.
  Shape.28 uses the three standard axioms. The combined set adds nothing
  outside these prior dependencies and the checked shape.27's dependencies.
- BlockOpeningFollower.first_filtered is a new universal scanner fact:
  each block sequence opener is immediately followed by a block entry and
  each block mapping opener immediately by a key or value, including
  retroactively inserted block mapping start/key pairs. seq_next/map_next
  expose the result at actual parser cursors. It does not itself pay a leaf.
- Remaining shape leaves: 30 (trailingContent) and 36 (invalidBareDocument).
  Conditional reductions in TopBlockPayer/DocumentProgress still require
  actual block key/value position and document boundary invariants.
  New directed native replay is evidence for the exact premises, not a proof.
- Neither this candidate nor the local counts establish the entire
  biconditional or full upstream integration CI. No library, original guard,
  or production behavior changes.

Further checked scanner-to-parser reduction: KeySiteCoordinateReduction.key_span
preserves token storage and zero flow depth across an actual parsed key.
KeySiteCoordinateReduction.local_iff_key_sites equivalently narrows the two
unpaid mapping conditions to strictly later properties and same-key/value-line
block opens, using the recovered universally ordered token lines.

Native directed replay: 514,500 inputs; 139,076 successfully scanned;
84,710 actual depth-zero key sites; 92,791 block openings; zero counterexamples
to the exact local prefix, top opening, observed stream boundary, and first
entry facts. This is not universal evidence for the two remaining leaves.
