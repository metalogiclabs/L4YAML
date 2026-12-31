# Section 7.7 flow endpoint reduction (qualification evidence)

This is a proof-only investigation on exact source 84c6080f04d369d0fe23b7a35df74a371939c9ca. No library or runtime source changed.

Local Lean 4.37.1: 405-job dependency build exited 0. Kernel checked:

- AllBlockTop.top_filtered generalizes depth zero to both block collection starts.
- FlowInterior.seq_interior and map_interior prove every successful flow-loop return is before stream end and not a block opener, even with arbitrary fuel.
- FlowLoopNoSeparator.seq_noSeparator and map_noSeparator prove sufficiently fuelled loops cannot stop at a separator; standard three axioms only.
- TypedStackSpan.matching_after_span proves equal-depth typed spans preserving the starting floor retain the entire stack (and hence its matching close); standard three axioms only.
- FlowEndpointReduction.seq_endpoint and map_endpoint assemble the endpoint restriction at the precise original shape.27 loop fuel bound; standard three plus 20 inherited native_decide call-site axioms.

Native probe (same exact source): 87,880 inputs, 22,380 successful scans; 74,817 completed flow-value positions, zero observed non-delimiters; 42,348 openers, 84,578 successful loop returns, zero observed interior errors, zero floor dips, zero wrong endpoints. An intentionally insufficient zero-fuel case stops at a comma, demonstrating that the fuel premise matters.

Outstanding: universally discharge the actual scanner's token-follow facts, prove the parser consumes a span above the opener's floor, and prove its stop is a closer rather than merely an in-flow token. This does NOT yet pay shape.27, shape.30 or shape.36, and it is not a PR or a Section 7.7 equivalence claim. Full native CI remains unrun; targeted independent qualification is requested in the companion workflow.
