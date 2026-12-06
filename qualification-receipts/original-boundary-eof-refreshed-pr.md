The scanner fold now derives closed-boundary opening and EOF evidence from its original depth-zero witness. `ScanTraceGap.finish` is removed, reducing the gap from six fields to five. Opening fallback remains only for completed content or an off-indent landing.

The original scalar endpoint and consumed whitespace span are retained through content producers. This lets generic EOF close `a # c` using the space already consumed by the scalar. Document-end opening evidence uses the actual dispatcher's marker-follower check; a low-level `scanDocumentEnd` call accepting `...#c` supplies no production evidence on its own. No unrelated existential park replaces the original event split, grammar endpoint or route.

This integrates upstream #417 review `fd8a5480`: its state-based `OpenResidue`, separate `OpenFinished`, preferred `FlowInv` composite, refused-row measurement and seed tests are preserved. The single-use original-state opening proof is inlined in the production fold. Original parked/seed/document-end routes are paid there, with generic EOF after the scanner's existing checks.

Local validation:

- Full default build: 2,661 jobs, exit 0.
- Adversarial runtime: 65,291/65,291. Every behavioural Lean suite passes.
- Corpus: 358/358 applicable cases correct, 48 skipped. Inherited event axis: 347/358.
- All 12 repository gates pass. Hygiene: 17,038 theorems, zero sorries or unvalidated axioms, 733/733 inherited native claims replay-validated.
- Independent read-only review found no unresolved soundness or witness regression. Pure landing/original-witness/EOF helpers use the standard three axioms; larger composites inherit existing native sites.
- Actual five-state `...\n[a]` and `- [a]` fixtures construct successful scan and `TraceOf` through the production fold. A direct content-dispatch `a # c` fixture consumes generic EOF at its original grammar endpoint.
- Reached prefixes of later-refused rows remain in the new boundary/EOF observations: 17 document-end openings, including the three-step prefix of `...\n[a] @`. The initial four-step prediction and its failed assertion are preserved.

Runtime scanner code, checks, toolchain and dependency pins are unchanged. Directed counts stay T39 and Tp47/T39/shared32. The exact protected declaration roster remains the same 3,113 names. Census population changes are measured and recorded; no gate algorithm, proof budget or permission boundary changed.

The universal block invariant, completed-content/off-indent openings and three R2 ownership/ancestor-continuation obligations remain open. This contribution retires EOF and supplies original-state closed openings; it does not claim universal scanner-trace or 7.7 closure. Rebase and requalify on the landed owner base after #417 merges before upstream submission. No fresh hosted Lean, bindings/API or rendered-site qualification is claimed for this source.

Qualified source: `f96493362601f742835d12f218046e74d67e572b`, tree `812aa2eebc7e5f0344d5399dc7ec7ef1cb02bb8f`, base `fd8a5480ed159f8d3ad8c4ee489f3fa3d5e13099`.
