# Contract/domain review — accepted-run ScanTraceGap candidate

Read-only review at main HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`, with a clean worktree. This is a review of the existing API and proposed domain, not a proof of B/BF or a proposal to assume a semantic frame.

**Verdict: CANDIDATE is contract-compatible.** Constructing a gap for an already successful scan can legitimately reuse the scanner-success premise of the desired `scan input = .ok tokens → TraceOf input (tokenEvents tokens)` theorem. It adds no final assumption if that construction is proved from the same premise. A current-state successful-run receipt must be available as an actual conjunct; a conditional frame with no receipt does not meet the present gap API. No inherent logical/API circularity is introduced by the receipt. Rule 8 compliance still depends on the representation of the retained frame family.

## Actual API boundary

`ScanTraceGap` (`StreamBridge.lean:2490`–`:2506`) requires:

- `seed : B (scanSeed input)` without a success premise in that field's type.
- A block step to produce unconditional `TDepth0 ... s' ∧ B s'` from the stated step, depth facts and `Depth0 ... sc ∧ B sc` (`:2494`–`:2495`).
- A flow opening to produce a residual-indexed `FlowInv` supplier **and unconditional `BF s'`** (`:2498`–`:2501`).
- Flow-step and close transports from `BF` at the current state (`:2502`–`:2506`).

The fact that the loop itself has a successful `scanLoop` equation does not place that equation in `g.block` or `g.flowOpen`'s arguments. Thus `B sc := SuccessfulSuffix sc → SourceFrame sc` alone is insufficient: it may be vacuously inhabited on a state whose continuation fails, while `g.block` must still produce its unconditional trace state on any successful next step satisfying that B. The proposed actual conjunction `Receipt sc ∧ SourceFrame sc` removes this mismatch. Equivalently, a receipt plus a conditional frame would suffice because the receipt discharges its antecedent; the receipt cannot be omitted.

`scanLoop_trace_of_gap` already carries a successful loop equation through the induction (`:2509`–`:2514`) and exposes the successor receipt after inversion in the `.ok (some s')` branch (`:2540`–`:2541`). The gap methods nevertheless remain universally quantified over their stated B/BF domains; they must be proved on those domains, not merely invoked informally on the intended concrete run.

## Reuse of the final theorem's existing premise

The current `scan_trace_of_gap` already takes `h : scan input = .ok tokens` (`StreamBridge.lean:2612`–`:2614`). Its next line identifies exactly the seed receipt:

`scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok tokens` (`:2615`).

Therefore a proved constructor with the logical shape

`scan input = .ok tokens → ∃ B BF, ScanTraceGap B BF input`

could be applied to that same h, then passed with h to the existing `scan_trace_of_gap`. The resulting final statement still has only the original scanner-success antecedent. The order of arguments in the existing theorem, where `g` appears before `h`, does not prohibit a caller from constructing g using an h it already has.

Likewise, `ConverseGap` already requires scanner acceptance in its `scans` field (`Converse.lean:43`–`:45`). While its `trace` field is written as `∃ B BF, ScanTraceGap B BF input` with no explicit h argument (`:47`), a constructor of that structure may first obtain a concrete `(tokens, h)` from the same acceptance evidence and use it to build `trace`. No field-type change is required for this dependency in the construction. `parseYaml_of_gap` later obtains both witnesses and applies the trace theorem to the actual scan result (`:54`–`:61`). This does not make a gap exist for rejected inputs, nor does the intended accepted-scan target require that stronger claim.

This justification is conditional on proving the gap constructor. Assuming it, assuming `SourceFrame`, or defining a frame to include the desired `TraceOf` and then leaving its seed unpaid would merely relocate the existing proof obligation.

## Receipt behavior and fuel

For a fixed final token array, the proposed receipt is an ordinary operational proposition:

`Receipt sc := ∃ fuel, scanLoop sc fuel = .ok tokens`.

The seed uses the exact existing h and exact unchanged 4x budget, including the current BOM-aware `scanSeed`. No fuel increase or alternate scanner is needed.

The successor receipt follows directly from the scanner definition (`Scanner.lean:1240`–`:1279`): fuel zero cannot succeed; for successor fuel, `scanNextToken sc = .ok (some s')` reduces the receipt to `scanLoop s' fuel = .ok tokens`. This is the same deterministic reduction used in the current trace loop. An existential receipt avoids introducing a separate moving fuel index or a second global budget invariant. No fuel monotonicity lemma is needed for this forward transport.

At terminal `.ok none`, success additionally excludes positive flow depth, pending directives, dangling-node failure and flow-value-indentation failure (`Scanner.lean:1251`–`:1276`). Merely reaching `.ok none` is weaker than the receipt. The candidate should preserve the existing terminal checks rather than treating receipt success as an independent grammar derivation.

**BF must carry a receipt for its current state too.** The original source grammar metadata may be frozen across a flow collection; the receipt itself advances at every flow step and again at the close. Keeping only a receipt about a saved opening-time state would not supply the required current-state success fact and would also invite the forbidden scanner snapshot representation.

## Which domain is actually restricted

| Domain | What is available |
|---|---|
| Arbitrary locally successful `scanNextToken` transition | No guarantee of later acceptance. The ownerless `-\n[a]: b` opening remains a valid negative control here. |
| Prefix of the specified accepted scan, obtained from its actual seed and transitions | A successful remaining-loop receipt can be carried by deterministic inversion. |
| Arbitrary state with a successful remaining-loop receipt | Future acceptance only; receipt alone does not prove that this state was reached from this input's seed, that its past source context is correct, or that a semantic frame exists. |

The later-refused control cannot inhabit the proposed successful-run B, because its deterministic continuation reaches the scanner refusal rather than successful termination. It must remain recorded as a refutation of the broader raw-prefix ownership claim; restricting the accepted-run invariant does not erase or reinterpret it.

A receipt is a necessary domain restriction here, not a substitute for the original parent/opening/history certificate. In particular, it does not automatically prove a key was consumed at a later colon, that all marks have owners, or that the old detector covers all accepted source contexts. The earlier same-width-return detector counterexample is itself accepted and therefore remains inside this candidate domain.

## Circularity and universal gap fields

There is no circularity in using an operational scan equation to prove a semantic trace: `scan`/`scanLoop` do not call `TraceOf`, B or the semantic frame family. Inverting their success to exclude a later refusal is independent evidence. Circularity would arise if receipt/frame production invoked the desired `scan_trace` conclusion, an unproved equivalent source-language assertion, or the very same unpaid frame preservation being justified.

The arbitrary-sc quantifiers still matter. Even when g is assembled using one accepted `(input, tokens, h)`, its block/open/flow/close fields must hold for **every** state satisfying their B/BF premises. It is not valid to infer that an arbitrary such sc lies on the selected seed run solely from the receipt. Any needed past alignment must come from the supplied semantic frame, existing depth/flow facts, or an explicitly justified state property.

Also inspect the field-specific assumptions when designing BF: `g.flowStep` receives BF plus the step/depth equations, not `FlowInv` or `ScanBundle`; `g.flowClose` receives the output `Depth0`, but no input `Depth0`. A BF-preservation argument must therefore carry the scanner-side facts it actually needs rather than silently borrowing facts only available in the enclosing loop. This is an existing API constraint, not evidence that the proposed domain is impossible.

## Rule 8/index assessment

The binding rule (`Blueprint/06-discipline.md:241`–`:281`) admits source positions, Prop obligations and projections of the current scanner state. The comment at `StreamBridge.lean:2485`–`:2489` compresses that discipline by calling B/BF scanner-state projections; simply having the type `ScannerState → Prop` does not automatically validate every nested index.

The receipt as a state-indexed Prop is compatible with the obligation category: its fuel is an existential witness of the actual operational equation, not a separately stored open-time scanner state or newly invented control register. The final token array can remain the fixed existing theorem output parameter, tied to h; there is no need to store another output snapshot in the moving invariant. The existential fuel should stay inside the receipt rather than becoming an unrelated mutable proof-side index.

The original parent/opening/history can likewise be represented by actual surface coordinates and grammar/continuation obligations. The existing `MapPrefix` is such a grammar proposition, not a new history datatype. **However**, an independently chosen `List Nat` of frame columns, a mirrored stack-kind array, or an `Option ScannerState` opening snapshot remains a Rule 8 issue even when hidden beneath an existential or a successful-run predicate. Frame columns must be tied to the relevant current scanner projections/domain; source positions and grammar obligations need their actual alignment proofs. This candidate has no inherent Rule 8 obstruction, but its unspecified frame representation is not yet certified compliant.

## Existing evidence that makes the domain natural

| Existing source | Relevant behavior and limit |
|---|---|
| `StreamBridge.ScanBundle.step`, `StreamBridge.lean:1591`–`:1614` | Ten actual scanner invariants already move through any successful next step; they need not be reproved from future acceptance. |
| `StreamBridge.scanLoop_trace_of_gap`, `:2515`–`:2547` | Already inverts successful runs and carries the residual successful equation to the successor. This is the closest receipt-transport precedent. |
| `EmitterScannability/ScannerAcceptance.lean:332`–`:357` | `scanLoop_step_eq` composes a successful successor loop backwards through a successful step; `scanLoop_fuel_mono` preserves the same output at larger fuel. The proposed successor transport is the direct inverse reduction, not a new scanner behavior. |
| `ScannerPlainScalarValid.lean:1327`–`:1350`, `:5596`–`:5632` | Existing accepted-loop inductions combine lexical invariants with scan success, threading them to the successor and extracting terminal checks. They do not supply block source frames. |
| `DirectiveRuns.lean:1619`–`:1651`, `:1681`–`:1705` | `DirInv_scanLoop` and `scan_inv` already consume the actual scan-success receipt alongside seeded/preserved lexical state. |
| `TagShape.lean:557` and `DocStartLiveInv.lean:1658` | Further output consequences are proved from successful loops plus genuine lexical invariants, rather than from all raw reached prefixes. |

These precedents support the operational domain choice; none is a theorem that every accepted prefix has the proposed retained semantic frame. No lexical receipt fact automatically closes the event-indexed trace obligation.

## Status and smallest useful next check

WARRANTED by the inspected contracts: using the existing successful-scan premise to seed a genuine receipt does not strengthen the final scanner-success-to-trace antecedent; the receipt transports by the existing recursive definition; a receipt conjunction repairs the implication-only domain mismatch.

CANDIDATE: a concrete B/BF containing those receipts and the required retained source family, with all five gap fields and Rule 8 alignment proved. B/BF, the R2 roots, accepted-run owner coverage and the universal event trace remain OPEN.

The smallest useful next check is to write the candidate B/BF signatures and check one block/open field against its exact inputs, without adding a trace premise: identify where the current receipt is eliminated, where the original parent/history is obtained, and which scanner projection supplies every frame index. That would test whether this domain design exposes the remaining semantic obligation cleanly before a full invariant campaign.

No source edit, new proof development, Lean execution, broad build or repository/index/HEAD mutation was performed. Only this requested review report was written.

Reviewed source hashes:

- `StreamBridge.lean`: `405d87fd71036d6ead5dde8b1827655a3b5bffc80374f698a166ecee9d53067f`.
- `Converse.lean`: `9f22d52a99361a322da26d4e7a6cd210cbe8ce048f73f0016c4af684b6d6efd1`.
- `Scanner.lean`: `f1acc134d8a498ff333935cdfdf346096d6c563f2ea71c6b692c783295845b43`.
- `Blueprint/06-discipline.md`: `a2adf8f9c482a21c7dd02e0fd2b1abdd9b73f7a1b7c50ca810fe869dc15db94a`.
