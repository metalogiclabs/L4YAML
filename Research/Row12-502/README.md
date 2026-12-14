# Scanner proof checks on #502

Base [f71d9ab4](https://github.com/nasa-jpl/L4YAML/commit/f71d9ab459c0d1573c66b66e04261e42f798a18b). These are independent fork runs. The proposed descriptions below refer to the exact commits tested. NASA-JPL's workflows and merge decisions are separate.

| Change | PR head | Native checks passed | Theorems audited | Fork run |
|---|---|---:|---:|---|
| [EOF](PR-475.md) | [#475](https://github.com/nasa-jpl/L4YAML/pull/475) · `563ba9de` | 67,771 | 17,399 | [49177915535](https://github.com/metalogiclabs/L4YAML/actions/runs/49177915535) |
| [Value continuation](PR-498.md) | [#498](https://github.com/nasa-jpl/L4YAML/pull/498) · `48f61451` | 67,768 | 17,402 | [49175746295](https://github.com/metalogiclabs/L4YAML/actions/runs/49175746295) · [bindings](https://github.com/metalogiclabs/L4YAML/actions/runs/49176285609) |
| [Flow-key close and colon](PR-499.md) | [#499](https://github.com/nasa-jpl/L4YAML/pull/499) · `95c7e1cc` | 67,768 | 17,417 | [49175897095](https://github.com/metalogiclabs/L4YAML/actions/runs/49175897095) |

Each run reported 733/733 axiom replays, zero unvalidated axioms and zero sorries. The same tests recur in these totals. The YAML suite had 869 passes, 0 failures and 151 skips. The event score remained 347/358.

## A complete input through two proofs

[FlowEOF.lean](FlowEOF.lean) proves `TraceOf input (tokenEvents ts)` from the root flow-key checks, the colon and immediate scanner EOF checks, and `scan input = .ok ts`. The length of the interior is a parameter. It assumes neither a `ScanTraceGap` instance nor an equality with the final grammar events. The example with an anchor and an alias instantiates the existential result.

Five positive checks cover an empty sequence, Unicode with a trailing comment, nesting, a mapping and an alias. A line break and a nonempty value fall outside these checks. A failed check is not a claim of invalid YAML.

[The replay](https://github.com/metalogiclabs/L4YAML/actions/runs/49180050344) ran on [af508e07](https://github.com/metalogiclabs/L4YAML/commit/af508e07d356281a630bdac59c86a5cfa0a4f12a), combining #499 and #475. [The initial harness](https://github.com/metalogiclabs/L4YAML/actions/runs/49177918179) failed to simplify the directive test. The replay unfolds `post` on the same source tree. The four EOF lemmas use only the standard three axioms. The complete trace inherits native decisions from existing proofs. Both profiles are printed in the run.

From the root of this evidence commit, with the pinned toolchain and submodules available, run

```sh
lake build Tests.AdversarialInstantiation
lake env lean Research/Row12-502/FlowEOF.lean
```

The general theorem still needs a common pair of block and frozen-flow invariants for `seed`, `block`, `flowOpen`, `flowStep` and `flowClose`.
