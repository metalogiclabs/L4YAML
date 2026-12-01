# Native membership coverage gap — measured result

Status: **WARRANTED within the declared Python test boundary.**

On [upstream 651e30be46552003c4f5b9ac20c95239fb149bc7](https://github.com/nasa-jpl/L4YAML/commit/651e30be46552003c4f5b9ac20c95239fb149bc7), the complete existing Python package and Python FFI test suites passed after a deliberate regression confined to `YamlValue.__contains__`. Two additional native membership cases detected that regression. Restoring the original source restored all controls to passing.

## Measurements

[Successful hosted run](https://github.com/metalogiclabs/L4YAML/actions/runs/46743029802/job/142985054994), measured with [predeclared harness d2bdadead9a5af3cdacb72cc9449efb5a7df7dd9](https://github.com/metalogiclabs/L4YAML/commit/d2bdadead9a5af3cdacb72cc9449efb5a7df7dd9).

| Reading | Passed | Failed | Errors | Skipped |
|---|---:|---:|---:|---:|
| Original Python and FFI suites, original implementation | 270 | 0 | 0 | 0 |
| Additional controls, original implementation | 5 | 0 | 0 | 0 |
| Original Python and FFI suites, mutated membership | 270 | 0 | 0 | 0 |
| Additional controls, mutated membership | 3 | 2 | 0 | 0 |
| Additional controls, restored implementation | 5 | 0 | 0 | 0 |

The 270 cases comprise 192 Python package cases and 78 FFI cases. Both original-suite rosters are byte-identical. The five separate controls comprise four membership cases and one runtime identity check. Existing unittest subTest loops execute within their containing cases; they are not additional independently reported cases in this run.

## Exact counterexamples

Here `\0` denotes an embedded NUL character in a parsed key, not a literal backslash followed by zero.

| Keys in the parsed mapping | Membership query | Required result | Original | Mutated |
|---|---|---|---|---|
| `a`, `a\0b` | `a\0b` | true | true | true |
| `a`, `a\0b` | `a\0c` | false | false | **true** |
| `a\0b` only | `a\0b` | true | true | **false** |
| `a`, `a\0b` | `missing` | false | false | false |

The mutation replaces only the two call lines within `__contains__`: length-aware `l4yaml_value_lookup_bytes(handle, key_bytes, len(key_bytes))` becomes legacy `l4yaml_value_lookup(handle, key_bytes)`. Key encoding, handle release, indexing, native C code and all original tests remain unchanged. The legacy call truncates at NUL. Existing positive membership checks with a matching prefix can therefore pass for the wrong reason.

All four cases retained identical parsed-key lists and ordinary indexing results across original, mutated and restored readings. The two failing assertions isolate membership behavior.

## Evidence and reproducibility

The [exact original Actions archive](results/evidence.zip) is committed here to preserve all 44 entries beyond the hosted artifact retention period. It contains raw test logs, five JUnit files, case rosters, exit codes, the applied mutation, source and native hashes, restoration checks, toolchain versions, and native build logs.

- Archive SHA-256: `81c905b24e11baa6f83de8b78a205f3096fc81ae15bea707b65a33dcfac26a8f`.
- Hosted artifact: [15538169280](https://github.com/metalogiclabs/L4YAML/actions/runs/46743029802/artifacts/15538169280).
- Original/restored `types.py` SHA-256: `41d27ec52f402cd728c7bfa9f30d512acedea74d6b48e464b8c56134dbf6ad5e`.
- Mutated `types.py` SHA-256: `13a784d8c3b75eb069c260f3f854aaf786c2bf25361467ff8daa70393a499fbf`.
- Native library SHA-256: `f6ac2d4983759a82d4e34494f8ad096474e2bc9d52f44cbe3adeffb30a0fbffc`.
- Runtime: Lean 4.36.0 / compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Python 3.12.3, pytest 8.3.5, CMake 3.31.6, hosted Ubuntu 24.04.

Readback verified the archive digest and ZIP CRCs, all 43 manifest entries, exact XML outcomes and case identities, and equality of original/restored source hashes. The archived original source has Git blob `0d52faa0d83ea06afcb034e398cbe85bb8eb4c76`, matching the pinned upstream tree. The runner verified all 17 tracked Python/test source hashes after restoration and the same native-library hash before and after mutation.

## Interpretation and remaining residual

This demonstrates a concrete test coverage gap for one deliberately introduced Python membership regression. It does not establish a defect in the current implementation, full upstream CI qualification, a failure of the Lean proofs, automatic MathGraph discovery, or independent maintainer adoption.

The reusable experiment pattern is to check whether evidence for a caller-level claim rejects a targeted violation of that claim. Its usefulness beyond this selected mutation remains to be measured.

The smallest useful next change is to carry the two discriminating membership cases into the normal Python regression suite. A later prospective PR can test whether putting this sensitivity check in the development loop helps an independent maintainer.
