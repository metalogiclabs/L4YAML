# Native Python membership sensitivity experiment

This isolated fork experiment is rooted at upstream
651e30be46552003c4f5b9ac20c95239fb149bc7 (Lean 4.36.0).
It does not change the upstream claim catalogue or commit a production regression.

## Question and predictions (declared before execution)

Does the existing native Python test suite reject a regression confined to
YamlValue.__contains__, where length-aware lookup is replaced with the legacy
NUL-terminated C entry point?

- P1: all unchanged Python package and Python FFI cases pass on the baseline.
- P2: those same cases also pass on the controlled mutant.
- P3: separate native controls expose both an absent NUL key incorrectly reported
  present when its prefix exists, and a present NUL key incorrectly reported absent
  when its prefix is missing. Ordinary absence and positive prefix-decoy membership
  remain correct.
- P4: restoring the original source makes every control pass again.

P2 is a prediction, not a claim. If the existing suite detects the mutant, the
result is ALREADY_COVERED. Missing libraries, skipped tests, import errors,
different test rosters, unexpected failing controls, or incomplete runs do not
establish the proposed gap.

## Execution and verification boundary

The workflow builds L4YAML and the native C library once using the repository's
unchanged toolchain and dependency pins. It invokes both existing Python suites
unchanged, with a fixed Python import path and native library path. The additional
controls live outside their discovery paths.

The mutation patch changes only __contains__; indexing, the C library and all
upstream tests stay fixed. Separate fresh processes and JUnit XML capture every
reading. The runner rejects all skips/errors, compares the full existing-case
rosters, checks the exact two expected control failures, restores source bytes,
compares source and native-library hashes, and repeats the new controls after
restoration. Python's integer-string limit is set to 4300 to satisfy the existing
native numeric test prerequisites.

Run after building ffi/out/libl4yaml.so and installing pytest and xmlstarlet:

    bash experiments/mathgraph-membership/run.sh

Scope is the existing native Python package and Python FFI suites, not full
upstream CI, formal verification of the Python binding, autonomous discovery, or
maintainer adoption. This deliberately introduced regression is not evidence of
a current production bug.

## Evidence

The GitHub Actions run retains each log, JUnit file, test roster, source and native
hash, the applied mutation and RESULT.md in mathgraph-membership-evidence.

Measured result: **GAP_DEMONSTRATED**. All 270 existing cases passed both before
and after the controlled mutation; the two new discriminating cases failed only
under mutation. All five controls passed after exact source restoration.
See [the verified result](RESULT.md) and [the preserved evidence archive](results/evidence.zip).

