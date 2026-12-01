#!/usr/bin/env bash
# Bounded native experiment; no production implementation is committed.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
upstream=651e30be46552003c4f5b9ac20c95239fb149bc7
experiment=experiments/mathgraph-membership
out="$PWD/evidence"
mkdir -p "$out"
export MATHGRAPH_SOURCE_ROOT="$PWD"
export PYTHONPATH="$PWD/python"
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
export PYTHONINTMAXSTRDIGITS=4300
export L4YAML_LIB="$PWD/ffi/out/libl4yaml.so"
export LD_LIBRARY_PATH="$PWD/ffi/out:$(lean --print-prefix)/lib/lean"
test -f "$L4YAML_LIB"
git merge-base --is-ancestor "$upstream" HEAD
git diff --exit-code "$upstream" HEAD -- python Tests L4YAML ffi lean-toolchain lakefile.lean lake-manifest.json
git diff --exit-code
git rev-parse HEAD > "$out/harness-commit.txt"
printf '%s\n' "$upstream" > "$out/upstream-commit.txt"
git ls-files -z python Tests/test_python_ffi.py Tests/conftest.py |
    xargs -0 sha256sum > "$out/original-python.sha256"
sha256sum "$L4YAML_LIB" > "$out/native-library.sha256"
cp python/l4yaml/types.py "$out/types.original.py"
sha256sum python/l4yaml/types.py > "$out/original-types.sha256"
restore() {
    cp "$out/types.original.py" python/l4yaml/types.py
}
trap restore EXIT
printf 'reading\texit\ttests\tfailures\terrors\tskipped\tseconds\n' > "$out/readings.tsv"

# Each reading is a fresh process. XML errors/skips cannot count as a result.
run_reading() {
    local label=$1
    shift
    local started=$SECONDS
    local rc
    set +e
    python -m pytest -q -s --tb=short -o addopts= -o xfail_strict=true \
        "$@" --junitxml="$out/$label.xml" > "$out/$label.log" 2>&1
    rc=$?
    set -e
    printf '%s\n' "$rc" > "$out/$label.exit"
    tail -n 14 "$out/$label.log"
    test -s "$out/$label.xml"
    local tests failures errors skipped
    tests=$(xmlstarlet sel -t -v 'sum(//testsuite/@tests)' "$out/$label.xml")
    failures=$(xmlstarlet sel -t -v 'sum(//testsuite/@failures)' "$out/$label.xml")
    errors=$(xmlstarlet sel -t -v 'sum(//testsuite/@errors)' "$out/$label.xml")
    skipped=$(xmlstarlet sel -t -v 'sum(//testsuite/@skipped)' "$out/$label.xml")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$label" "$rc" "$tests" "$failures" "$errors" "$skipped" "$((SECONDS-started))" |
        tee -a "$out/readings.tsv"
    test "$tests" -gt 0
    test "$errors" -eq 0
    test "$skipped" -eq 0
    if test "$failures" -eq 0; then
        test "$rc" -eq 0
    else
        test "$rc" -eq 1
    fi
    xmlstarlet sel -t -m '//testcase' \
        -v 'concat(@classname,"::",@name)' -n "$out/$label.xml" |
        LC_ALL=C sort > "$out/$label.roster"
    if test "$failures" -gt 0; then
        xmlstarlet sel -t -m '//testcase[failure]' -v '@name' -n \
            "$out/$label.xml" | LC_ALL=C sort > "$out/$label.failed"
    else
        : > "$out/$label.failed"
    fi
}

run_reading baseline-existing python/tests/ Tests/test_python_ffi.py
test "$(cat "$out/baseline-existing.exit")" -eq 0
run_reading baseline-controls "$experiment/test_membership.py"
test "$(cat "$out/baseline-controls.exit")" -eq 0
test "$(wc -l < "$out/baseline-controls.roster")" -eq 5

# One method-only mutation, keeping the native library, indexing and tests fixed.
git apply --check "$experiment/revert-contains.patch"
git apply "$experiment/revert-contains.patch"
test "$(git diff --name-only)" = python/l4yaml/types.py
git diff --no-ext-diff --binary -- python/l4yaml/types.py > "$out/applied-mutation.patch"
sha256sum python/l4yaml/types.py > "$out/mutant-types.sha256"
test "$(cut -d ' ' -f1 "$out/mutant-types.sha256")" != \
     "$(cut -d ' ' -f1 "$out/original-types.sha256")"

run_reading mutant-existing python/tests/ Tests/test_python_ffi.py
cmp "$out/baseline-existing.roster" "$out/mutant-existing.roster"
run_reading mutant-controls "$experiment/test_membership.py"
cmp "$out/baseline-controls.roster" "$out/mutant-controls.roster"
printf '%s\n' \
    'test_membership[absent-nul-prefix-present]' \
    'test_membership[present-nul-prefix-absent]' |
    LC_ALL=C sort > "$out/predicted-failures.txt"
cmp "$out/predicted-failures.txt" "$out/mutant-controls.failed"
test "$(cat "$out/mutant-controls.exit")" -eq 1

restore
sha256sum -c "$out/original-types.sha256"
sha256sum -c "$out/native-library.sha256"
sha256sum -c "$out/original-python.sha256" > "$out/source-restoration.log"
git diff --exit-code
run_reading restored-controls "$experiment/test_membership.py"
test "$(cat "$out/restored-controls.exit")" -eq 0
cmp "$out/baseline-controls.roster" "$out/restored-controls.roster"
sha256sum -c "$out/native-library.sha256"
sha256sum python/l4yaml/types.py > "$out/restored-types.sha256"

if test "$(cat "$out/mutant-existing.exit")" -eq 0; then
    verdict=GAP_DEMONSTRATED
else
    verdict=ALREADY_COVERED
fi
printf '%s\n' "$verdict" | tee "$out/verdict.txt"
{
    printf '# MathGraph native membership experiment\n\n'
    printf 'Verdict: **%s**\n\n' "$verdict"
    printf 'Upstream: %s\n\nHarness: %s\n\n' "$upstream" "$(git rev-parse HEAD)"
    printf 'Scope: complete existing Python package and Python FFI test suites; five separate native controls. Not full upstream CI.\n\n'
    printf '| Reading | Exit | Tests | Failures | Errors | Skipped | Seconds |\n'
    printf '|---|---:|---:|---:|---:|---:|---:|\n'
    tail -n +2 "$out/readings.tsv" | while IFS=$'\t' read -r a b c d e f g; do
        printf '| %s | %s | %s | %s | %s | %s | %s |\n' "$a" "$b" "$c" "$d" "$e" "$f" "$g"
    done
    printf '\nMutation: only Python YamlValue.__contains__ uses legacy NUL-terminated lookup. Original implementation restored byte-for-byte; native library unchanged.\n'
    printf '\nA controlled mutation demonstrates test sensitivity; it is not a newly observed bug in the current implementation or evidence of autonomous discovery.\n'
} > "$out/RESULT.md"
cat "$out/RESULT.md"
if test -v GITHUB_STEP_SUMMARY; then
    cat "$out/RESULT.md" >> "$GITHUB_STEP_SUMMARY"
fi
(
    cd "$out"
    for evidence_file in ./*; do
        if test "$evidence_file" != ./SHA256SUMS; then
            sha256sum "$evidence_file"
        fi
    done > SHA256SUMS
)

