#!/usr/bin/env bash
set -Eeuo pipefail
return_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
return_root=$(git -C "$return_record" rev-parse --show-toplevel)
cd "$return_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
return_owner=4897b2b856dd04571e9300d8877ded5ba12f90e0
return_previous=3e54257d90091602b9f558e0e74a42d5c5aec4a2
return_parallel=3647c097f709368390bf6ed0edf19d8a3a4a4bd8
git merge-base --is-ancestor "$return_previous" HEAD
git diff --exit-code "$return_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code "$return_previous" -- research ':(exclude)research/scanner-runtime-key-return/**'
(cd "$return_record" && sha256sum --strict -c SHA256SUMS)
printf '%s  %s\n' 01d8583727e0874a6285d86de9f2d1d16f0ff01b041147c8357996f3c8b6f387 "$return_record/parallel-source.bundle" | sha256sum --strict -c
git bundle verify "$return_record/parallel-source.bundle"
git fetch "$return_record/parallel-source.bundle" refs/heads/research/imported-key-return-3647
test "$(git rev-parse FETCH_HEAD)" = "$return_parallel"
return_groups=(scanner-current-ownership scanner-prefix-ownership scanner-sequence-ownership scanner-history-ownership scanner-question-history scanner-implicit-key-route scanner-flow-motion scanner-executed-key-route scanner-trace-key-conversion)
for return_group in "${return_groups[@]}"; do
  git diff --exit-code "$return_parallel" HEAD -- "research/$return_group"
  (cd "research/$return_group" && sha256sum --strict -c SHA256SUMS)
done
return_run=$(mktemp -d /tmp/l4yaml-item574-key-return.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$return_run"' EXIT
mkdir -p "$return_run/prior" "$return_run/runtime" "$return_run/bridge"
git rev-parse HEAD HEAD^{tree} > "$return_run/source-identity.txt"
printf '%s\n' "$return_owner" > "$return_run/owner.txt"
printf '%s\n' "$return_parallel" > "$return_run/parallel-source.txt"
lean --version > "$return_run/lean-version.txt"
cp "$return_record/parallel-source.bundle" "$return_run/parallel-source.bundle"
while read -r return_hash return_file; do
  test "$return_file" = "$(basename "$return_file")"
  git show "$return_parallel:research/scanner-line-span/$return_file" > "$return_run/runtime/$return_file"
done < "$return_record/FROZEN_FILES.sha256"
cp "$return_record/FROZEN_FILES.sha256" "$return_run/runtime/FROZEN_FILES.sha256"
(cd "$return_run/runtime" && sha256sum --strict -c FROZEN_FILES.sha256 > frozen-integrity.log)
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$return_run/production-build.log" 2>&1
return_base=$(lake env printenv LEAN_PATH)
return_controls=(research/scanner-current-ownership/RebuiltOwnerControl.lean research/scanner-prefix-ownership/PrefixControl.lean research/scanner-sequence-ownership/SequenceControl.lean research/scanner-history-ownership/HistoryControl.lean research/scanner-question-history/QuestionHistoryControl.lean research/scanner-implicit-key-route/ImplicitKeyRouteControl.lean research/scanner-flow-motion/FlowMotionControl.lean research/scanner-executed-key-route/ExecutedKeyRouteControl.lean research/scanner-trace-key-conversion/TraceKeyConversionControl.lean)
for return_control in "${return_controls[@]}"; do
  return_name=$(basename "$return_control" .lean)
  LEAN_PATH="$return_base" lean --run "$return_control" > "$return_run/control-$return_name-before-proofs.log" 2>&1
done
for return_name in LineSpanControl KeyBoundaryControl; do
  LEAN_PATH="$return_base" lean --run "$return_run/runtime/$return_name.lean" > "$return_run/control-$return_name-before-proofs.log" 2>&1
done
for return_group in "${return_groups[@]}"; do cp "research/$return_group/"*.lean "$return_run/prior/"; done
export LEAN_PATH="$return_base:$return_run/prior"
for return_group in "${return_groups[@]}"; do
  while IFS= read -r return_module; do
    (cd "$return_run/prior" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
  done < "research/$return_group/ORDER"
done
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime"
while IFS= read -r return_module; do
  (cd "$return_run/runtime" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$return_run/runtime/ORDER"
for return_module in KeySnapshot SavedFramePath; do
  (cd "$return_run/runtime" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done
cp research/scanner-line-span/LineRead.lean "$return_run/bridge/"
cp "$return_record/"*.lean "$return_run/bridge/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge"
while IFS= read -r return_module; do
  (cd "$return_run/bridge" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$return_record/ORDER"
if rg -q 'error[:(]|sorryAx|declaration uses .sorry' "$return_run"/*.log "$return_run/prior"/*.log "$return_run/runtime"/*.log "$return_run/bridge"/*.log; then exit 1; fi
(cd "$return_run" && find . -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.sha256' -o -name '*.bundle' -o -name '*.md' \) ! -name MANIFEST.sha256 ! -name integrity.log -print0 | sort -z | xargs -0 sha256sum > MANIFEST.sha256)
(cd "$return_run" && sha256sum --strict -c MANIFEST.sha256 > integrity.log)
printf 'Fresh current-owner replay of exact parallel runtime/key return and qualified line-span reconciliation PASS: %s\n' "$return_run"
