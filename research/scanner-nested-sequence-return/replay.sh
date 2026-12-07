#!/usr/bin/env bash
set -Eeuo pipefail
nested_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cycle_record=$(dirname "$nested_record")/scanner-original-sequence-continuation
family_record=$(dirname "$cycle_record")/scanner-completed-owner-family
flow_record=$(dirname "$family_record")/scanner-original-flow-retention
physical_record=$(dirname "$flow_record")/scanner-colon-physical-source
coupled_record=$(dirname "$physical_record")/scanner-paired-original-retention
value_record=$(dirname "$coupled_record")/scanner-value-after-colon
original_record=$(dirname "$value_record")/scanner-original-return-context
sequence_record=$(dirname "$original_record")/scanner-paired-sequence-source
same_record=$(dirname "$sequence_record")/scanner-question-same-row
geometry_record=$(dirname "$same_record")/scanner-question-opening-geometry
paired_record=$(dirname "$geometry_record")/scanner-paired-map-source
origin_record=$(dirname "$paired_record")/scanner-opening-key-line
fresh_record=$(dirname "$origin_record")/scanner-fresh-empty-return
return_record=$(dirname "$fresh_record")/scanner-runtime-key-return
return_root=$(git -C "$return_record" rev-parse --show-toplevel)
cd "$return_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
return_owner=ba237e35659923514a433f6ca88027370689eaff
return_previous=3e54257d90091602b9f558e0e74a42d5c5aec4a2
return_parallel=3647c097f709368390bf6ed0edf19d8a3a4a4bd8
git merge-base --is-ancestor "$return_previous" HEAD
git diff --exit-code "$return_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code 719ac59654da2e7b83a6f949b862f095261e68fc -- research/scanner-opening-key-line/OpeningLineControl.lean research/scanner-opening-key-line/control-before-proofs.txt
git diff --exit-code d78e6c137604ddab0698cb9fb08577ff9c748a22 -- research/scanner-original-return-context/AncestorReturnControl.lean research/scanner-original-return-context/control-before-proofs.txt research/scanner-original-return-context/QuestionOriginChainControl.lean research/scanner-original-return-context/question-chain-control-before-proofs.txt
git diff --exit-code 5d6c33fd -- research/scanner-value-after-colon/ValueAfterColonControl.lean research/scanner-value-after-colon/control-before-proofs.txt
git diff --exit-code 7564c38272dfb7680dd87b57e2b6c575babfcded -- research ':(exclude)research/scanner-nested-sequence-return/**'
git diff --exit-code f63d5edeb1653e854892ce685ed9b57ca6c30d71 -- research/scanner-nested-sequence-return/NestedSequenceControl.lean research/scanner-nested-sequence-return/control-before-proofs.txt
git diff --exit-code 2ae2b92e16b472f64b98e8a2000d4634a012f943 -- research/scanner-nested-sequence-return/EmptySequenceControl.lean research/scanner-nested-sequence-return/empty-control-before-proofs.txt
git diff --exit-code e40f789774e7e86a3184246ca8bdd3cf1d8e0009 -- research/scanner-nested-sequence-return/MixedSequenceMapControl.lean research/scanner-nested-sequence-return/mixed-control-before-proofs.txt
git diff --exit-code 64c68dbaf930848f8eff04b5b6c77ebb26714f22 -- research/scanner-nested-sequence-return/ImplicitSequenceMapControl.lean research/scanner-nested-sequence-return/implicit-control-before-proofs.txt
git diff --exit-code 9df83f30bf81620dc93abfcaf5777a561ad2e8dc -- research/scanner-nested-sequence-return/ImplicitFlowEventControl.lean research/scanner-nested-sequence-return/implicit-flow-event-control-before-proofs.txt
git diff --exit-code 43c99f723bffd2ef93cebd027775c4ffcc44855e -- research/scanner-nested-sequence-return/ActualFlowCloseControl.lean research/scanner-nested-sequence-return/actual-close-control-before-proofs.txt
(cd "$nested_record" && sha256sum --strict -c SHA256SUMS)
git diff --exit-code 7fc59066e777915f10b820f9e0351531e1d872f1 -- research/scanner-original-sequence-continuation/SequenceContinueControl.lean research/scanner-original-sequence-continuation/control-before-proofs.txt
(cd "$cycle_record" && sha256sum --strict -c SHA256SUMS)
git diff --exit-code 1af7c3f5e899bf10df028a0d1394eea745e579ff -- research/scanner-colon-physical-source/ColonPhysicalControl.lean research/scanner-colon-physical-source/control-before-proofs.txt
git diff --exit-code 54287b8a658c854c89194fc64ebc9442ae1f02fb -- research/scanner-original-flow-retention/OriginalFlowControl.lean research/scanner-original-flow-retention/control-before-proofs.txt
git diff --exit-code 1af8308d6bb04ff40fcc9fa46a40374ad7960e34 -- research/scanner-completed-owner-family/CommonFamilyControl.lean research/scanner-completed-owner-family/control-before-chain-proofs.txt
(cd "$family_record" && sha256sum --strict -c SHA256SUMS)
(cd "$flow_record" && sha256sum --strict -c SHA256SUMS)
(cd "$physical_record" && sha256sum --strict -c SHA256SUMS)
(cd "$coupled_record" && sha256sum --strict -c SHA256SUMS)
(cd "$value_record" && sha256sum --strict -c SHA256SUMS)
(cd "$original_record" && sha256sum --strict -c SHA256SUMS)
(cd "$sequence_record" && sha256sum --strict -c SHA256SUMS)
git diff --exit-code b4d40112edcf2c7ccf69e59dc5d1d5b294208332 -- research/scanner-question-same-row/SameRowControl.lean research/scanner-question-same-row/control-before-proofs.txt
(cd "$same_record" && sha256sum --strict -c SHA256SUMS)
(cd "$geometry_record" && sha256sum --strict -c SHA256SUMS)
(cd "$paired_record" && sha256sum --strict -c SHA256SUMS)
(cd "$origin_record" && sha256sum --strict -c SHA256SUMS)
(cd "$fresh_record" && sha256sum --strict -c SHA256SUMS)
command -v grep >/dev/null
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
return_run=$(mktemp -d /tmp/l4yaml-item576-nested-sequence.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$return_run"' EXIT
mkdir -p "$return_run/prior" "$return_run/runtime" "$return_run/bridge" "$return_run/fresh" "$return_run/origin" "$return_run/paired" "$return_run/geometry" "$return_run/same" "$return_run/sequence" "$return_run/original" "$return_run/value" "$return_run/coupled" "$return_run/physical" "$return_run/flow" "$return_run/family" "$return_run/cycle" "$return_run/nested"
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
return_controls=(research/scanner-nested-sequence-return/GeneralValueControl.lean research/scanner-nested-sequence-return/FlowValueControl.lean research/scanner-nested-sequence-return/ActualFlowCloseControl.lean research/scanner-nested-sequence-return/ImplicitFlowEventControl.lean research/scanner-nested-sequence-return/ImplicitSequenceMapControl.lean research/scanner-nested-sequence-return/MixedSequenceMapControl.lean research/scanner-nested-sequence-return/EmptySequenceControl.lean research/scanner-nested-sequence-return/NestedSequenceControl.lean research/scanner-original-sequence-continuation/SequenceContinueControl.lean research/scanner-completed-owner-family/CommonFamilyControl.lean research/scanner-original-flow-retention/OriginalFlowControl.lean research/scanner-colon-physical-source/ColonPhysicalControl.lean research/scanner-value-after-colon/ValueAfterColonControl.lean research/scanner-original-return-context/AncestorReturnControl.lean research/scanner-original-return-context/QuestionOriginChainControl.lean research/scanner-paired-sequence-source/PairedSequenceControl.lean research/scanner-paired-sequence-source/OwnedSequenceControl.lean research/scanner-question-same-row/SameRowControl.lean research/scanner-question-opening-geometry/QuestionGeometryControl.lean research/scanner-paired-map-source/PairedSourceControl.lean research/scanner-opening-key-line/OpeningLineControl.lean research/scanner-fresh-empty-return/FreshEmptyControl.lean research/scanner-current-ownership/RebuiltOwnerControl.lean research/scanner-prefix-ownership/PrefixControl.lean research/scanner-sequence-ownership/SequenceControl.lean research/scanner-history-ownership/HistoryControl.lean research/scanner-question-history/QuestionHistoryControl.lean research/scanner-implicit-key-route/ImplicitKeyRouteControl.lean research/scanner-flow-motion/FlowMotionControl.lean research/scanner-executed-key-route/ExecutedKeyRouteControl.lean research/scanner-trace-key-conversion/TraceKeyConversionControl.lean)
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
cp "$fresh_record/"*.lean "$fresh_record/ORDER" "$fresh_record/README.md" "$fresh_record/SHA256SUMS" "$fresh_record/replay.sh" "$return_run/fresh/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh"
while IFS= read -r return_module; do
  (cd "$return_run/fresh" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$fresh_record/ORDER"
cp "$origin_record/"*.lean "$origin_record/ORDER" "$origin_record/README.md" "$origin_record/SHA256SUMS" "$origin_record/replay.sh" "$origin_record/control-before-proofs.txt" "$return_run/origin/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin"
while IFS= read -r return_module; do
  (cd "$return_run/origin" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$origin_record/ORDER"
cp "$paired_record/"*.lean "$paired_record/ORDER" "$paired_record/README.md" "$paired_record/SHA256SUMS" "$paired_record/replay.sh" "$paired_record/control-before-proofs.txt" "$return_run/paired/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin:$return_run/paired"
while IFS= read -r return_module; do
  (cd "$return_run/paired" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$paired_record/ORDER"
cp "$geometry_record/"*.lean "$geometry_record/ORDER" "$geometry_record/README.md" "$geometry_record/SHA256SUMS" "$geometry_record/replay.sh" "$geometry_record/control-before-proofs.txt" "$geometry_record/rejected-unconditional-push.log" "$return_run/geometry/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin:$return_run/paired:$return_run/geometry"
while IFS= read -r return_module; do
  (cd "$return_run/geometry" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$geometry_record/ORDER"
cp "$same_record/"*.lean "$same_record/ORDER" "$same_record/README.md" "$same_record/SHA256SUMS" "$same_record/replay.sh" "$same_record/control-before-proofs.txt" "$return_run/same/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin:$return_run/paired:$return_run/geometry:$return_run/same"
while IFS= read -r return_module; do
  (cd "$return_run/same" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$same_record/ORDER"
cp "$sequence_record/"*.lean "$sequence_record/ORDER" "$sequence_record/README.md" "$sequence_record/SHA256SUMS" "$sequence_record/replay.sh" "$sequence_record/control-before-proofs.txt" "$sequence_record/owned-control-before-fixtures.txt" "$sequence_record/rejected-bound-dependent-replay.txt" "$return_run/sequence/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin:$return_run/paired:$return_run/geometry:$return_run/same:$return_run/sequence"
while IFS= read -r return_module; do
  (cd "$return_run/sequence" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$sequence_record/ORDER"
cp "$original_record/"*.lean "$original_record/ORDER" "$original_record/README.md" "$original_record/SHA256SUMS" "$original_record/replay.sh" "$original_record/replay-local.sh" "$original_record/"*.txt "$return_run/original/"
export LEAN_PATH="$return_base:$return_run/prior:$return_run/runtime:$return_run/bridge:$return_run/fresh:$return_run/origin:$return_run/paired:$return_run/geometry:$return_run/same:$return_run/sequence:$return_run/original"
while IFS= read -r return_module; do
  (cd "$return_run/original" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$original_record/ORDER"
cp "$value_record/"*.lean "$value_record/ORDER" "$value_record/README.md" "$value_record/SHA256SUMS" "$value_record/replay.sh" "$value_record/replay-local.sh" "$value_record/"*.txt "$return_run/value/"
export LEAN_PATH="$LEAN_PATH:$return_run/value"
while IFS= read -r return_module; do
  (cd "$return_run/value" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$value_record/ORDER"
cp "$coupled_record/"*.lean "$coupled_record/ORDER" "$coupled_record/README.md" "$coupled_record/SHA256SUMS" "$coupled_record/replay.sh" "$coupled_record/"*.txt "$return_run/coupled/"
export LEAN_PATH="$LEAN_PATH:$return_run/coupled"
while IFS= read -r return_module; do
  (cd "$return_run/coupled" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$coupled_record/ORDER"
cp "$physical_record/"*.lean "$physical_record/ORDER" "$physical_record/README.md" "$physical_record/SHA256SUMS" "$physical_record/replay.sh" "$physical_record/"*.txt "$return_run/physical/"
export LEAN_PATH="$LEAN_PATH:$return_run/physical"
while IFS= read -r return_module; do
  (cd "$return_run/physical" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$physical_record/ORDER"
cp "$flow_record/"*.lean "$flow_record/ORDER" "$flow_record/README.md" "$flow_record/SHA256SUMS" "$flow_record/replay.sh" "$flow_record/"*.txt "$return_run/flow/"
export LEAN_PATH="$LEAN_PATH:$return_run/flow"
while IFS= read -r return_module; do
  (cd "$return_run/flow" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$flow_record/ORDER"
cp "$family_record/"*.lean "$family_record/ORDER" "$family_record/README.md" "$family_record/SHA256SUMS" "$family_record/replay.sh" "$family_record/"*.txt "$return_run/family/"
export LEAN_PATH="$LEAN_PATH:$return_run/family"
while IFS= read -r return_module; do
  (cd "$return_run/family" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$family_record/ORDER"
cp "$cycle_record/"*.lean "$cycle_record/ORDER" "$cycle_record/README.md" "$cycle_record/SHA256SUMS" "$cycle_record/replay.sh" "$cycle_record/"*.txt "$return_run/cycle/"
export LEAN_PATH="$LEAN_PATH:$return_run/cycle"
while IFS= read -r return_module; do
  (cd "$return_run/cycle" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$cycle_record/ORDER"
cp "$nested_record/"*.lean "$nested_record/ORDER" "$nested_record/README.md" "$nested_record/SHA256SUMS" "$nested_record/replay.sh" "$nested_record/"*.txt "$return_run/nested/"
export LEAN_PATH="$LEAN_PATH:$return_run/nested"
while IFS= read -r return_module; do
  (cd "$return_run/nested" && lean -o "$return_module.olean" "$return_module.lean" > "$return_module.log" 2>&1)
done < "$nested_record/ORDER"
if grep -En 'error[:(]|sorryAx|declaration uses .sorry'  "$return_run"/*.log "$return_run/prior"/*.log "$return_run/runtime"/*.log "$return_run/bridge"/*.log "$return_run/fresh"/*.log "$return_run/origin"/*.log "$return_run/paired"/*.log "$return_run/geometry"/ActualQuestion*.log "$return_run/same"/*.log "$return_run/sequence"/*.log "$return_run/original"/*.log "$return_run/value"/*.log "$return_run/coupled"/*.log "$return_run/physical"/*.log "$return_run/flow"/*.log "$return_run/family"/*.log "$return_run/cycle"/*.log "$return_run/nested"/*.log > "$return_run/diagnostic-exclusion.log"; then
  cat "$return_run/diagnostic-exclusion.log"; exit 1
else
  test "$?" -eq 1
fi
printf 'Required diagnostic filter executed successfully: no error/sorry diagnostics\n' > "$return_run/diagnostic-exclusion.log"
(cd "$return_run" && find . -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.sha256' -o -name '*.bundle' -o -name '*.md' -o -name '*.sh' -o -name ORDER -o -name SHA256SUMS \) ! -name MANIFEST.sha256 ! -name integrity.log -print0 | sort -z | xargs -0 sha256sum > MANIFEST.sha256)
(cd "$return_run" && sha256sum --strict -c MANIFEST.sha256 > integrity.log)
printf 'Fresh item576 replay with original enclosing sequence source/context through actual nested repeated items and real dedented return PASS: %s\n' "$return_run"
