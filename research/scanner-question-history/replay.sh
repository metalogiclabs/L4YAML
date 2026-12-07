#!/usr/bin/env bash
set -Eeuo pipefail
question_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
question_root=$(git -C "$question_record" rev-parse --show-toplevel)
cd "$question_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
question_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$question_owner" HEAD
git diff --exit-code "$question_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$question_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-history-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-sequence-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
question_run=$(mktemp -d /tmp/l4yaml-item570-question-history.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$question_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$question_run/source-identity.txt"
printf '%s\n' "$question_owner" > "$question_run/owner.txt"
lean --version > "$question_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$question_run/production-build.log" 2>&1
question_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$question_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$question_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$question_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$question_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$question_base_path" lean --run research/scanner-sequence-ownership/SequenceControl.lean > "$question_run/control-sequence-before-proofs.log" 2>&1
LEAN_PATH="$question_base_path" lean --run research/scanner-history-ownership/HistoryControl.lean > "$question_run/control-history-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$question_run/"
cp research/scanner-prefix-ownership/*.lean "$question_run/"
cp research/scanner-sequence-ownership/*.lean "$question_run/"
LEAN_PATH="$question_base_path" lean --run "$question_record/QuestionHistoryControl.lean" > "$question_run/control-question-history-before-proofs.log" 2>&1
cp research/scanner-history-ownership/*.lean "$question_run/"
cp "$question_record"/*.lean "$question_run/"
export LEAN_PATH="$question_base_path:$question_run"
for question_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER research/scanner-sequence-ownership/ORDER research/scanner-history-ownership/ORDER "$question_record/ORDER"; do
  while IFS= read -r question_module; do
    (cd "$question_run" && lean -o "$question_module.olean" "$question_module.lean" > "$question_module.log" 2>&1)
  done < "$question_order"
done
(
  cd "$question_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 completed-history existing-row question production passed; logs: %s\n' "$question_run"
