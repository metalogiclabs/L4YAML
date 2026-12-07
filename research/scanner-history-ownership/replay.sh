#!/usr/bin/env bash
set -Eeuo pipefail
history_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
history_root=$(git -C "$history_record" rev-parse --show-toplevel)
cd "$history_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
history_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$history_owner" HEAD
git diff --exit-code "$history_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$history_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-sequence-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
history_run=$(mktemp -d /tmp/l4yaml-item570-history.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$history_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$history_run/source-identity.txt"
printf '%s\n' "$history_owner" > "$history_run/owner.txt"
lean --version > "$history_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$history_run/production-build.log" 2>&1
history_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$history_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$history_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$history_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$history_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$history_base_path" lean --run research/scanner-sequence-ownership/SequenceControl.lean > "$history_run/control-sequence-before-proofs.log" 2>&1
LEAN_PATH="$history_base_path" lean --run "$history_record/HistoryControl.lean" > "$history_run/control-history-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$history_run/"
cp research/scanner-prefix-ownership/*.lean "$history_run/"
cp research/scanner-sequence-ownership/*.lean "$history_run/"
cp "$history_record"/*.lean "$history_run/"
export LEAN_PATH="$history_base_path:$history_run"
for history_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER research/scanner-sequence-ownership/ORDER "$history_record/ORDER"; do
  while IFS= read -r history_module; do
    (cd "$history_run" && lean -o "$history_module.olean" "$history_module.lean" > "$history_module.log" 2>&1)
  done < "$history_order"
done
(
  cd "$history_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 nonempty-history source production passed; logs: %s\n' "$history_run"
