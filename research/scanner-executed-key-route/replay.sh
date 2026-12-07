#!/usr/bin/env bash
set -Eeuo pipefail
key_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
key_root=$(git -C "$key_record" rev-parse --show-toplevel)
cd "$key_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
key_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$key_owner" HEAD
git diff --exit-code "$key_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$key_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-flow-motion && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-question-history && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-implicit-key-route && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-history-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-sequence-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
key_run=$(mktemp -d /tmp/l4yaml-item570-executed-key.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$key_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$key_run/source-identity.txt"
printf '%s\n' "$key_owner" > "$key_run/owner.txt"
lean --version > "$key_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$key_run/production-build.log" 2>&1
key_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$key_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$key_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$key_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$key_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$key_base_path" lean --run research/scanner-sequence-ownership/SequenceControl.lean > "$key_run/control-sequence-before-proofs.log" 2>&1
LEAN_PATH="$key_base_path" lean --run research/scanner-history-ownership/HistoryControl.lean > "$key_run/control-history-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$key_run/"
cp research/scanner-prefix-ownership/*.lean "$key_run/"
cp research/scanner-sequence-ownership/*.lean "$key_run/"
LEAN_PATH="$key_base_path" lean --run research/scanner-question-history/QuestionHistoryControl.lean > "$key_run/control-question-history-before-proofs.log" 2>&1
cp research/scanner-history-ownership/*.lean "$key_run/"
LEAN_PATH="$key_base_path" lean --run research/scanner-implicit-key-route/ImplicitKeyRouteControl.lean > "$key_run/control-inline-key-before-proofs.log" 2>&1
LEAN_PATH="$key_base_path" lean --run research/scanner-flow-motion/FlowMotionControl.lean > "$key_run/control-motion-before-proofs.log" 2>&1
cp research/scanner-question-history/*.lean "$key_run/"
cp research/scanner-implicit-key-route/*.lean "$key_run/"
LEAN_PATH="$key_base_path" lean --run "$key_record/ExecutedKeyRouteControl.lean" > "$key_run/control-executed-key-before-proofs.log" 2>&1
cp research/scanner-flow-motion/*.lean "$key_run/"
cp "$key_record"/*.lean "$key_run/"
export LEAN_PATH="$key_base_path:$key_run"
for key_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER research/scanner-sequence-ownership/ORDER research/scanner-history-ownership/ORDER research/scanner-question-history/ORDER research/scanner-implicit-key-route/ORDER research/scanner-flow-motion/ORDER "$key_record/ORDER"; do
  while IFS= read -r key_module; do
    (cd "$key_run" && lean -o "$key_module.olean" "$key_module.lean" > "$key_module.log" 2>&1)
  done < "$key_order"
done
(
  cd "$key_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 execution-derived under-run outer route and original-source opening passed; logs: %s\n' "$key_run"
