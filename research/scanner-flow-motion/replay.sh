#!/usr/bin/env bash
set -Eeuo pipefail
motion_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
motion_root=$(git -C "$motion_record" rev-parse --show-toplevel)
cd "$motion_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
motion_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$motion_owner" HEAD
git diff --exit-code "$motion_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$motion_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-question-history && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-implicit-key-route && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-history-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-sequence-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
motion_run=$(mktemp -d /tmp/l4yaml-item570-motion.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$motion_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$motion_run/source-identity.txt"
printf '%s\n' "$motion_owner" > "$motion_run/owner.txt"
lean --version > "$motion_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$motion_run/production-build.log" 2>&1
motion_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$motion_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$motion_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$motion_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$motion_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$motion_base_path" lean --run research/scanner-sequence-ownership/SequenceControl.lean > "$motion_run/control-sequence-before-proofs.log" 2>&1
LEAN_PATH="$motion_base_path" lean --run research/scanner-history-ownership/HistoryControl.lean > "$motion_run/control-history-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$motion_run/"
cp research/scanner-prefix-ownership/*.lean "$motion_run/"
cp research/scanner-sequence-ownership/*.lean "$motion_run/"
LEAN_PATH="$motion_base_path" lean --run research/scanner-question-history/QuestionHistoryControl.lean > "$motion_run/control-question-history-before-proofs.log" 2>&1
cp research/scanner-history-ownership/*.lean "$motion_run/"
LEAN_PATH="$motion_base_path" lean --run research/scanner-implicit-key-route/ImplicitKeyRouteControl.lean > "$motion_run/control-inline-key-before-proofs.log" 2>&1
LEAN_PATH="$motion_base_path" lean --run "$motion_record/FlowMotionControl.lean" > "$motion_run/control-motion-before-proofs.log" 2>&1
cp research/scanner-question-history/*.lean "$motion_run/"
cp research/scanner-implicit-key-route/*.lean "$motion_run/"
cp "$motion_record"/*.lean "$motion_run/"
export LEAN_PATH="$motion_base_path:$motion_run"
for motion_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER research/scanner-sequence-ownership/ORDER research/scanner-history-ownership/ORDER research/scanner-question-history/ORDER research/scanner-implicit-key-route/ORDER "$motion_record/ORDER"; do
  while IFS= read -r motion_module; do
    (cd "$motion_run" && lean -o "$motion_module.olean" "$motion_module.lean" > "$motion_module.log" 2>&1)
  done < "$motion_order"
done
(
  cd "$motion_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 route-free accepted-flow syntax and original-source production passed; logs: %s\n' "$motion_run"
