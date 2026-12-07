#!/usr/bin/env bash
set -Eeuo pipefail
convert_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
convert_root=$(git -C "$convert_record" rev-parse --show-toplevel)
cd "$convert_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
convert_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$convert_owner" HEAD
git diff --exit-code "$convert_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$convert_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-executed-key-route && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-flow-motion && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-question-history && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-implicit-key-route && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-history-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-sequence-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
convert_run=$(mktemp -d /tmp/l4yaml-item570-trace-key.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$convert_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$convert_run/source-identity.txt"
printf '%s\n' "$convert_owner" > "$convert_run/owner.txt"
lean --version > "$convert_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$convert_run/production-build.log" 2>&1
convert_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$convert_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$convert_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$convert_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$convert_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$convert_base_path" lean --run research/scanner-sequence-ownership/SequenceControl.lean > "$convert_run/control-sequence-before-proofs.log" 2>&1
LEAN_PATH="$convert_base_path" lean --run research/scanner-history-ownership/HistoryControl.lean > "$convert_run/control-history-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$convert_run/"
cp research/scanner-prefix-ownership/*.lean "$convert_run/"
cp research/scanner-sequence-ownership/*.lean "$convert_run/"
LEAN_PATH="$convert_base_path" lean --run research/scanner-question-history/QuestionHistoryControl.lean > "$convert_run/control-question-history-before-proofs.log" 2>&1
cp research/scanner-history-ownership/*.lean "$convert_run/"
LEAN_PATH="$convert_base_path" lean --run research/scanner-implicit-key-route/ImplicitKeyRouteControl.lean > "$convert_run/control-inline-key-before-proofs.log" 2>&1
LEAN_PATH="$convert_base_path" lean --run research/scanner-flow-motion/FlowMotionControl.lean > "$convert_run/control-motion-before-proofs.log" 2>&1
cp research/scanner-question-history/*.lean "$convert_run/"
cp research/scanner-implicit-key-route/*.lean "$convert_run/"
LEAN_PATH="$convert_base_path" lean --run research/scanner-executed-key-route/ExecutedKeyRouteControl.lean > "$convert_run/control-executed-key-before-proofs.log" 2>&1
cp research/scanner-flow-motion/*.lean "$convert_run/"
LEAN_PATH="$convert_base_path" lean --run "$convert_record/TraceKeyConversionControl.lean" > "$convert_run/control-trace-key-before-proofs.log" 2>&1
cp research/scanner-executed-key-route/*.lean "$convert_run/"
cp "$convert_record"/*.lean "$convert_run/"
export LEAN_PATH="$convert_base_path:$convert_run"
for convert_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER research/scanner-sequence-ownership/ORDER research/scanner-history-ownership/ORDER research/scanner-question-history/ORDER research/scanner-implicit-key-route/ORDER research/scanner-flow-motion/ORDER research/scanner-executed-key-route/ORDER "$convert_record/ORDER"; do
  while IFS= read -r convert_module; do
    (cd "$convert_run" && lean -o "$convert_module.olean" "$convert_module.lean" > "$convert_module.log" 2>&1)
  done < "$convert_order"
done
(
  cd "$convert_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 event-preserving actual implicit key/current-colon source phase passed; logs: %s\n' "$convert_run"
