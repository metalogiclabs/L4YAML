#!/usr/bin/env bash
set -Eeuo pipefail
sequence_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
sequence_root=$(git -C "$sequence_record" rev-parse --show-toplevel)
cd "$sequence_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
sequence_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$sequence_owner" HEAD
git diff --exit-code "$sequence_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$sequence_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-prefix-ownership && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
sequence_run=$(mktemp -d /tmp/l4yaml-item570-sequence.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$sequence_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$sequence_run/source-identity.txt"
printf '%s\n' "$sequence_owner" > "$sequence_run/owner.txt"
lean --version > "$sequence_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$sequence_run/production-build.log" 2>&1
sequence_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$sequence_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$sequence_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$sequence_base_path" lean --run research/scanner-prefix-ownership/PrefixControl.lean > "$sequence_run/control-prefix-before-proofs.log" 2>&1
LEAN_PATH="$sequence_base_path" lean --run "$sequence_record/SequenceControl.lean" > "$sequence_run/control-sequence-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$sequence_run/"
cp research/scanner-prefix-ownership/*.lean "$sequence_run/"
cp "$sequence_record"/*.lean "$sequence_run/"
export LEAN_PATH="$sequence_base_path:$sequence_run"
for sequence_order in research/scanner-current-ownership/ORDER research/scanner-prefix-ownership/ORDER "$sequence_record/ORDER"; do
  while IFS= read -r sequence_module; do
    (cd "$sequence_run" && lean -o "$sequence_module.olean" "$sequence_module.lean" > "$sequence_module.log" 2>&1)
  done < "$sequence_order"
done
(
  cd "$sequence_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item570 sequence ownership reconstruction passed; logs: %s\n' "$sequence_run"
