#!/usr/bin/env bash
set -Eeuo pipefail
prefix_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
prefix_root=$(git -C "$prefix_record" rev-parse --show-toplevel)
cd "$prefix_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
prefix_owner=4c4751598e47200c76b7669ba0f688ef34d64168
git merge-base --is-ancestor "$prefix_owner" HEAD
git diff --exit-code "$prefix_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$prefix_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-current-ownership && sha256sum --strict -c SHA256SUMS)
prefix_run=$(mktemp -d /tmp/l4yaml-item569-prefix.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$prefix_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$prefix_run/source-identity.txt"
printf '%s\n' "$prefix_owner" > "$prefix_run/owner.txt"
lean --version > "$prefix_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$prefix_run/production-build.log" 2>&1
prefix_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$prefix_base_path" lean --run research/scanner-current-ownership/RebuiltOwnerControl.lean > "$prefix_run/control-owner-before-proofs.log" 2>&1
LEAN_PATH="$prefix_base_path" lean --run "$prefix_record/PrefixControl.lean" > "$prefix_run/control-prefix-before-proofs.log" 2>&1
cp research/scanner-current-ownership/*.lean "$prefix_run/"
cp "$prefix_record"/*.lean "$prefix_run/"
export LEAN_PATH="$prefix_base_path:$prefix_run"
for prefix_order in research/scanner-current-ownership/ORDER "$prefix_record/ORDER"; do
  while IFS= read -r prefix_module; do
    (cd "$prefix_run" && lean -o "$prefix_module.olean" "$prefix_module.lean" > "$prefix_module.log" 2>&1)
  done < "$prefix_order"
done
(
  cd "$prefix_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item569 prefix ownership reconstruction passed; logs: %s\n' "$prefix_run"
