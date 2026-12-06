#!/usr/bin/env bash
set -Eeuo pipefail
owner_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
owner_root=$(git -C "$owner_record" rev-parse --show-toplevel)
cd "$owner_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
git merge-base --is-ancestor d29909ddbddb57b328280291347eda4541f6ebad HEAD
git diff --exit-code d29909ddbddb57b328280291347eda4541f6ebad -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$owner_record" && sha256sum --strict -c SHA256SUMS)
owner_run=$(mktemp -d /tmp/l4yaml-item567-owner.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$owner_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$owner_run/source-identity.txt"
lean --version > "$owner_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge > "$owner_run/production-build.log" 2>&1
owner_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$owner_base_path" lean --run "$owner_record/RebuiltOwnerControl.lean" > "$owner_run/control-before-proofs.log" 2>&1
cp "$owner_record"/*.lean "$owner_run/"
export LEAN_PATH="$owner_base_path:$owner_run"
while IFS= read -r owner_module; do
  (cd "$owner_run" && lean -o "$owner_module.olean" "$owner_module.lean" > "$owner_module.log" 2>&1)
done < "$owner_record/ORDER"
(
  cd "$owner_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh item567 ownership reconstruction passed; logs: %s\n' "$owner_run"
