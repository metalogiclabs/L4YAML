#!/usr/bin/env bash
set -Eeuo pipefail
span_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
span_root=$(git -C "$span_record" rev-parse --show-toplevel)
cd "$span_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
span_owner=1d50c91879c8647851f424cbcddec4028366c1c6
span_previous=10a7ba9df2b4866017c1d71d364ecf7c79bd3655
git merge-base --is-ancestor "$span_previous" HEAD
git diff --exit-code "$span_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code "$span_previous" -- research ':(exclude)research/scanner-line-span/**' ':(exclude)research/scanner-key-line-controls/**'
(cd "$span_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-key-line-controls && sha256sum --strict -c SHA256SUMS)
span_run=$(mktemp -d /tmp/l4yaml-item570-line-span.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$span_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$span_run/source-identity.txt"
printf '%s\n' "$span_owner" > "$span_run/owner.txt"
lean --version > "$span_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$span_run/production-build.log" 2>&1
span_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$span_base_path" lean --run "$span_record/LineSpanControl.lean" > "$span_run/control-character-before-proofs.log" 2>&1
LEAN_PATH="$span_base_path" lean --run "$span_record/PreprocessControl.lean" > "$span_run/control-preprocess-before-proofs.log" 2>&1
LEAN_PATH="$span_base_path" lean --run research/scanner-key-line-controls/KeyLineProbe.lean > "$span_run/control-role-before-proofs.log" 2>&1
cp "$span_record"/*.lean "$span_run/"
export LEAN_PATH="$span_base_path:$span_run"
while IFS= read -r span_module; do
  (cd "$span_run" && lean -o "$span_module.olean" "$span_module.lean" > "$span_module.log" 2>&1)
done < "$span_record/ORDER"
(
  cd "$span_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh actual line/span preprocessing proof passed; six new private modules, prior source byte-guarded: %s\n' "$span_run"
