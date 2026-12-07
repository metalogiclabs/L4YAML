#!/usr/bin/env bash
set -Eeuo pipefail
scalar_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
scalar_root=$(git -C "$scalar_record" rev-parse --show-toplevel)
cd "$scalar_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
scalar_owner=1d50c91879c8647851f424cbcddec4028366c1c6
scalar_previous=6997da7c401795abacfd9b7d7c9545c2b2f5142b
git merge-base --is-ancestor "$scalar_previous" HEAD
git diff --exit-code "$scalar_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code "$scalar_previous" -- research ':(exclude)research/scanner-scalar-line-span/**'
(cd "$scalar_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-line-span && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-key-line-controls && sha256sum --strict -c SHA256SUMS)
scalar_run=$(mktemp -d /tmp/l4yaml-item573-scalar-read.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$scalar_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$scalar_run/source-identity.txt"
printf '%s\n' "$scalar_owner" > "$scalar_run/owner.txt"
lean --version > "$scalar_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$scalar_run/production-build.log" 2>&1
scalar_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$scalar_base_path" lean --run research/scanner-line-span/LineSpanControl.lean > "$scalar_run/control-character-before-proofs.log" 2>&1
LEAN_PATH="$scalar_base_path" lean --run research/scanner-line-span/PreprocessControl.lean > "$scalar_run/control-preprocess-before-proofs.log" 2>&1
LEAN_PATH="$scalar_base_path" lean --run research/scanner-key-line-controls/KeyLineProbe.lean > "$scalar_run/control-role-before-proofs.log" 2>&1
LEAN_PATH="$scalar_base_path" lean --run "$scalar_record/ScalarReadControl.lean" > "$scalar_run/control-scalar-before-proofs.log" 2>&1
LEAN_PATH="$scalar_base_path" lean --run "$scalar_record/QuotedReadControl.lean" > "$scalar_run/control-quoted-before-proofs.log" 2>&1
LEAN_PATH="$scalar_base_path" lean --run "$scalar_record/PlainReadControl.lean" > "$scalar_run/control-plain-before-proofs.log" 2>&1
cp research/scanner-line-span/*.lean "$scalar_run/"
cp "$scalar_record"/*.lean "$scalar_run/"
export LEAN_PATH="$scalar_base_path:$scalar_run"
for scalar_order in research/scanner-line-span/ORDER "$scalar_record/ORDER"; do
  while IFS= read -r scalar_module; do
    (cd "$scalar_run" && lean -o "$scalar_module.olean" "$scalar_module.lean" > "$scalar_module.log" 2>&1)
  done < "$scalar_order"
done
(
  cd "$scalar_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh actual preprocessing/scalar read proofs passed; eleven private modules, prior semantic source byte-guarded: %s\n' "$scalar_run"
