#!/usr/bin/env bash
set -Eeuo pipefail
property_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
property_root=$(git -C "$property_record" rev-parse --show-toplevel)
cd "$property_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
property_owner=4897b2b856dd04571e9300d8877ded5ba12f90e0
property_previous=89ccdf6e3fb3213c4b9be2cf505a84e5d14dba13
git merge-base --is-ancestor "$property_previous" HEAD
git diff --exit-code "$property_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code "$property_previous" -- research ':(exclude)research/scanner-property-line-span/**'
(cd "$property_record" && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-line-span && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-scalar-line-span && sha256sum --strict -c SHA256SUMS)
(cd research/scanner-key-line-controls && sha256sum --strict -c SHA256SUMS)
property_run=$(mktemp -d /tmp/l4yaml-item573-property-read.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$property_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$property_run/source-identity.txt"
printf '%s\n' "$property_owner" > "$property_run/owner.txt"
lean --version > "$property_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$property_run/production-build.log" 2>&1
property_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$property_base_path" lean --run research/scanner-line-span/LineSpanControl.lean > "$property_run/control-character-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run research/scanner-line-span/PreprocessControl.lean > "$property_run/control-preprocess-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run research/scanner-key-line-controls/KeyLineProbe.lean > "$property_run/control-role-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run research/scanner-scalar-line-span/ScalarReadControl.lean > "$property_run/control-scalar-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run research/scanner-scalar-line-span/QuotedReadControl.lean > "$property_run/control-quoted-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run research/scanner-scalar-line-span/PlainReadControl.lean > "$property_run/control-plain-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run "$property_record/PropertyReadControl.lean" > "$property_run/control-property-before-proofs.log" 2>&1
LEAN_PATH="$property_base_path" lean --run "$property_record/FlowContentControl.lean" > "$property_run/control-content-before-proofs.log" 2>&1
cp research/scanner-line-span/*.lean "$property_run/"
cp research/scanner-scalar-line-span/*.lean "$property_run/"
cp "$property_record"/*.lean "$property_run/"
export LEAN_PATH="$property_base_path:$property_run"
for property_order in research/scanner-line-span/ORDER research/scanner-scalar-line-span/ORDER "$property_record/ORDER"; do
  while IFS= read -r property_module; do
    (cd "$property_run" && lean -o "$property_module.olean" "$property_module.lean" > "$property_module.log" 2>&1)
  done < "$property_order"
done
(
  cd "$property_run"
  if rg -q 'error[:(]|sorryAx|declaration uses .sorry' ./*.log; then exit 1; fi
  sha256sum ./*.lean ./*.log source-identity.txt owner.txt lean-version.txt > MANIFEST.sha256
  sha256sum --strict -c MANIFEST.sha256 > integrity.log
)
printf 'Fresh actual preprocessing/scalar/property/flow-content read proofs passed; fourteen private modules, prior semantic source byte-guarded: %s\n' "$property_run"
