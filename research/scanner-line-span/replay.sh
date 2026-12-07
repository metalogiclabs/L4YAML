#!/usr/bin/env bash
set -Eeuo pipefail
span_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
span_root=$(git -C "$span_record" rev-parse --show-toplevel)
cd "$span_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
span_owner=9a1797603c78244c9da2177318e8605bfe0ba325
git merge-base --is-ancestor "$span_owner" HEAD
git diff --exit-code "$span_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$span_record" && sha256sum --strict -c SHA256SUMS)
span_run=$(mktemp -d /tmp/l4yaml-source-span.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$span_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$span_run/source-identity.txt"
lean --version > "$span_run/lean-version.txt"
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.Converse Tests.Guards.Proofs.IffGapCensus > "$span_run/production-build.log" 2>&1
span_base_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$span_base_path" lean --run "$span_record/LineSpanControl.lean" > "$span_run/control-source-span-before-proofs.log" 2>&1
LEAN_PATH="$span_base_path" lean --run research/scanner-key-line-controls/KeyLineProbe.lean > "$span_run/control-key-role-before-proofs.log" 2>&1
span_prior_status=0
bash research/scanner-trace-key-conversion/replay.sh > "$span_run/prior-replay.log" 2>&1 || span_prior_status=$?
span_prior=$(sed -n 's/^Receipt directory: //p' "$span_run/prior-replay.log" | tail -1)
if [ -d "$span_prior" ]; then
  mkdir -p "$span_run/prior"
  find "$span_prior" -maxdepth 1 -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.sha256' \) -exec cp '{}' "$span_run/prior/" \;
fi
if [ "$span_prior_status" != 0 ]; then exit "$span_prior_status"; fi
cp "$span_record"/*.lean "$span_run/"
export LEAN_PATH="$span_base_path:$span_prior:$span_run"
while IFS= read -r span_module; do
  (cd "$span_run" && lean -o "$span_module.olean" "$span_module.lean" > "$span_module.log" 2>&1)
done < "$span_record/ORDER"
if rg -q 'error[:(]|sorryAx|declaration uses .sorry' "$span_run"/*.log; then exit 1; fi
git diff --exit-code "$span_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
(cd "$span_run" && find . -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.sha256' \) ! -name MANIFEST.sha256 ! -name integrity.log -print0 | sort -z | xargs -0 sha256sum > MANIFEST.sha256)
(cd "$span_run" && sha256sum --strict -c MANIFEST.sha256 > integrity.log)
printf 'Fresh execution-derived source span and current key/colon phase passed\n'
