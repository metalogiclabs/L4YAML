#!/usr/bin/env bash
set -Eeuo pipefail
key_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
key_imports=${1:?Pass the Lean import path of the qualified predecessor research graph}
key_run=$(mktemp -d /tmp/l4yaml-key-boundary.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$key_run"' EXIT
lean --version > "$key_run/lean-version.txt"
rg -q '4\.36\.0' "$key_run/lean-version.txt"
git -C "$key_record" rev-parse HEAD HEAD^{tree} > "$key_run/checkout-identity.txt"
printf '%s\n' "$key_imports" > "$key_run/import-path.txt"
for key_file in KeySnapshot.lean SavedFramePath.lean KeyBoundaryControl.lean KEY-BOUNDARY.md; do
  cp "$key_record/$key_file" "$key_run/"
done
export LEAN_PATH="$key_imports:$key_run"
(cd "$key_run" && lean --run KeyBoundaryControl.lean > KeyBoundaryControl.log 2>&1)
for key_module in KeySnapshot SavedFramePath; do
  (cd "$key_run" && lean -o "$key_module.olean" "$key_module.lean" > "$key_module.log" 2>&1)
done
(cd "$key_run" && find . -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.md' \) -print0 | sort -z | xargs -0 sha256sum > MANIFEST.sha256)
(cd "$key_run" && sha256sum --strict -c MANIFEST.sha256 > integrity.log)
printf 'Local saved-frame path, preprocessing split and consumer replay PASS\n'
