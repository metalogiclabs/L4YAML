#!/usr/bin/env bash
set -Eeuo pipefail
record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
: "${LEAN_PATH:?Set LEAN_PATH to compiled exact aedd9bfa dependencies}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
(cd "$record" && sha256sum --strict -c SHA256SUMS)
run=$(mktemp -d /tmp/l4yaml-value-return-local.XXXXXX)
trap 'printf "Local extension receipt: %s\n" "$run"' EXIT
cp "$record/"*.lean "$record/ORDER" "$record/SHA256SUMS" "$record/README.md" "$record/"*.txt "$run/"
lean --run "$run/ValueAfterColonControl.lean" > "$run/control-before-proofs.log" 2>&1
export LEAN_PATH="$LEAN_PATH:$run"
while IFS= read -r proof; do
  (cd "$run" && lean -o "$proof.olean" "$proof.lean" > "$proof.log" 2>&1)
done < "$record/ORDER"
if rg -n 'error[:(]|sorryAx|declaration uses .sorry' "$run/"*.log; then exit 1; else test "$?" -eq 1; fi
printf 'Five-module local extension PASS; full base/integrated qualification not rerun\n'
