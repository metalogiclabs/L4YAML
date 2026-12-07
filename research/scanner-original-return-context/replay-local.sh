#!/usr/bin/env bash
set -Eeuo pipefail
record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
: "${LEAN_PATH:?Set LEAN_PATH to the compiled exact093ef078 base replay dependencies first}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
(cd "$record" && sha256sum --strict -c SHA256SUMS)
run=$(mktemp -d /tmp/l4yaml-original-return-local.XXXXXX)
trap 'printf "Local extension receipt: %s\n" "$run"' EXIT
cp "$record/"*.lean "$record/ORDER" "$record/SHA256SUMS" "$record/README.md" "$record/control-before-proofs.txt" "$run/"
lean --run "$run/AncestorReturnControl.lean" > "$run/control-before-proofs.log" 2>&1
lean --run "$run/QuestionOriginChainControl.lean" > "$run/question-chain-control-before-proofs.log" 2>&1
export LEAN_PATH="$LEAN_PATH:$run"
while IFS= read -r module; do
  (cd "$run" && lean -o "$module.olean" "$module.lean" > "$module.log" 2>&1)
done < "$record/ORDER"
if rg -n 'error[:(]|sorryAx|declaration uses .sorry' "$run/"*.log; then exit 1; else test "$?" -eq 1; fi
printf 'Thirteen-module local extension PASS; base replay and integrated qualification not rerun\n'
