#!/usr/bin/env bash
set -Eeuo pipefail
role_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
role_root=$(git -C "$role_record" rev-parse --show-toplevel)
role_prior=${1:?Pass the fresh dc914ce8 runtime-key-return receipt directory}
role_previous=dc914ce83cb16f4e7a4c797fd6c401203fd9ce5b
role_owner=4897b2b856dd04571e9300d8877ded5ba12f90e0
cd "$role_root"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
git merge-base --is-ancestor "$role_previous" HEAD
git diff --exit-code "$role_owner" -- L4YAML lean-toolchain lake-manifest.json lakefile.lean Tests
git diff --exit-code "$role_previous" -- research ':(exclude)research/scanner-role-routing/**'
(cd "$role_record" && sha256sum --strict -c SHA256SUMS)
test "$(head -1 "$role_prior/source-identity.txt")" = "$role_previous"
test "$(cat "$role_prior/owner.txt")" = "$role_owner"
for role_group in scanner-current-ownership scanner-prefix-ownership scanner-sequence-ownership scanner-history-ownership scanner-question-history scanner-implicit-key-route scanner-flow-motion scanner-executed-key-route scanner-trace-key-conversion; do
  while IFS= read -r role_module; do
    cmp <(git show "$role_previous:research/$role_group/$role_module.lean") "$role_prior/prior/$role_module.lean"
  done < "research/$role_group/ORDER"
done
cmp <(git show "$role_previous:research/scanner-runtime-key-return/FROZEN_FILES.sha256") "$role_prior/runtime/FROZEN_FILES.sha256"
(cd "$role_prior/runtime" && sha256sum --strict -c FROZEN_FILES.sha256)
for role_module in RuntimeLineReadBridge RuntimeKeyReturnBoundary; do
  cmp <(git show "$role_previous:research/scanner-runtime-key-return/$role_module.lean") "$role_prior/bridge/$role_module.lean"
done
cmp research/scanner-line-span/LineRead.lean "$role_prior/bridge/LineRead.lean"
role_run=$(mktemp -d /tmp/l4yaml-role-routing.XXXXXX)
trap 'printf "Receipt directory: %s\n" "$role_run"' EXIT
git rev-parse HEAD HEAD^{tree} > "$role_run/source-identity.txt"
printf '%s\n' "$role_owner" > "$role_run/owner.txt"
cp "$role_prior/source-identity.txt" "$role_run/predecessor-identity.txt"
lean --version > "$role_run/lean-version.txt"
role_base=${ROLE_BASE_LEAN_PATH:-$(lake env printenv LEAN_PATH)}
cp "$role_record/"*.lean "$role_run/"
cp "$role_record/README.md" "$role_record/ORDER" "$role_run/"
export LEAN_PATH="$role_base:$role_prior/prior:$role_prior/runtime:$role_prior/bridge:$role_run"
(cd "$role_run" && lean --run RoleControl.lean > RoleControl.log 2>&1)
while IFS= read -r role_module; do
  (cd "$role_run" && lean -o "$role_module.olean" "$role_module.lean" > "$role_module.log" 2>&1)
done < "$role_record/ORDER"
if rg -q 'error[:(]|sorryAx|declaration uses .sorry' "$role_run/"*.log; then exit 1; fi
(cd "$role_run" && find . -type f \( -name '*.lean' -o -name '*.log' -o -name '*.txt' -o -name '*.md' -o -name ORDER \) -print0 | sort -z | xargs -0 sha256sum > MANIFEST.sha256)
(cd "$role_run" && sha256sum --strict -c MANIFEST.sha256 > integrity.log)
printf 'Fresh empty-key actual current phase and generic source/sequence producers PASS\n'
