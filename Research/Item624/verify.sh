#!/usr/bin/env bash
# Run from a built checkout with the item 623 integration as base.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git rev-parse --show-toplevel)
cd "$root"
f=L4YAML/Proofs/Production/StreamAccum
test "$(git hash-object "$f.lean")" = "$(git rev-parse 7e9f20aabe6253fdb32e531f98e8aa311f0978a7:$f.lean)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/L4YAML/Proofs/Production"
cp "$here"/*.lean "$tmp/"
cp "$f.lean" "$tmp/$f.lean"
lake env lean "$tmp/Replay.lean"
lib=$root/.lake/build/lib/lean
paths=$(lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
export LEAN_PATH="$tmp:$paths"
export PATH="$(lean --print-prefix)/bin:$PATH"
# Shadow only StreamAccum. Lean selects a search root by its top component.
for d in L4YAML L4YAML/Proofs L4YAML/Proofs/Production; do
  for src in "$lib/$d/"*; do
    dst="$tmp/$d/${src##*/}"
    case "$dst" in */StreamAccum.*) continue ;; esac
    if [[ ! -e "$dst" && ! -L "$dst" ]]; then ln -s "$src" "$dst"; fi
  done
done
cd "$tmp"
lean -o Item624.olean Item624.lean
lean ProofAudit.lean
patch -s -p1 --fuzz=0 < "$here/Consumers.patch"
lean -o "$f.olean" "$f.lean"
lean Root624.lean
lean WriterFacts.lean
lean "$root/Tests/Guards/Proofs/GhostIndexCensus.lean"
echo 'Item 624 proof, replay, six-writer reachability and ghost-index checks passed.'
