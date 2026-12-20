#!/usr/bin/env bash
# Run at the repository root in a full checkout of the fork.
# Each measured guard retains its own assertions. No source in either revision is edited.
set -euo pipefail
tmp=$(mktemp -d)
cleanup() {
  for label in before after; do
    if test -f "$tmp/$label/.git"; then git worktree remove --force "$tmp/$label"; fi
  done
  rm -rf "$tmp"
}
trap cleanup EXIT
for side in before after; do
  revision=93915f8380373cd3ee6735ac3f95906069cc2587
  if test "$side" = after; then revision=bcd33aed15d9dbe802ae30bf398d9a2ce0262bca; fi
  git worktree add --quiet --detach "$tmp/$side" "$revision"
  (
    cd "$tmp/$side"
    lake build +Tests.Guards.Proofs.CloseSplitFrames
    sed '/^    walkTheorem st cd n$/i\    let start := (← st.get).nodes
/^    walkTheorem st cd n$/a\    if (← st.get).nodes != start then logInfo m!"CHARGE {n} {(← st.get).nodes - start}"
' Tests/Guards/Proofs/CloseStackCover.lean > Measure.lean
    lake env lean Measure.lean > "$tmp/$side.txt"
  )
done
python3 - "$tmp" <<'PY'
import json, sys
from pathlib import Path
def read(side):
    rows = (Path(sys.argv[1]) / (side + '.txt')).read_text().splitlines()
    return {l.split()[-2]:int(l.split()[-1]) for l in rows if 'CHARGE ' in l}
a, b = read('before'), read('after')
report = json.loads(Path('evidence/ownership.json').read_text())
delta = {k:[a.get(k,0),b.get(k,0),b.get(k,0)-a.get(k,0)] for k in sorted(a.keys()|b.keys()) if a.get(k)!=b.get(k)}
assert [sum(a.values()),sum(b.values())] == [report['baseline'],report['candidate']]
assert delta == report['changes']
print('Exact proof walk delta verified:',sum(b.values())-sum(a.values()))
PY
