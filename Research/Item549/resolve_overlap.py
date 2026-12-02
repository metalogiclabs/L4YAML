"""Resolve only measured literal collisions; check both complete source deltas."""
import pathlib
import subprocess
import sys
import tempfile

base, old, owner = sys.argv[1:]
allowed = {
    "Tests/Guards/Proofs/DeadDeclarationCensus.lean": b'  "population=',
    "Tests/Guards/Proofs/DispatchPrice.lean": b'  "stepHolders=',
}
marker = b"__ITEM549_MEASURED_LITERAL_PLACEHOLDER__\n"

def git(*args):
    return subprocess.check_output(["git", *args])

def paths(*args):
    return set(git("diff", "--no-renames", "--name-only", "-z", *args).decode().rstrip("\0").split("\0")) - {""}

conflicts = paths("--diff-filter=U")
assert conflicts <= allowed.keys(), f"unexpected unmerged paths: {conflicts}"
print("UNMERGED", sorted(conflicts))
def normalize(data, prefix):
    rows = data.splitlines(keepends=True)
    found = [i for i, row in enumerate(rows) if row.startswith(prefix)]
    assert len(found) == 1, (prefix, found)
    assert marker not in rows
    line = rows[found[0]]
    rows[found[0]] = marker
    return b"".join(rows), line

# Normalize only the measured literal line, preserve both sides' comments.
# Union output must pass the two-way exact delta check before compilation.
for path, prefix in allowed.items():
    common, _ = normalize(git("show", f"{base}:{path}"), prefix)
    prior, _ = normalize(git("show", f"{old}:{path}"), prefix)
    upstream, literal = normalize(git("show", f"{owner}:{path}"), prefix)
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d)
        for name, data in [("prior", prior), ("base", common), ("owner", upstream)]:
            (p/name).write_bytes(data)
        merged = subprocess.check_output(["git", "merge-file", "-p", "--union",
                                         str(p/"prior"), str(p/"base"), str(p/"owner")])
    assert merged.count(marker) == 1, path
    pathlib.Path(path).write_bytes(merged.replace(marker, literal))
    git("add", "--", path)
    print("OWNER_LITERAL_RETAINED", path, literal.decode().strip())

assert not paths("--diff-filter=U"), "remaining conflict"
def delta(a, b, path):
    raw = git("diff", "--no-ext-diff", "--no-renames", "--no-indent-heuristic",
              "--diff-algorithm=myers", "--unified=0", a, b, "--", path)
    assert b"Binary files " not in raw and b"GIT binary patch" not in raw, path
    out = []
    in_hunk = False
    for line in raw.splitlines():
        if line.startswith(b"@@ "):
            in_hunk = True
        elif in_hunk and line.startswith((b"+", b"-")):
            if path in allowed and line[1:].startswith(allowed[path]):
                continue
            out.append(line)
        elif in_hunk and line.startswith(b"\\ No newline"):
            out.append(line)
    return out

candidate = git("write-tree").decode().strip()
for label, original, other in [("REVIEWED", old, owner), ("OWNER", owner, old)]:
    pset = paths(base, original) | paths(other, candidate)
    other_paths = paths(base, other)
    for path in sorted(pset):
        expected, actual = delta(base, original, path), delta(other, candidate, path)
        assert expected == actual, (label, path, expected[:12], actual[:12])
        if path not in allowed and path not in other_paths:
            assert git("ls-tree", original, "--", path) == git("ls-tree", candidate, "--", path), (label, path)
    print(label, "EXACT_NON_LITERAL_DELTA", len(pset), "paths")
print("PRECOMPILE_TREE", candidate)
