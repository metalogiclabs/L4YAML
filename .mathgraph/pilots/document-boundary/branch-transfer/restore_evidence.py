#!/usr/bin/env python3
"""Restore missing evidence for a previously enrolled document-boundary checkout, then replay the gate."""

import argparse
import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

PIN = "9de4a496f2f776439136011ff16cc0bcbf95ee2d"
KIT = Path(".mathgraph/pilots/document-boundary")
PROOFS = ["Absence.lean", "DocumentBoundaryCore.lean", "Observe.lean", "Presence.lean"]


def mark(data, mode):
    return [hashlib.sha256(data).hexdigest(), mode]


def restore(root, objects, state):
    config = json.loads((state / "adoption.json").read_bytes())
    if Path(config["root"]) != root or Path(config["checker"]) != root / KIT / "check":
        raise ValueError("this enrollment belongs to a different checkout or checker")
    manifest = root / ".mathgraph/claim-dependencies.json"
    if (
        manifest.resolve() != manifest
        or mark(manifest.read_bytes(), stat.S_IMODE(manifest.stat().st_mode))
        != config["manifest_mark"]
    ):
        raise ValueError("the enrolled manifest needs review")
    paths = [KIT / "check", *(KIT / "native" / name for name in PROOFS)]
    missing = []
    for rel in paths:
        dest = root / rel
        if dest.resolve() != dest:
            raise ValueError(f"review the linked path {rel}")
        expected = (
            config["checker_mark"]
            if rel == KIT / "check"
            else config["inputs"][str(rel)]
        )
        mode = 0o755 if rel == KIT / "check" else 0o644
        data = subprocess.check_output(
            ["git", "-C", str(objects), "cat-file", "blob", f"{PIN}:{rel.as_posix()}"]
        )
        if mark(data, mode) != expected:
            raise ValueError(
                f"the pinned evidence differs from the enrollment for {rel}"
            )
        if dest.exists():
            if (
                not dest.is_file()
                or mark(dest.read_bytes(), stat.S_IMODE(dest.stat().st_mode))
                != expected
            ):
                raise ValueError(f"existing file differs from enrollment: {rel}")
        else:
            missing.append((rel, data, mode))
    for rel, data, mode in missing:
        destination = root / rel
        destination.parent.mkdir(parents=True, exist_ok=True)
        # Link complete files without overwriting a competing writer. A retry validates any files already restored.
        with tempfile.NamedTemporaryFile(dir=destination.parent) as staged:
            staged.write(data)
            staged.flush()
            os.fchmod(staged.fileno(), mode)
            os.link(staged.name, destination)
    return config["id"], [str(rel) for rel, _, _ in missing]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--state",
        type=Path,
        required=True,
        help="the existing MathGraph adoption state directory",
    )
    p.add_argument(
        "--source",
        type=Path,
        default=Path.cwd(),
        help="local Git repository containing the pinned pilot",
    )
    p.add_argument("--root", type=Path, default=Path.cwd(), help="enrolled checkout")
    p.add_argument("--session", default="document-boundary")
    a = p.parse_args()
    try:
        root, source, state = [
            x.resolve(strict=True) for x in (a.root, a.source, a.state)
        ]
        adoption, restored = restore(root, source, state)
        run = subprocess.run(
            ["mathgraph-assure", "gate", "--state", str(state), "--session", a.session],
            cwd=root,
            text=True,
            capture_output=True,
            timeout=660,
            check=False,
        )
        result = json.loads(run.stdout)
        if result.get("adoption") != adoption or run.returncode not in (0, 1, 2):
            raise ValueError("gate returned an unexpected enrollment or exit status")
        print(
            json.dumps(
                {
                    "adoption": adoption,
                    "restored": restored,
                    "evidence_commit": PIN,
                    "gate": result,
                },
                sort_keys=True,
            )
        )
        return run.returncode
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as err:
        print(json.dumps({"status": "UNKNOWN", "reason": str(err)}))
        return 2


if __name__ == "__main__":
    sys.exit(main())
