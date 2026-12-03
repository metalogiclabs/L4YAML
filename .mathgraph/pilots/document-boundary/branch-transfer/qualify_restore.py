"""Qualify branch reuse on the two pinned revisions. Run only in a disposable pilot checkout."""

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from restore_evidence import KIT, PIN, PROOFS

UPSTREAM = "4456ad9b7cd23506c326ece2dde4d90149b4d7eb"
MERGE_TREE = "60b4ad3a813217d46ad74b5594829fc4cb78676b"
CLAIM = "bare-second-document"
SESSION = "later-revision"


def main(root, state, out):
    root, state, out = [p.resolve() for p in (root, state, out)]
    out.mkdir(parents=True, exist_ok=True)

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", str(root), *args], text=True
        ).strip()

    def run(label, command, rc):
        result = subprocess.run(
            command, check=False, cwd=root, text=True, capture_output=True, timeout=660
        )
        if result.returncode != rc:
            raise ValueError(
                f"{label} expected exit {rc}, got {result.returncode}: {result.stderr[-500:]} {result.stdout[-500:]}"
            )
        value = json.loads(result.stdout)
        (out / (label + ".json")).write_text(
            json.dumps(value, sort_keys=True, indent=2) + "\n"
        )
        return value

    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("qualification requires a clean disposable worktree")
    initial = git("rev-parse", "HEAD")
    adoption = json.loads((state / "adoption.json").read_text())["id"]
    paths = [KIT / "check", *(KIT / "native" / n for n in PROOFS)]
    if any(not (root / p).is_file() for p in paths):
        raise ValueError("start in the enrolled pilot checkout")
    owned = []
    merge_started = False
    gate = ["mathgraph-assure", "gate", "--state", str(state), "--session", SESSION]
    with tempfile.TemporaryDirectory() as staging:
        helper = Path(staging) / "restore_evidence.py"
        shutil.copy2(Path(__file__).with_name(helper.name), helper)
        restore = [
            "python3",
            str(helper),
            "--state",
            str(state),
            "--source",
            str(root),
            "--root",
            str(root),
            "--session",
            SESSION,
        ]
        try:
            git("checkout", "--quiet", "--detach", PIN)
            base = run("pilot-baseline", restore, 0)
            assert base["restored"] == [] and base["adoption"] == adoption
            git(
                "-c",
                "user.name=Pilot Replay",
                "-c",
                "user.email=replay@example.invalid",
                "merge",
                "--no-ff",
                "--no-commit",
                UPSTREAM,
            )
            merge_started = True
            assert git("write-tree") == MERGE_TREE
            integrated = run("integrated-retained", restore, 0)
            native = run("integrated-native", [str(root / KIT / "check"), CLAIM], 0)
            assert integrated["gate"]["results"][CLAIM] == dict(status="PASS", **native)
            git("merge", "--abort")
            merge_started = False
            git("checkout", "--quiet", "--detach", UPSTREAM)
            assert all(not (root / p).exists() for p in paths)
            missing = run("missing", gate, 2)
            assert missing["status"] == "UNKNOWN" and missing["adoption"] == adoption
            conflict = root / paths[-1]
            conflict.parent.mkdir(parents=True, exist_ok=True)
            sentinel = (
                b"-- Deliberately modified external proof for the qualification.\n"
            )
            with conflict.open("xb") as stream:
                stream.write(sentinel)
            try:
                withheld = run("existing-modification", restore, 2)
                assert (
                    withheld["status"] == "UNKNOWN"
                    and conflict.read_bytes() == sentinel
                )
                assert all(not (root / p).exists() for p in paths[:-1])
            finally:
                if conflict.read_bytes() == sentinel:
                    conflict.unlink()
            owned = list(paths)
            absent = run("restored-on-upstream", restore, 1)
            again = run("repeat-on-upstream", restore, 1)
            native = run("upstream-native", [str(root / KIT / "check"), CLAIM], 1)
            assert native["expected"] == "absent" and native["observed"] == "present"
            assert (
                set(absent["restored"]) == {str(p) for p in paths}
                and again["restored"] == []
            )
            for item in [absent, again]:
                assert item["adoption"] == adoption and item["gate"]["results"][
                    CLAIM
                ] == dict(status="FAIL", **native)
            assert (
                git("diff", "--name-only", "HEAD") == ""
                and git("rev-parse", "HEAD") == UPSTREAM
            )
            audit = run(
                "audit",
                [
                    "mathgraph-assure",
                    "audit",
                    "--state",
                    str(state),
                    "--session",
                    SESSION,
                ],
                0,
            )
            assert audit["status"] == "VERIFIED"
            summary = {
                "adoption": adoption,
                "integration_tree": MERGE_TREE,
                "before_restore": "UNKNOWN",
                "modified_evidence": "UNKNOWN",
                "restored": len(absent["restored"]),
                "repeat_restored": len(again["restored"]),
                "upstream": "FAIL",
                "upstream_commit": UPSTREAM,
                "integration": "PASS",
                "tracked_upstream_changes": [],
                "audit_entries": len(audit["entries"]),
            }
            (out / "summary.json").write_text(
                json.dumps(summary, sort_keys=True, indent=2) + "\n"
            )
        finally:
            if merge_started:
                git("merge", "--abort")
            for p in owned:
                if (root / p).exists():
                    data = subprocess.check_output(
                        ["git", "-C", str(root), "cat-file", "blob", f"{PIN}:{p}"]
                    )
                    if (root / p).read_bytes() != data:
                        raise ValueError(f"preserving unexpected contents at {p}")
                    (root / p).unlink()
            git("checkout", "--quiet", "--detach", initial)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("root", "state", "out"):
        p.add_argument("--" + n, type=Path, required=True)
    main(**vars(p.parse_args()))
