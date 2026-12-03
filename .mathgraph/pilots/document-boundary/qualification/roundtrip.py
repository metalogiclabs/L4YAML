"""Fork qualification. Use only a disposable worktree with the candidate grammar and installed tools."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import time

PIN = "7966a7fafe5499800f14e86019af26c61e82e733"
FILES = [
    "L4YAML/Proofs/Serialization/TraceOf/" + n + ".lean"
    for n in ("DocBridge", "Document")
]
KEY = "bare-second-document"


def run(argv, root, expected, data=None):
    start = time.perf_counter()
    proc = subprocess.run(
        argv, cwd=root, input=data, capture_output=True, text=True, timeout=600
    )
    if proc.returncode != expected:
        raise RuntimeError(
            f"{argv[0]} exited {proc.returncode}, expected {expected}: {proc.stderr[-850:]} {proc.stdout[-400:]}"
        )
    return json.loads(proc.stdout), round(time.perf_counter() - start, 3)


def main(root, kit, state, out):
    root, kit, state, out = [p.resolve() for p in (root, kit, state, out)]
    out.mkdir(parents=True, exist_ok=True)
    pilot = str(kit / "pilot")
    cmd = [pilot, "--root", str(root), "--state", str(state)]

    def probe(kind, args, rc=0, payload=None):
        r, secs = run(args, root, rc, payload)
        (out / (kind + ".json")).write_text(
            json.dumps(
                {"seconds": secs, "exit": rc, "receipt": r}, indent=2, sort_keys=True
            )
            + "\n"
        )
        return r

    edited = {n: (root / n).read_bytes() for n in FILES}
    old = {
        n: subprocess.check_output(["git", "show", PIN + ":" + n], cwd=root)
        for n in FILES
    }
    if any(edited[n] == old[n] for n in FILES):
        raise ValueError("expected the repaired document grammar and bridge")
    adopt = probe("adoption", [*cmd, "adopt", "--agent", "devin"])
    aid = adopt["adoption"]
    assert aid and json.loads((state / "adoption.json").read_text())["id"] == aid
    config = json.loads((root / ".devin/hooks.v1.json").read_text())
    handler = adopt["installed"]["handler"]
    assert handler in config["PostToolUse"]
    callback = shlex.split(handler["hooks"][0]["command"])
    if callback[-2:] != ["--state", str(state)]:
        raise ValueError("unrecognized pilot handler")
    session = "fork-reuse"

    def hook(label):
        message = json.dumps(
            {
                "hook_event_name": "PostToolUse",
                "cwd": str(root),
                "session_id": session,
                "tool_name": "edit",
            }
        )
        return probe(label, callback, 0, message)["hookSpecificOutput"][
            "additionalContext"
        ]

    def direct(label, rc):
        return probe(label, [str(kit / "check"), KEY], rc)

    samples = ["&a\n*a", "&a\n---", "&a\n...\n&a", "&a [*a]"]
    native_runtime = ["lake", "env", "lean", "--run", str(kit / "native/Observe.lean")]

    try:
        good = direct("native-repaired", 0)
        normal = probe("runtime-repaired", native_runtime)
        assert set(normal) == set(samples)
        assert all(
            normal[samples[0]][k] == v
            for k, v in {
                "scan": True,
                "state": True,
                "shape": False,
                "parse": False,
                "anchor_alias_events": True,
            }.items()
        )
        assert all(
            normal[s][k]
            for s in samples[1:]
            for k in ("scan", "state", "shape", "parse")
        )
        assert normal[samples[-1]]["anchor_alias_events"]
        first = probe("gate-repaired", [*cmd, "gate", "--session", session])
        assert first["results"][KEY]["status"] == "PASS"
        for name, content in old.items():
            (root / name).write_bytes(content)
        bad = direct("native-regression", 1)
        assert probe("runtime-regression", native_runtime) == normal
        assert (
            good["case"] == bad["case"] == {"input": samples[0], "consumer": "TraceOf"}
        )
        assert good["observed"] == "absent" and bad["observed"] == "present"
        red = hook("devin-hook-regression")
        assert (
            '"bare-second-document": "FAIL"' in red
            and '"observed": "present"' in red
            and '"expected": "absent"' in red
        )
        failed = probe("gate-regression", [*cmd, "gate", "--session", session], 1)
        assert failed["results"][KEY]["status"] == "FAIL" and failed["adoption"] == aid
    finally:
        for name, content in edited.items():
            (root / name).write_bytes(content)
    recovered = hook("devin-hook-restored")
    assert '"bare-second-document": "PASS"' in recovered
    final = probe("gate-restored", [*cmd, "gate", "--session", session])
    assert final["results"][KEY]["status"] == "PASS" and final["adoption"] == aid
    # Withdraw the reviewed proof in this disposable fixture. A missing proof must not produce a pass.
    path = kit / "native/Absence.lean"
    original = path.read_bytes()
    try:
        path.write_bytes(original + b"\n-- qualification: withdrawn proof digest\n")
        u = probe("gate-withdrawn", [*cmd, "gate", "--session", session], 2)
        assert u.get("status") == "UNKNOWN" or u["results"][KEY]["status"] == "UNKNOWN"
    finally:
        path.write_bytes(original)
    restored = probe("gate-after-withdrawal", [*cmd, "gate", "--session", session])
    assert restored["adoption"] == aid and restored["results"][KEY]["status"] == "PASS"
    aud = probe("audit", [*cmd, "audit", "--session", session])
    assert aud["status"] == "VERIFIED"
    print(
        json.dumps(
            {
                "adoption": aid,
                "verdicts": ["PASS", "FAIL", "PASS", "UNKNOWN", "PASS"],
                "audit_entries": len(aud["entries"]),
                "runtime_checks": normal[samples[0]],
            }
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ["root", "kit", "state", "out"]:
        p.add_argument("--" + name, required=True, type=Path)
    main(**vars(p.parse_args()))
