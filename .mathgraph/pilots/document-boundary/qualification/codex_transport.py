"""Use a real Codex CLI and a deterministic loopback provider to test feedback delivery."""

import argparse
import difflib
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from roundtrip import FILES, PIN


def patch(old, new):
    chunks = ["*** Begin Patch"]
    for name in FILES:
        chunks.append("*** Update File: " + name)
        for line in list(
            difflib.unified_diff(
                old[name].splitlines(), new[name].splitlines(), n=3, lineterm=""
            )
        )[2:]:
            chunks.append("@@" if line.startswith("@@ ") else line)
    return "\n".join([*chunks, "*** End Patch"])


def provider(edits, records):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            buf = self.rfile.read(int(self.headers["Content-Length"]))
            encoding = self.headers.get("Content-Encoding")
            if encoding == "zstd":
                buf = subprocess.check_output(["zstd", "-q", "-dc"], input=buf)
            elif encoding == "gzip":
                buf = gzip.decompress(buf)
            req = json.loads(buf)
            ctx = [
                s.get("text", "")
                for item in req.get("input", [])
                if item.get("role") == "developer"
                for s in item.get("content", [])
                if isinstance(s, dict)
                and "MathGraph edit assurance." in s.get("text", "")
            ]
            stage = len(records)
            text = ctx[-1] if ctx else ""
            ok = (
                stage == 0
                or (
                    stage == 1
                    and '"bare-second-document": "FAIL"' in text
                    and '"observed": "present"' in text
                    and '"expected": "absent"' in text
                )
                or (stage == 2 and '"bare-second-document": "PASS"' in text)
            )
            records.append(
                {"request": stage + 1, "validated": ok, "developer_hook_context": text}
            )
            if stage < 2 and ok:
                item = {
                    "type": "custom_tool_call",
                    "call_id": "change" + str(stage),
                    "name": "apply_patch",
                    "input": edits[stage],
                }
                for declared in req.get("tools", []):
                    if declared.get("type") == "namespace" and any(
                        t.get("name") == "apply_patch"
                        for t in declared.get("tools", [])
                    ):
                        item["namespace"] = declared["name"]
            else:
                item = {
                    "type": "message",
                    "role": "assistant",
                    "id": "end",
                    "content": [{"type": "output_text", "text": "Finished."}],
                }
            rid = "boundary" + str(stage)
            events = [
                {"type": "response.created", "response": {"id": rid}},
                {"type": "response.output_item.done", "item": item},
                {
                    "type": "response.completed",
                    "response": {
                        "id": rid,
                        "usage": {
                            "input_tokens": 0,
                            "output_tokens": 0,
                            "total_tokens": 0,
                        },
                    },
                },
            ]
            data = "".join(
                "event: " + e["type"] + "\ndata: " + json.dumps(e) + "\n\n"
                for e in events
            ).encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    return Handler


def main(root, state, mathgraph_source, out):
    root, state, mathgraph_source, out = [
        p.resolve() for p in (root, state, mathgraph_source, out)
    ]
    cli = shutil.which("codex")
    helper = mathgraph_source / "tests/codex_native_roundtrip.py"
    assert (
        subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=mathgraph_source, text=True
        ).strip()
        == "e1e6d302491e9925394baea70d946466cc572220"
    )
    spec = importlib.util.spec_from_file_location("native_fixture", helper)
    helpers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helpers)
    original = {
        n: subprocess.check_output(["git", "show", PIN + ":" + n], cwd=root, text=True)
        for n in FILES
    }
    candidate = {n: (root / n).read_text() for n in FILES}
    assert all(candidate[n] != original[n] for n in FILES)
    installed = json.loads(
        subprocess.check_output(
            ["mathgraph-assure", "install", "--agent", "codex", "--state", str(state)],
            text=True,
        )
    )
    command = installed["handler"]["hooks"][0]["command"]
    records = []
    out.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=Path.home(), prefix=".mathgraph-codex-") as temp:
        os.environ["CODEX_HOME"] = temp
        os.environ.pop("OPENAI_API_KEY", None)
        config = helpers.reviewed_config(cli, root, command)
        server = ThreadingHTTPServer(
            ("127.0.0.1", 0),
            provider([patch(candidate, original), patch(original, candidate)], records),
        )
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            models = json.loads(
                subprocess.check_output(
                    [cli, "debug", "models", "--bundled"], text=True
                )
            )["models"]
            model = next(
                m["slug"]
                for m in models
                if m.get("apply_patch_tool_type") == "freeform"
                and m.get("tool_mode") != "code_mode_only"
            )
            settings = {
                "model_provider": "fixture",
                "model": model,
                "model_providers.fixture.name": "loopback",
                "model_providers.fixture.base_url": f"http://127.0.0.1:{server.server_port}/v1",
                "model_providers.fixture.wire_api": "responses",
                "model_providers.fixture.requires_openai_auth": False,
                "model_providers.fixture.supports_websockets": False,
            }
            for k, v in settings.items():
                config.extend(["-c", k + "=" + json.dumps(v)])
            proc = subprocess.run(
                [
                    cli,
                    "exec",
                    "--json",
                    "--ephemeral",
                    "-C",
                    str(root),
                    "-s",
                    "workspace-write",
                    "--add-dir",
                    str(root),
                    *config,
                    "Apply the proposed change and respond to the checker.",
                ],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=480,
            )
            restored = all((root / n).read_text() == candidate[n] for n in FILES)
            receipt = {
                "working_tree_writable": all(os.access(root / n, os.W_OK) for n in FILES),
                "cli": subprocess.check_output([cli, "--version"], text=True).strip(),
                "provider": "scripted local Responses fixture",
                "cli_exit": proc.returncode,
                "requests": records,
                "source_restored_by_cli": restored,
            }
            out.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
            if (
                proc.returncode
                or not restored
                or len(records) != 3
                or not all(r["validated"] for r in records)
            ):
                raise RuntimeError(proc.stderr[-800:] + " " + proc.stdout[-750:])
        finally:
            server.shutdown()
            server.server_close()
            for n in FILES:
                if (root / n).read_text() != candidate[n]:
                    (root / n).write_text(candidate[n])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ["root", "state", "mathgraph-source", "out"]:
        p.add_argument("--" + n, required=True, type=Path)
    main(**vars(p.parse_args()))
