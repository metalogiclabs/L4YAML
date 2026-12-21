"""Check frozen declarations against both PR heads after name disambiguation."""
from pathlib import Path
import re
import subprocess

d = "L4YAML/Proofs/Serialization/TraceOf/"
cmp = Path(__file__).with_name("Comparison.lean").read_text()
guard = Path("Tests/Guards/Proofs/RootBlockIndent.lean").read_text()
refs = {"627": "83f858eb49206649ba29d48c67d2ea4de7e7faf4",
        "656": "a41852435f28b46e4e1f4f378219f56a59ff0d1a"}
def show(ref, path):
    return subprocess.check_output(["git", "show", ref + ":" + path], text=True)

def section(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i)].strip()

for n, ref in refs.items():
    historical = show(ref, d + "Document.lean")
    node = show(ref, d + "Node.lean")
    old = re.sub(r"(\w+)" + n + r"\b", r"\1", cmp).replace("def Trace (", "def TraceOf (")
    segments = [section(node, "mutual\n", "  /-- Event-annotated `SImplicitKey"),
                section(historical, "inductive TLBareDocument", "/-- Annotated `[205]"),
                section(historical, "inductive TLYamlStream", "\n\n"),
                section(historical, "def TraceOf (input", "\n\n")]
    if n == "627":
        scalar = show(ref, "L4YAML/Surface/Scalars.lean")
        for name in ["SLNbLiteralText", "SBNbLiteralNext", "SLLiteralContent", "SCLLiteral"]:
            segments.append(section(scalar, "inductive " + name + " :", "\n\n"))
    else:
        segments.append(section(show(ref, d+"Leaves.lean"), "def BlockScalarEnd ", "\n\n"))
        assert section(historical, "def RootBlockIndent ", "\n\n") in guard
    for chunk in segments:
        assert chunk in old, (n, chunk[:65])
    assert node[node.index("  inductive TImplicitKey"):] == Path(d+"Node.lean").read_text().split("  /-- Event-annotated `SImplicitKey`. -/\n")[1]
    print(n, ref, "declarations match")
