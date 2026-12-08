"""Item 583 source-pinned producer pricing; diagnostic only.
Flip nested coverage options without changing the outer route or floor types.
Ring 1: consumer parameter and helper interfaces.
Ring 2: corresponding park constructors and selected immediate relay/birth.
Restore source after every invocation; diagnostics are not proof admission.
"""
import pathlib, subprocess, sys
p=pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
assert subprocess.check_output(["git","hash-object",str(p)],text=True).strip()=="0a8194eaef81229d12306ef6ed4a9279978aceab"
src=p.read_text().splitlines(keepends=True)
ring1=(27205,27450,29344,29960)
ring2=ring1+(2768,2987,3311,28089,37088)
selected={"ring1":ring1,"ring2":ring2}[sys.argv[1]]
for pos in selected:
    line=src[pos-1]
    assert "IndentStackCover.Covered lo " in line and line.count("∨ True)")==1,(pos,line)
    src[pos-1]=line.replace("∨ True)","∨ False)",1)
p.write_text("".join(src))
