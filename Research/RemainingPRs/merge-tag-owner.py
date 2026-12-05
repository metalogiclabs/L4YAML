"""Resolve only the reviewed merge overlap and verify every changed path against its parent."""
import json, os, pathlib, re, subprocess
def git(*args):
    return subprocess.check_output(["git", *args], text=True)
def show(rev, path):
    return subprocess.check_output(["git", "show", rev+":"+path])
m=json.load(open("../evidence/Research/RemainingPRs/merged-tag-manifest.json"))[os.environ["PR"]]
old=m["old"]; owner=os.environ["OWNER"]; base="0f742ff2312863fd240110f178b7a6c6b2cdf469"
assert git("rev-parse","HEAD").strip()==old
assert git("rev-parse","MERGE_HEAD").strip()==owner
op=set(m["ownerPaths"]); pp=set(m["prPaths"]); overlap=op&pp
census="Tests/Guards/Proofs/DeadDeclarationCensus.lean"; blue="Blueprint/04-capstones.md"
assert overlap==({census,blue} if os.environ["PR"]=="302" else {census})
unmerged=set(git("diff","--name-only","--diff-filter=U").splitlines())
assert unmerged<=overlap,unmerged
pat=rb'(?m)^  "population=[^"\n]+"$'
def literal(s):
    a=re.findall(pat,s)
    assert len(a)==1,a
    return a[0]
b=show(base,census); o=show(owner,census); p=show(old,census)
assert b.replace(literal(b),literal(o))==o,"owner census changed beyond reviewed literal"
# Preserve all PR comments, seed only owner observation; native census measures merged tree.
pathlib.Path(census).write_bytes(p.replace(literal(p),literal(o)))
subprocess.check_call(["git","add",census])
if blue in overlap:
    b=show(base,blue); o=show(owner,blue); p=show(old,blue)
    before=b"`parseYaml \xe2\x88\x98 emit` and `parseYaml \xe2\x88\x98 dump` recover content-equivalent\nvalues."
    after=b"For grammable values, `parseYaml \xe2\x88\x98 emit` recovers content-equivalent values.\n`parseYaml \xe2\x88\x98 dump` is checked for concrete instances; this group does not\nestablish universal dump, tag or resolved-value preservation."
    assert b.count(before)==1 and p.count(before)==1
    assert b.replace(before,after)==o,"owner blueprint changed beyond reviewed paragraph"
    pathlib.Path(blue).write_bytes(p.replace(before,after))
    subprocess.check_call(["git","add",blue])
assert not git("diff","--name-only","--diff-filter=U").strip()
# Index vs first parent may change only owner paths; all owner-only paths exactly match owner.
assert set(git("diff","--cached","--name-only",old).splitlines())<=op
assert set(git("diff","--cached","--name-only",owner).splitlines())<=pp
for path in sorted(op-pp):
    assert subprocess.check_output(["git","show",":"+path])==show(owner,path),path
for path in sorted(pp-op):
    assert subprocess.check_output(["git","show",":"+path])==show(old,path),path
print("Exact parent scope verified; overlap resolved:",sorted(overlap))
