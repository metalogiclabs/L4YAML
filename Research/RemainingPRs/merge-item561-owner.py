"""Resolve the sole reviewed #302 conflict, preserving all other auto-merged bytes."""
import json, os, pathlib, re, subprocess
def git(*args):
    return subprocess.check_output(["git", *args], text=True)
def blob(rev, path):
    return subprocess.check_output(["git","show",rev+":"+path])
m=json.load(open("../evidence/Research/RemainingPRs/item561-core-manifest.json"))
old,owner,base=(m[k] for k in ("old","owner","base"))
assert os.environ["PR"]=="302" and os.environ["OWNER"]==owner
assert git("rev-parse","HEAD").strip()==old
assert git("rev-parse","MERGE_HEAD").strip()==owner
assert git("merge-base",old,owner).strip()==base
op,pp=set(m["ownerPaths"]),set(m["prPaths"])
assert set(git("diff","--name-only",base,owner).splitlines())==op
assert set(git("diff","--name-only",base,old).splitlines())==pp
census=m["conflicts"][0]
assert set(git("diff","--name-only","--diff-filter=U").splitlines())=={census}
b,o,p=blob(base,census),blob(owner,census),blob(old,census)
for stage,data in ((1,b),(2,p),(3,o)):
    assert subprocess.check_output(["git","show",f":{stage}:{census}"])==data
pat=rb'(?m)^  "population=[^"\n]+"$'
def literal(data):
    matches=re.findall(pat,data)
    assert len(matches)==1,matches
    return matches[0]
# All conflicting text must be exactly the two known measured literals.
path=pathlib.Path(census)
merged=path.read_bytes()
marker=b"<<<<<<< HEAD\n"+literal(p)+b"\n=======\n"+literal(o)+b"\n>>>>>>> "+owner.encode()+b"\n"
assert merged.count(marker)==1,"unexpected conflict hunk"
resolved=merged.replace(marker,literal(o)+b"\n")
assert not any(x in resolved for x in (b"<<<<<<<",b">>>>>>>",b"======="))
# Independently merge the normalized literals: preserves both parents' comments.
import tempfile
with tempfile.TemporaryDirectory() as d:
    files=[]
    for name,data in (("pr",p),("base",b),("owner",o)):
        q=pathlib.Path(d)/name
        q.write_bytes(data.replace(literal(data),literal(o)))
        files.append(str(q))
    assert subprocess.check_output(["git","merge-file","-p",*files])==resolved
path.write_bytes(resolved)
subprocess.check_call(["git","add",census])
assert not git("diff","--name-only","--diff-filter=U").strip()
assert set(git("diff","--cached","--name-only",old).splitlines())<=op
assert set(git("diff","--cached","--name-only",owner).splitlines())<=pp
for path in sorted(op-pp):
    assert subprocess.check_output(["git","show",":"+path])==blob(owner,path),path
for path in sorted(pp-op):
    assert subprocess.check_output(["git","show",":"+path])==blob(old,path),path
print("Exact parent scope verified; sole measured census literal seeded; automatic overlap preserved",sorted(op&pp))
