"""Exact item561 conflict map: preserve PR observation seeds and owner comments.
All conflicted code must match modulo decimal observations; no blanket ours/theirs."""
import json, os, pathlib, re, subprocess
def git(*args):
    return subprocess.check_output(["git", *args], text=True)
def blob(rev, path):
    return subprocess.check_output(["git","show",rev+":"+path])
m=json.load(open("../evidence/Research/RemainingPRs/item561-ownership-manifest.json"))
old,owner,base=(m[k] for k in ("old","owner","base"))
assert os.environ["PR"]=="392" and os.environ["OWNER"]==owner
assert git("rev-parse","HEAD").strip()==old
assert git("rev-parse","MERGE_HEAD").strip()==owner
assert git("merge-base",old,owner).strip()==base
op,pp=set(m["ownerPaths"]),set(m["prPaths"])
assert set(git("diff","--name-only",base,owner).splitlines())==op
assert set(git("diff","--name-only",base,old).splitlines())==pp
assert set(git("diff","--name-only","--diff-filter=U").splitlines())==set(m["stages"])
pattern=re.compile(rb"(?m)^<<<<<<< HEAD\n(.*?)^=======\n(.*?)^>>>>>>> "+owner.encode()+rb"\n",re.S)
def split(side):
    lines=side.splitlines(keepends=True)
    comments=[x for x in lines if x.lstrip().startswith(b"--")]
    code=[x for x in lines if not x.lstrip().startswith(b"--")]
    assert len(code)==1,code
    core,sep,comment=code[0].partition(b"  --")
    return comments,core.rstrip(b"\n"),sep+comment if sep else b""
for path,stages in sorted(m["stages"].items()):
    for n,rev in enumerate((base,old,owner),1):
        assert git("rev-parse",f":{n}:{path}").strip()==stages[n-1],path
        assert subprocess.check_output(["git","show",f":{n}:{path}"])==blob(rev,path)
    f=pathlib.Path(path); data=f.read_bytes(); matches=list(pattern.finditer(data))
    assert len(matches)==1,path
    h=matches[0]
    ac,a,at=split(h[1]); bc,b,bt=split(h[2])
    assert re.sub(rb"\d+",b"N",a).strip()==re.sub(rb"\d+",b"N",b).strip(),path
    # Preserve every PR numeric seed (including protected fields), not a sum of counts.
    # Owner comments are retained, including the one inline history extension.
    assert not at or bt.endswith(at[4:]),path
    comments=ac+[x for x in bc if x not in ac]
    replacement=b"".join(comments)+a+(bt.rstrip(b"\n") if bt else at.rstrip(b"\n"))+b"\n"
    data=data[:h.start()]+replacement+data[h.end():]
    assert not any(x in data for x in (b"<<<<<<< HEAD",b">>>>>>> "+owner.encode())),path
    f.write_bytes(data);subprocess.check_call(["git","add",path])
    print("Preserved PR snapshot + owner history:",path)
assert not git("diff","--name-only","--diff-filter=U").strip()
assert set(git("diff","--cached","--name-only",old).splitlines())<=op
assert set(git("diff","--cached","--name-only",owner).splitlines())<=pp
for path in sorted(op-pp):
    assert subprocess.check_output(["git","show",":"+path])==blob(owner,path),path
for path in sorted(pp-op):
    assert subprocess.check_output(["git","show",":"+path])==blob(old,path),path
print("All exact parent scopes verified; compiler must freshly measure all observations.")
