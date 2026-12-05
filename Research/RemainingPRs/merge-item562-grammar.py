"""Resolve only the 21 reviewed observation conflicts, bound to exact parents.
Preserve every PR observation seed and owner history; the compiler remeasures."""
import json, os, pathlib, re, subprocess, hashlib
def git(*args):
    return subprocess.check_output(["git", *args], text=True)
def blob(rev,path):
    return subprocess.check_output(["git","show",rev+":"+path])
m=json.load(open("../evidence/Research/RemainingPRs/item562-grammar-manifest.json"))
old,owner,base=(m[k] for k in ("old","owner","base"))
assert os.environ["PR"]=="384" and os.environ["OWNER"]==owner
assert git("rev-parse","HEAD").strip()==old
assert git("rev-parse","MERGE_HEAD").strip()==owner
assert git("merge-base",old,owner).strip()==base
op,pp=set(m["ownerPaths"]),set(m["prPaths"])
assert set(git("diff","--name-only",base,owner).splitlines())==op
assert set(git("diff","--name-only",base,old).splitlines())==pp
assert set(git("diff","--name-only","--diff-filter=U").splitlines())==set(m["hunks"])
pattern=re.compile(rb"(?m)^<<<<<<< HEAD\n(.*?)^=======\n(.*?)^>>>>>>> "+owner.encode()+rb"\n",re.S)
def split(side):
    lines=side.splitlines(keepends=True)
    comments=[x for x in lines if x.lstrip().startswith(b"--")]
    code=[x for x in lines if not x.lstrip().startswith(b"--")]
    assert len(code) in (1,2),code
    return comments,code
def digest(x): return hashlib.sha256(x).hexdigest()[:16]
def resolve(a,b,path):
    ac,aa=split(a);bc,bb=split(b)
    assert len(aa)==len(bb),path
    result=[]
    for x,y in zip(aa,bb):
        xx,sep,at=x.rstrip(b"\n").partition(b"  --")
        yy,sep2,bt=y.rstrip(b"\n").partition(b"  --")
        norm=lambda s:re.sub(rb"\d+",b"N",s).strip()
        # Only ValueLinePacks has the reviewed helper-list difference.
        if path.endswith("/ValueLinePacks.lean"):
            yy=yy.replace(b"helpers=[frameChainUnion,frameChainUnionD]",b"helpers=[frameChainUnionD]")
        assert norm(xx)==norm(yy),path
        assert not sep or (sep2 and bt.endswith(at)),path
        result.append(xx+(sep2+bt if sep2 else sep+at)+b"\n")
    return b"".join(ac+[x for x in bc if x not in ac]+result)
count=0
for path,hashes in sorted(m["hunks"].items()):
    for n,rev in enumerate((base,old,owner),1):
        assert git("rev-parse",f":{n}:{path}").strip()==git("rev-parse",f"{rev}:{path}").strip(),path
        assert subprocess.check_output(["git","show",f":{n}:{path}"])==blob(rev,path)
    f=pathlib.Path(path);data=f.read_bytes();matches=list(pattern.finditer(data))
    assert len(matches)==len(hashes),path
    for h,expected in zip(matches,hashes):
        assert [digest(h[1]),digest(h[2])]==expected,(path,digest(h[1]),digest(h[2]))
    for h in reversed(matches):
        data=data[:h.start()]+resolve(h[1],h[2],path)+data[h.end():]
        count+=1
    assert not any(x in data for x in (b"<<<<<<< HEAD",b">>>>>>> "+owner.encode())),path
    f.write_bytes(data);subprocess.check_call(["git","add",path])
    print("Preserved PR snapshot + owner history:",path)
assert count==21
assert not git("diff","--name-only","--diff-filter=U").strip()
assert set(git("diff","--cached","--name-only",old).splitlines())<=op
assert set(git("diff","--cached","--name-only",owner).splitlines())<=pp
for path in sorted(op-pp):
    assert subprocess.check_output(["git","show",":"+path])==blob(owner,path),path
for path in sorted(pp-op):
    assert subprocess.check_output(["git","show",":"+path])==blob(old,path),path
print("All 21 reviewed hunks and exact parent scopes verified; fresh measurements required.")
