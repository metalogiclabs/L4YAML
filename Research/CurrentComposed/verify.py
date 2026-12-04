import pathlib, re, subprocess
def git(*a):
    return subprocess.check_output(['git',*a],text=True)
for fn in git('diff','--name-only','HEAD').splitlines():
    assert fn.startswith('Tests/Guards/Proofs/') and fn.endswith('.lean'), fn
    old=git('show','HEAD:'+fn)
    new=pathlib.Path(fn).read_text()
    def structure(s):
        return re.sub(r'(def\s+(expected\w*)\s*:\s*String\s*:=\s*")([^"]*)"',lambda m: observation_2(m),s)
    def observation_2(m):
        prefix,name,body=m.groups()
        if re.search('ceiling|limit|budget|threshold|expectedOn$|allow|refused',name,re.I):return m[0]
        return prefix+re.sub(r'(?<=[=:])[0-9]+','N',body)+'"'
    assert structure(old)==structure(new), 'unreviewed or non-observational change: '+fn

