import re, sys
from pathlib import Path
r=Path(sys.argv[1])
for filename,pattern in [('adversarial.log',r'^=== Results: (\d+)/(\d+) passed ===$'),('native-suites.log',r'^Verified:\s*(\d+)/(\d+)\s*$')]:
    s=(r/filename).read_text()
    matches=re.findall(pattern,s,re.M)
    if len(matches)!=1 or matches[0][0]!=matches[0][1] or '✗' in s or re.search(r'^\s*[1-9]\d* FAILED\s*$',s,re.M):
        raise SystemExit(filename+' contains failing or uninterpretable verdicts '+str(matches))
    print(filename,*matches[0])
