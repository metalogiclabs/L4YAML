import json,sys,yaml
from pathlib import Path
rows=json.loads(Path(sys.argv[1]).read_text())
results=[]
for row in rows:
    assert row['parsers_agree']
    for result in row['results']:
        for loader in [yaml.SafeLoader,yaml.CSafeLoader]:
            before=yaml.compose(row['source'],Loader=loader)
            after=yaml.compose(result['output'],Loader=loader)
            results.append({'source':row['source'],'config':result['config'],'loader':loader.__name__,
                'tag_before':before.tag,'tag_after':after.tag,'content_before':before.value,'content_after':after.value,
                'preserved':(before.tag,before.value)==(after.tag,after.value)})
report={'comparisons':len(results),'semantic_mismatches':sum(not r['preserved'] for r in results),'results':results}
Path(sys.argv[2]).write_text(json.dumps(report,indent=2))
print(report['comparisons'],report['semantic_mismatches'])
