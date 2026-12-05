"""Compare the two production parsers and three writer entry points to independent YAML nodes."""
import itertools
import json
from pathlib import Path
import subprocess
import sys

import yaml


def identity(node):
    if isinstance(node, yaml.ScalarNode):
        value = node.value
    elif isinstance(node, yaml.SequenceNode):
        value = [identity(child) for child in node.value]
    else:
        value = [[identity(k), identity(v)] for k, v in node.value]
    return [node.id, node.tag, value]


def compose(source):
    a = identity(yaml.compose(source, Loader=yaml.SafeLoader))
    b = identity(yaml.compose(source, Loader=yaml.CSafeLoader))
    assert a == b, (source, a, b)
    return a


def document(directive, body):
    return (directive + '\n---\n' if directive else '') + body + '\n'


def fixtures():
    inputs = {}
    shapes = {
        'scalar': '{}', 'flow-sequence': '[{}]', 'mapping-value': 'x: {}',
        'mapping-key': '{{{}: x}}', 'block-sequence': '- {}', 'comment': '{} # retained'
    }
    handles = {
        'standard': ('', '!!{}'),
        'secondary-local': ('%TAG !! !!', '!!{}'),
        'primary-local': ('%TAG ! !!', '!{}'),
        'named-local': ('%TAG !e! !!', '!e!{}'),
        'verbatim-local': ('', '!<!!{}>'),
        'named-uri': ('%TAG !e! tag:example.org,2026:', '!e!{}'),
        'standard-redeclared': ('%TAG !! tag:yaml.org,2002:', '!!{}'),
        'unrelated-primary': ('%TAG ! !x-', '!!{}')
    }
    for (t, v), (h,(directive, tag)), (shape,fmt) in itertools.product(
        [('int','5'), ('bool','true'), ('float','1.25'), ('null','null'), ('str','plain')],
        handles.items(), shapes.items()
    ):
        inputs[f'{h}/{t}/{shape}'] = document(directive, fmt.format(tag.format(t) + ' ' + v))
    for typ, body in [('map','{x: y}'), ('seq','[x, y]')]:
        for name,(direc, tag) in handles.items():
            inputs[f'{name}/{typ}/collection'] = document(direc, tag.format(typ) + ' ' + body)
    inputs.update({
        'collision-standard': document('%TAG !e! !!','!!int  5'),
        'collision-local': document('%TAG !e! !!','!e!int 5'),
        'quoted-local': document('%TAG !! !!',"!!int '5'"),
        'scalar-mismatch': document('%TAG !! !!','!!int nope'),
        'tag-and-anchor': document('%TAG !! !!','!!int &a 5'),
        'two-handles-same-document': document('%TAG !e! !!','[!!int 5, !e!int 5]'),
        'two-directives': document('%TAG !e! !!\n%TAG !! tag:example.org,2026:', '[!e!int 5, !!int 5]'),
        'verbatim-percent': document('','!<!!a%21> x'),
        'named-percent': document('%TAG !e! !!','!e!a%21 x'),
        'unicode-percent': document('%TAG !e! !!','!e!caf%C3%A9 x'),
        'standard-literal-uri': document('','!<tag:yaml.org,2002:int> 5'),
        'implicit': document('','5')
    })
    return inputs


def main():
    exe = str(Path(sys.argv[1]).resolve())
    rows, failures = [], []
    for name, src in fixtures().items():
        expected = compose(src)
        res = subprocess.run([exe,src], capture_output=True, text=True)
        if res.returncode:
            failures.append([name,'execution',res.stderr]); continue
        obj = json.loads(res.stdout)
        if not obj['parse_agrees']:
            failures.append([name,'raw parsers disagree'])
        for row in obj['rows']:
            if not row['reparse_agrees']:
                failures.append([name,row['mode'],'reparsers disagree'])
            for writer in ['legacy','indexed','comments']:
                out = row[writer]
                try:
                    actual = compose(out)
                except yaml.YAMLError as e:
                    actual = str(e)
                if expected != actual:
                    failures.append([name,row['mode'],writer,out,expected,actual])
                if name.endswith('/comment') and writer == 'comments' and '# retained' not in out:
                    failures.append([name,row['mode'],'missing comment'])
        # PyYAML normalizes URI escapes. Independently pin their original spelling
        # for YAML 1.2.2 §5.6 as well as checking the composed documents.
        escaped = {'verbatim-percent': '!!a%21', 'named-percent': '!!a%21',
                   'unicode-percent': '!!caf%C3%A9'}.get(name)
        if escaped:
            if not any('<'+escaped+'>' in ev for ev in obj['events']):
                failures.append([name,'escaped event tag',obj['events']])
            for row in obj['rows']:
                for writer in ['legacy','indexed','comments']:
                    if '!<'+escaped+'>' not in row[writer]:
                        failures.append([name,row['mode'],'escaped output tag',writer,row[writer]])
        if name in ('collision-standard','collision-local'):
            desired = expected[1]
            if not any('<'+desired+'>' in ev for ev in obj['events']):
                failures.append([name,'events',obj['events']])
            if obj['schema_int'] != (name == 'collision-standard') or obj['schema_str'] != (name == 'collision-local'):
                failures.append([name,'schema',obj['schema_int'],obj['schema_str']])
        rows.append(dict(name=name,input=src,reference=expected,result=obj))
    report=dict(pyyaml=yaml.__version__,documents=len(rows),
                round_trips=sum(len(r['result']['rows'])*3 for r in rows),
                failures=failures,observations=rows)
    Path(sys.argv[2]).write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(f"{report['documents']} documents, {report['round_trips']} round trips, {len(failures)} failed checks")
    for failure in failures[:8]: print(failure)
    return bool(failures)


if __name__=='__main__':
    sys.exit(main())
