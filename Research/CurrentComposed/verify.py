import pathlib
import re
import subprocess

PROTECTED = re.compile(r'ceiling|limit|budget|threshold|expectedOn$|allow|refused', re.I)


def skip_trivia(s, p):
    while p < len(s):
        if s[p].isspace():
            p += 1
        elif s.startswith('--', p):
            q = s.find('\n', p)
            p = len(s) if q < 0 else q + 1
        elif s.startswith('/-', p):
            p += 2
            depth = 1
            while depth:
                assert p < len(s), 'unterminated Lean comment'
                if s.startswith('/-', p):
                    depth += 1
                    p += 2
                elif s.startswith('-/', p):
                    depth -= 1
                    p += 2
                else:
                    p += 1
        else:
            break
    return p


def normalized(s):
    edits = []
    header = re.compile(r'^\s*def\s+(expected\w*)\s*:\s*String\s*:=', re.M)
    for m in header.finditer(s):
        if PROTECTED.search(m[1]):
            continue
        p = skip_trivia(s, m.end())
        if p >= len(s) or s[p] != '"':
            continue
        end = p + 1
        while end < len(s):
            if s[end] == '\\':
                end += 2
            elif s[end] == '"':
                break
            else:
                end += 1
        assert end < len(s), 'unterminated expected literal'
        body = s[p + 1:end]
        body = re.sub(r'([A-Za-z][A-Za-z0-9_]*)[=:]([0-9]+)',
                      lambda x: x[0] if PROTECTED.search(x[1]) else x[0][:-len(x[2])] + 'N', body)
        edits.append((p + 1, end, body))
    for start, end, body in reversed(edits):
        s = s[:start] + body + s[end:]
    return s


def validate(old, new, fn):
    assert fn.startswith('Tests/Guards/Proofs/') and fn.endswith('.lean'), fn
    assert normalized(old) == normalized(new), 'unreviewed or non-observational change: ' + fn


def main():
    def git(*args):
        return subprocess.check_output(['git', *args], text=True)
    for fn in git('diff', '--name-only', 'HEAD').splitlines():
        validate(git('show', 'HEAD:' + fn), pathlib.Path(fn).read_text(), fn)


if __name__ == '__main__':
    main()
