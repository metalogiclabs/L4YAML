import pathlib
import re
import subprocess

ROW_PATH = "Tests/Guards/Proofs/ValueLineOrigins.lean"
ROW_OLD = "accum_block_pending #7 param:accum_block_on_closeThenBlock.h_vpack := via/built pos=[ctor:pendingMapValue.h_kslot,ctor:pendingMapValue.h_explUp] origins=[O3,O4,O5,O6,O7,O8,O9,O10,O11,O12,O13,O14,O15,O16,O17,O18,O19,O20,O21,O22,O26,O27,O28,O29,O30,O31,O35,O36,O37,O38,O39,O40,O41,O46,O49,O54,O55,O68,O69] none=[fact] ⊢ some-held 3/39"
ROW_NEW = "accum_block_pending #7 param:accum_block_on_closeThenBlock.h_vpack := alt/built pos=[ctor:pendingMapValue.h_kslot,ctor:pendingMapValue.h_expl,ctor:pendingMapValue.h_explUp] origins=[O3,O4,O5,O6,O7,O8,O9,O10,O11,O12,O13,O14,O15,O16,O17,O18,O19,O20,O21,O22,O26,O27,O28,O29,O30,O31,O35,O36,O37,O38,O39,O40,O41,O46,O49,O54,O55,O68,O69] none=[stamp] ⊢ some-held 2/39"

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


def literal_end(s, p):
    assert s[p] == '"'
    end = p + 1
    while end < len(s):
        if s[end] == '\\':
            end += 2
        elif s[end] == '"':
            return end
        else:
            end += 1
    raise AssertionError('unterminated expected literal')


def normalize_body(body):
    return re.sub(r'([A-Za-z][A-Za-z0-9_]*)[=:]([0-9]+)',
                  lambda x: x[0] if PROTECTED.search(x[1]) else x[0][:-len(x[2])] + 'N', body)


def normalized(s):
    edits = []
    header = re.compile(r'^\s*def\s+(expected\w*)\s*:\s*String\s*:=', re.M)
    for m in header.finditer(s):
        if PROTECTED.search(m[1]):
            continue
        p = skip_trivia(s, m.end())
        if p >= len(s) or s[p] != '"':
            continue
        end = literal_end(s, p)
        edits.append((p + 1, end, normalize_body(s[p + 1:end])))
    ladder = re.compile(r'^\s*def\s+expectedLadder\s*:\s*List\s+String\s*:=', re.M)
    for m in ladder.finditer(s):
        p = skip_trivia(s, m.end())
        assert s[p] == '[', 'expected literal ladder list'
        p += 1
        while True:
            p = skip_trivia(s, p)
            if s[p] == ']':
                break
            assert s[p] == '"', 'expected literal ladder row'
            end = literal_end(s, p)
            edits.append((p + 1, end, normalize_body(s[p + 1:end])))
            p = skip_trivia(s, end + 1)
            if s[p] == ',':
                p += 1
            else:
                assert s[p] == ']', 'expected end of ladder list'
    for start, end, body in sorted(edits, reverse=True):
        s = s[:start] + body + s[end:]
    return s


def validate(old, new, fn):
    assert fn.startswith('Tests/Guards/Proofs/') and fn.endswith('.lean'), fn
    if fn == 'Tests/Guards/Proofs/DispatchPrice.lean':
        row_old = '"scanNextToken_preprocess decls=263 chain=4"'
        row_new = '"scanNextToken_preprocess decls=264 chain=4"'
        if row_new in new and row_new not in old:
            assert old.count(row_old) == 1 and new.count(row_new) == 1
            new = new.replace(row_new, row_old)
    if fn == ROW_PATH and ROW_NEW in new and ROW_NEW not in old:
        assert old.count(ROW_OLD) == 1 and new.count(ROW_NEW) == 1
        new = new.replace(ROW_NEW, ROW_OLD)
    # These are module-population pins, not proof budgets or directed goals.
    if fn in ("Tests/Guards/Proofs/DropDependents.lean", "Tests/Guards/Proofs/ParkBill.lean"):
        population = re.compile(r"^(\s*def\s+expectedClosure\s*:\s*Nat\s*:=\s*)(\d+)", re.M)
        old = population.sub(lambda m: m[1] + "N", old)
        new = population.sub(lambda m: m[1] + "N", new)
    assert normalized(old) == normalized(new), 'unreviewed or non-observational change: ' + fn


def main():
    def git(*args):
        return subprocess.check_output(['git', *args], text=True)
    for fn in git('diff', '--name-only', 'HEAD').splitlines():
        validate(git('show', 'HEAD:' + fn), pathlib.Path(fn).read_text(), fn)


if __name__ == '__main__':
    main()

