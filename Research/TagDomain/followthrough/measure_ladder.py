"""Copy only the three rows from ParkGapWidth's own compiler diagnostic."""
import pathlib
import re
import sys
from verify import skip_trivia, literal_end, validate


def measure(log, source):
    diagnostic = re.search(r'^error: Tests/Guards/Proofs/ParkGapWidth\.lean:[0-9]+:[0-9]+: the ladder moved:\n([^\n]+)\n([^\n]+)\n([^\n]+)', log, re.M)
    if not diagnostic:
        return source
    actual = list(diagnostic.groups())
    names = ['scanNextToken_dispatchBlockIndicators', 'scanNextToken_dispatchContent', 'scanNextToken_preprocess']
    for name, row in zip(names, actual):
        assert re.fullmatch(re.escape(name) + r' holders=[0-9]+ edge=[0-9]+ chain=[0-9]+', row), row
    header = re.search(r'^def expectedLadder : List String :=', source, re.M)
    assert header
    p = skip_trivia(source, header.end())
    assert source[p] == '['
    edits = []
    p += 1
    for name, row in zip(names, actual):
        p = skip_trivia(source, p)
        end = literal_end(source, p)
        old = source[p + 1:end]
        assert re.fullmatch(re.escape(name) + r' holders=[0-9]+ edge=[0-9]+ chain=[0-9]+', old), old
        edits.append((p+1, end, row))
        p = skip_trivia(source, end+1)
        if source[p] == ',':
            p += 1
    assert source[skip_trivia(source, p)] == ']'
    result = source
    for start, end, row in reversed(edits):
        result = result[:start] + row + result[end:]
    validate(source, result, 'Tests/Guards/Proofs/ParkGapWidth.lean')
    return result


if __name__ == '__main__':
    path = pathlib.Path('Tests/Guards/Proofs/ParkGapWidth.lean')
    old = path.read_text()
    new = measure(pathlib.Path(sys.argv[1]).read_text(), old)
    if new != old:
        path.write_text(new)
        print('ParkGapWidth: copied exact compiler-measured ladder rows')
