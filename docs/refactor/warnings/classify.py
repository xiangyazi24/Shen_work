"""Count Lake diagnostics, preserving repeated warnings and original positions."""
import collections
import gzip
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
STANDARD_ONLY = {'linter.flexible', 'linter.hashCommand', 'linter.oldObtain', 'linter.privateModule',
                 'linter.unusedDecidableInType', 'linter.unusedFintypeInType'}


def style(kind):
    return kind.startswith('linter.style.') or kind in STANDARD_ONLY


def records(path):
    data = gzip.open(path, 'rt').read()
    chunks = re.split(r'(?m)^(?=warning: |error: |info: |⚠ |✔ |✖ |Build completed)', data)
    for block in chunks:
        if not block.startswith('warning: '):
            continue
        m = re.match(r'warning: (?:\./)?(.+?\.lean):(\d+):(\d+): (.*)', block, re.S)
        if not m:
            raise ValueError(block[:200])
        file, line, col, msg = m.groups()
        note = re.search(r'can be disabled with `set_option (linter\.\S+) false`', msg)
        if note:
            kind = note[1]
        elif 'has been deprecated' in msg:
            kind = 'deprecated'
        elif msg.startswith('Try this:'):
            kind = 'tactic suggestion'
        elif msg.startswith("using 'exit'"):
            kind = '#exit'
        elif 'of class type must be marked' in msg:
            kind = 'class definition'
        else:
            kind = 'unclassified'
        yield file, int(line), int(col), kind, msg.strip()


def table(path):
    rows = list(records(path))
    counts = collections.Counter()
    examples = {}
    dirs = set()
    for f, n, c, k, msg in rows:
        d = str(Path(f).parent)
        dirs.add(d)
        counts[k, d] += 1
        examples.setdefault((k, d), f'{f}:{n}:{c}')
    total = collections.Counter(k for _, _, _, k, _ in rows)
    other = sum(v for k, v in total.items() if not style(k))
    print(f'{len(rows):,} warnings including {other:,} non-style and {len(rows)-other:,} style warnings.\n')
    print('| Kind | Group | Count | Example |\n|---|---|---:|---|')
    for k in sorted(total, key=lambda x: (style(x), x)):
        loc = next(v for (kind, _), v in examples.items() if k == kind)
        print(f'| `{k}` | {"Style" if style(k) else "Compiler"} | {total[k]} | `{loc}` |')
    print('\n### By directory\n\n| Directory | Kind | Count | Example |\n|---|---|---:|---|')
    for k, d in sorted(counts, key=lambda x: x[::-1]):
        print(f'| `{d}` | `{k}` | {counts[k,d]} | `{examples[k,d]}` |')


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        print(f'## {Path(arg).name.split(".")[0].capitalize()}\n')
        table(arg)
