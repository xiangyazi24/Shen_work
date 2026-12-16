#!/usr/bin/env python3
"""validate.py STAGE2_DIR : compare the segmenter's blocks with the exact Stage 2 declaration spans (original tree)."""
import json, sys, os, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from prunelib import segment, code_extent
S2 = sys.argv[1]
tot = ok = 0
bad = []
for f in sorted(glob.glob(S2 + '/*.jsonl')):
    m = os.path.basename(f)[:-6]
    p = m.replace('.', '/') + '.lean'
    lines = open(p, encoding='utf-8').read().split('\n')
    blocks = segment(lines)
    bs = {b['start']: b for b in blocks}
    for l in open(f):
        x = json.loads(l)
        if x.get('kind') != 'decl': continue
        sl, el = x['declStart']['line'] - 1, x['declEnd']['line']
        tot += 1
        b = bs.get(sl)
        if b and code_extent(lines, b) == el and b['kind'] in ('decl', 'mutual'):
            ok += 1
        else:
            # allow trailing comment lines after the command inside the raw block
            if b and b['kind'] in ('decl', 'mutual') and b['end'] >= el and all(
                    (not q.strip()) or q.lstrip().startswith('--') for q in lines[el:b['end']]):
                ok += 1
            else:
                bad.append((m, sl + 1, el, (b['start'] + 1, b['end'], b['kind']) if b else None))
print('decl facts', tot, 'segmenter agrees', ok, 'disagree', len(bad))
for x in bad[:40]: print(x)
