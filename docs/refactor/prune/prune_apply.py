"""Run at the baseline with a directory of Stage 2 JSONL files. Default is a dry run."""
import csv
import gzip
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

D = Path('docs/refactor')
P = D / 'prune'
R = D / 'reach'
s2 = Path(sys.argv[1])
apply = '--apply' in sys.argv
classes = {row['module']: row['class'] for row in csv.DictReader(
    (P / 'classes.tsv').open(), delimiter='\t')}
dead = {m for m, c in classes.items() if c in {'attempt', 'superseded route'}}
whole = set((D / 'roots.txt').read_text().split('# modules')[1].split())
survive = set((R / 'all_modules.txt').read_text().split()) - dead - {'ShenWork'}
live = survive - classes.keys()
assert whole <= live and len(classes) == 946 and len(live) == 1371
assert set((R / 'failed_modules.txt').read_text().split()) <= dead
assert subprocess.check_output(['git','branch','--show-current'], text=True).strip() == 'refactor'
subprocess.run(['git','diff','--quiet','26bc8cb2','--','ShenWork','ShenWork.lean'], check=True)

def path(m):
    return Path(m.replace('.', '/') + '.lean')

assert {str(path(m)) for m in whole} == set((P/'protected_files.txt').read_text().split())
source = {m: path(m).read_bytes() for m in survive | dead}
reached = set((R / 'reached_decls.txt').read_text().split())
rows = defaultdict(list)
with gzip.open(R / 'decl_graph.jsonl.gz', 'rt') as stream:
    for row in map(json.loads, stream):
        if row['module'] in live and row['startLine']:
            rows[row['module']].append(row)

# Forward imports through deleted modules. Keep the order of the original header.
imp = re.compile(rb'(?m)^import[ \t]+([^\s]+)[ \t]*(?:--[^\n]*)?$')
imports = json.loads((R/'module_imports.json').read_text())
assert all(not set(imports[m]) & dead for m in whole)
@lru_cache(None)
def frontier(m):
    if m not in dead:
        return [m]
    return list(dict.fromkeys(j for i in imp.findall(source[m]) for j in frontier(i.decode())))

def rewrite(m, data):
    seen = set()
    def replace(match):
        name = match[1].decode()
        if name not in dead:
            seen.add(name)
            return match[0]
        extra = [n for n in frontier(name) if n not in seen]
        seen.update(extra)
        return '\n'.join('import ' + n for n in extra).encode()
    result = imp.sub(replace, data)
    assert not (set(imports[m]) & dead) - {s.decode() for s in imp.findall(data)}, m
    return result

# Join commands to environment rows by position. Keep source references separate
# from kernel dependencies so the ledger explains each elaboration dependency.
log = []
candidates = {}
owner = {}
references = []
dependencies = {}
hashes = defaultdict(set)
deleted = set()
with gzip.open(R / 'decl_graph.jsonl.gz', 'rt') as stream:
    for r in map(json.loads, stream):
        if r['module'] in dead:
            deleted.add(r['name'])
deleted -= reached
counts = Counter()
out = {}
for m in sorted(survive):
    data = source[m]
    if m not in live:
        assert not set(imports[m]) & dead
        continue
    f = s2 / (m+'.jsonl')
    if not f.exists() and not apply:
        counts['pending'] += 1
        continue
    lines = data.splitlines(keepends=True)
    facts = list(map(json.loads, f.open()))
    spans = [x for x in facts if x['kind']=='decl']
    index = {}
    prev = 0
    for x in spans:
        a, b = x['declStart'], x['declEnd']
        sl, el = a['line'], b['line']
        assert prev < sl <= el <= len(lines), (m, sl)
        prev = el
        assert a['col']==0 and not lines[el-1].decode()[b['col']:].strip(), (m, sl, el)
        assert data[a['offset']:b['offset']]==b''.join(lines[sl-1:el]).rstrip(), (m, sl)
        x['rows'] = []
        for i in range(sl, el+1):
            index[i] = x
    for row in rows[m]:
        i = row['startLine']
        if i not in index:
            if m in whole:
                continue
            counts['outside'] += 1
            assert b'local notation ' in b''.join(lines[i-1:i+3]), (m, i, row)
            continue
        index[i]['rows'].append(row)
    for x in spans:
        rs = x['rows']
        if m in whole or any(r['name'] in reached or r['isInstance'] for r in rs):
            continue
        sl, el = x['declStart']['line'], x['declEnd']['line']
        code = b''.join(lines[sl-1:el]).decode()
        if re.search(r'(?m)^\s*(?:@\[[^\]]+\]\s*|(?:local|scoped|private|noncomputable)\s+)*instance\b',code):
            counts['extra_instances'] += 1
            continue
        # The environment graph coalesced this byte-identical reached theorem
        # from two independent imports. Both modules use their own copy.
        if not rs and m == 'ShenWork.Paper2.IntervalDomainMConjugateMildClosedSpatial' and sl == 37:
            assert 'ShenWork.Paper2.' + x['nameText'] in reached
            other = source['ShenWork.Paper2.IntervalConjugateMildClosedSpatial']
            assert code.encode() == b''.join(other.splitlines(keepends=True)[35:47])
            continue
        if not rs and not code.lstrip().startswith('example '):
            counts['unmatched'] += 1
            print('unmatched',m,sl,code[:100])
            continue
        key = (m, sl)
        candidates[key] = (el, rs)
        for row in rs:
            owner[row['name']] = key
        dependencies[key] = {n for row in rs for n in row['typeDeps'] + row['valueDeps']}
    for fact in facts:
        if fact['kind'] != 'ref':
            continue
        i = fact['start']['line']
        cmd = index.get(i)
        if cmd is not None:
            key = (m, cmd['declStart']['line'])
            references.append((key, fact['const'], i))
        elif re.match(rb'^#(?:print axioms|check)\s+\S+\s*$', lines[i-1]):
            hashes[m].add((i, fact['const']))

restore = {}
while True:
    old = len(restore)
    for key, name, line in references:
        target = owner.get(name)
        if target and (key not in candidates or key in restore):
            restore.setdefault(target, (name, key[0], line, 'resolved Stage 2 reference in retained declaration'))
    for key in list(restore):
        for name in sorted(dependencies[key]):
            if name in owner:
                restore.setdefault(owner[name], (name, *key, 'kernel dependency of restored declaration'))
    if len(restore) == old:
        break

cuts = defaultdict(list)
for (m, sl), (el, rs) in candidates.items():
    if (m, sl) in restore:
        continue
    counts['rows'] += len(rs)
    counts['commands'] += 1
    deleted.update(r['name'] for r in rs)
    log.append((m,sl,el,','.join(sorted(r['name'] for r in rs)) or 'example'))
    cuts[m].append((sl, el))
for m in sorted(live - whole):
    data = source[m]
    lines = data.splitlines(keepends=True)
    for sl, el in cuts[m]:
        lines[sl-1:el] = [b'']*(el-sl+1)
    for i, name in hashes[m]:
        if name in deleted:
            lines[i-1] = b''
            counts['queries'] += 1
    new = rewrite(m, b''.join(lines))
    if new != data:
        out[m] = new
counts['restored'] = len(restore)
for key, reason in sorted(restore.items()):
    print('restore', *key, *reason)
print(counts, 'files modified',len(out),'deleted',len(dead),flush=True)
if apply:
    assert not counts['unmatched']
    with (P/'restored.tsv').open('w') as stream:
        print('module','line','name','consumer','use_line','reason',sep='\t',file=stream)
        for key, reason in sorted(restore.items()):
            print(*key,*reason,sep='\t',file=stream)
    with (P/'deleted_decls.tsv').open('w') as stream:
        print('module','first_line','last_line','names',sep='\t',file=stream)
        for entry in log:
            print(*entry,sep='\t',file=stream)
    for m,data in out.items():
        path(m).write_bytes(data)
    subprocess.run(['git','rm','-q','--',*[str(path(m)) for m in sorted(dead)]],check=True)
    path('ShenWork').write_text(''.join('import '+m+'\n' for m in sorted(survive)))
