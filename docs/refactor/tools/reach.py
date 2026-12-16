#!/usr/bin/env python3
"""Constant-level reachability from the roots over the Stage 1 declaration graph.

Inputs: reach/decl_graph.jsonl.gz, reach/root_closure.txt, roots.txt, reach/module_imports.json.
Edges: typeDeps and valueDeps; an inductive reaches its constructors; every instance of a
reached module is an extra root (instances vanish from proof terms). Duplicate names prefer
the module inside the root import closure. Output: reach/reached_decls.txt,
reach/module_reach.tsv (module, decls, reached decls, reached-by groups).
"""
import gzip, json, sys, collections, re
from pathlib import Path
D = Path(__file__).resolve().parents[1]
rows = [json.loads(l) for l in gzip.open(D/'reach/decl_graph.jsonl.gz', 'rt')]
closure = set(l.strip() for l in open(D/'reach/root_closure.txt') if l.strip())
by_name = {}
for r in rows:
    n = r['name']
    if n in by_name and by_name[n]['module'] in closure and r['module'] not in closure:
        continue
    by_name[n] = r
by_module = collections.defaultdict(list)
for r in rows:
    by_module[r['module']].append(r)
ctors = collections.defaultdict(list)
for r in rows:
    if r['kind'] in ('ctor', 'constructor'):
        ctors[r['name'].rsplit('.', 1)[0]].append(r['name'])
# root groups from ROOTS.md section headings are not machine-tagged; groups come from roots.txt comments
decl_roots, mod_roots = [], []
mode = 'decl'
for line in open(D/'roots.txt'):
    s = line.strip()
    if s.startswith('# modules'):
        mode = 'mod'; continue
    if not s or s.startswith('#'):
        continue
    (mod_roots if mode == 'mod' else decl_roots).append(s)
missing = [n for n in decl_roots if n not in by_name]
seeds = list(decl_roots)
for m in mod_roots:
    seeds += [r['name'] for r in by_module.get(m, [])]
reached, stack = set(), [n for n in seeds if n in by_name]
reached_mods = set()
def push(n):
    if n in by_name and n not in reached:
        stack.append(n)
while True:
    while stack:
        n = stack.pop()
        if n in reached:
            continue
        reached.add(n)
        r = by_name[n]
        reached_mods.add(r['module'])
        for d in r.get('typeDeps', []) + r.get('valueDeps', []):
            push(d)
        for c in ctors.get(n, []):
            push(c)
    new = [r['name'] for m in reached_mods for r in by_module[m] if r.get('isInstance') and r['name'] not in reached]
    if not new:
        break
    stack.extend(new)
(D/'reach/reached_decls.txt').write_text('\n'.join(sorted(reached)) + '\n')
mods = sorted(by_module)
allmods = set(json.load(open(D/'reach/module_imports.json')).keys())
with open(D/'reach/module_reach.tsv', 'w') as f:
    f.write('module\tdecls\treached\tin_root_closure\n')
    for m in sorted(allmods | set(mods)):
        rs = by_module.get(m, [])
        k = sum(1 for r in rs if r['name'] in reached and by_name[r['name']]['module'] == m)
        f.write(f"{m}\t{len(rs)}\t{k}\t{int(m in closure)}\n")
src = [r for r in rows if r.get('startLine', 0) > 0]
print('missing decl roots:', missing)
print('decls (with span):', len(src), 'reached (with span):', sum(1 for r in src if r['name'] in reached and by_name[r['name']]['module']==r['module']))
print('modules:', len(allmods), 'with any reached decl:', len(reached_mods))
