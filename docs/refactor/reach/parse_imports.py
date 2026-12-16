#!/usr/bin/env python3
"""Parse project imports. Usage: parse_imports.py <worktree-or-src-root> <outdir>
Writes module_imports.json, root_closure.txt, all_modules.txt, AllModules.lean."""
import json, os, re, sys
root, out = sys.argv[1], sys.argv[2]
mods = {}
libraries = ("Chemotaxis", "ShiftingHabitat")
for lib in libraries:
    mods[lib] = os.path.join(root, lib + ".lean")
    for dp, dn, fn in os.walk(os.path.join(root, lib)):
        for f in fn:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                m = os.path.relpath(p, root)[:-5].replace(os.sep, ".")
                mods[m] = p
imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)")
def parse(p):
    res = []
    in_c = 0
    for line in open(p, encoding="utf-8", errors="replace"):
        s = line.strip()
        # header ends at first non-import, non-comment, non-blank line
        if in_c:
            if "-/" in s: in_c -= 1
            continue
        if s.startswith("/-"):
            if "-/" not in s: in_c += 1
            continue
        if not s or s.startswith("--") or s == "module" or s.startswith("prelude"):
            continue
        m = imp_re.match(line)
        if m:
            res.append(m.group(1))
        else:
            break
    return res
imports = {m: [i for i in parse(p) if i.split(".")[0] in libraries] for m, p in mods.items()}
missing = sorted({i for v in imports.values() for i in v if i not in mods})
closure, stack = set(), list(libraries)
while stack:
    m = stack.pop()
    if m in closure: continue
    closure.add(m)
    stack.extend(imports.get(m, []))
os.makedirs(out, exist_ok=True)
json.dump({m: sorted(v) for m, v in sorted(imports.items())}, open(os.path.join(out, "module_imports.json"), "w"), indent=0)
open(os.path.join(out, "root_closure.txt"), "w").write("\n".join(sorted(closure)) + "\n")
allm = sorted(mods)
open(os.path.join(out, "all_modules.txt"), "w").write("\n".join(allm) + "\n")
open(os.path.join(out, "AllModules.lean"), "w").write("".join(f"import {m}\n" for m in allm))
print(f"modules={len(mods)} closure={len(closure)} unreached={len(mods)-len(closure)} missing_imports={missing[:10]}")
