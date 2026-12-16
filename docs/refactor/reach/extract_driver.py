#!/usr/bin/env python3
"""extract_driver.py <template.lean> <importable.txt> <module_imports.json> <root_closure.txt> <outdir>
Run from the project root (cwd), with the toolchain on PATH and the project oleans present.
Importing every module at once fails when two modules declare the same constant
('environment already contains ... from ...').  This driver imports as many modules as
possible per pass: on a conflict it drops the importing module (or, if that one is in the
root closure, the module it clashes with) together with every module that imports it, retries,
and puts the dropped modules into the next pass.  Rows are kept only for modules not yet covered.
Writes <outdir>/decl_graph.jsonl, import_conflicts.tsv, extract_passes.tsv, uncovered_modules.txt."""
import json, os, re, subprocess, sys, time

tmpl, imp_f, mi_f, rc_f, outdir = sys.argv[1:6]
importable = [l.strip() for l in open(imp_f) if l.strip()]
imports = json.load(open(mi_f))
root_closure = {l.strip() for l in open(rc_f) if l.strip()}
okset = set(importable)
tsrc = open(tmpl).read()
assert tsrc.count("\nimport Chemotaxis\nimport ShiftingHabitat\n") == 1
clo_cache = {}


def closure(m):
    if m in clo_cache:
        return clo_cache[m]
    seen, st = set(), [m]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        st.extend(imports.get(x, []))
    clo_cache[m] = seen
    return seen


conf_re = re.compile(r"import (\S+) failed, environment already contains '([^']+)' from (\S+)")
covered, pending, pass_no = set(), list(importable), 0
rows_out = open(os.path.join(outdir, "decl_graph.jsonl"), "w")
conf_out = open(os.path.join(outdir, "import_conflicts.tsv"), "w")
conf_out.write("pass\tdropped_module\timporting_module\tclashes_with\tconstant\n")
pass_out = open(os.path.join(outdir, "extract_passes.tsv"), "w")
pass_out.write("pass\tn_roots\tn_closure\tn_new_modules\tn_rows\tseconds\tstatus\n")
total_rows = 0
while pending:
    pass_no += 1
    S = list(pending)
    dropped = []
    t0 = time.time()
    attempts = 0
    while True:
        attempts += 1
        if not S:
            sys.exit("everything dropped; remaining: " + ",".join(dropped[:10]))
        clo = set().union(*(closure(m) for m in S)) & okset
        src = tsrc.replace("\nimport Chemotaxis\nimport ShiftingHabitat\n", "\n" + "".join(f"import {m}\n" for m in sorted(S)))
        open("extract_decl_graph.lean", "w").write(src)
        if os.path.exists("decl_graph.jsonl"):
            os.remove("decl_graph.jsonl")
        p = subprocess.run(["lake", "env", "lean", "extract_decl_graph.lean"], capture_output=True, text=True)
        out = p.stdout + p.stderr
        m = conf_re.search(out)
        if m:
            m1, const, m2 = m.groups()
            if m1 in root_closure and m2 in root_closure:
                sys.exit(f"conflict between two root-closure modules {m1} {m2}")
            v = m2 if m1 in root_closure else m1
            rm = {x for x in S if v in closure(x)}
            conf_out.write(f"{pass_no}\t{v}\t{m1}\t{m2}\t{const}\n")
            conf_out.flush()
            if not rm:
                sys.exit(f"cannot place victim {v}: {out[:400]}")
            dropped += sorted(rm)
            S = [x for x in S if x not in rm]
            continue
        if p.returncode != 0 or not os.path.exists("decl_graph.jsonl"):
            sys.exit("extract failed:\n" + out[-3000:])
        break
    rows = 0
    with open("decl_graph.jsonl") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            if json.loads(line)["module"] in covered:
                continue
            rows_out.write(line + "\n")
            rows += 1
    newmods = clo - covered
    covered |= clo
    total_rows += rows
    pass_out.write(f"{pass_no}\t{len(S)}\t{len(clo)}\t{len(newmods)}\t{rows}\t{time.time()-t0:.0f}\tok\n")
    pass_out.flush()
    print(f"pass {pass_no}: roots={len(S)} closure={len(clo)} new_modules={len(newmods)} rows={rows} "
          f"dropped={len(dropped)} attempts={attempts}", flush=True)
    pending = [x for x in dict.fromkeys(dropped) if x not in covered]
rows_out.close()
print("total rows", total_rows, "covered modules", len(covered), "of", len(okset))
open(os.path.join(outdir, "uncovered_modules.txt"), "w").write(
    "".join(m + "\n" for m in importable if m not in covered))
