#!/usr/bin/env python3
"""parse_build_log.py all_modules.txt out_dir log1 [log2 ...]
Reads stamped lake build logs ('<secs> <lake line>'), writes out_dir/build_times.tsv
(module, seconds, status) and failed_modules.txt.  Status: built | replayed | failed | not-built.
seconds is the Lake-reported duration of 'Built X (t)', blank if none printed."""
import re, sys, os
allm = [l.strip() for l in open(sys.argv[1]) if l.strip()]
out = sys.argv[2]
mods = set(allm)
built, replayed, failed, started = {}, set(), set(), set()
dur = re.compile(r"\((?:(\d+(?:\.\d+)?)h)?\s*(?:(\d+(?:\.\d+)?)m(?!s))?\s*(?:(\d+(?:\.\d+)?)s)?\s*(?:(\d+(?:\.\d+)?)ms)?\)\s*$")
pat = re.compile(r"^\s*[\d.]+ (?P<sym>\S+) \[(?P<i>\d+)/(?P<n>\d+)\] (?P<verb>Built|Replayed|Building|Compiling)\s+(?P<mod>\S+)(?P<rest>.*)$")
def secs(rest):
    m = dur.search(rest)
    if not m: return None
    h, mi, s, ms = (float(x) if x else 0.0 for x in m.groups())
    return h*3600 + mi*60 + s + ms/1000
for log in sys.argv[3:]:
    for line in open(log, encoding="utf-8", errors="replace"):
        m = pat.match(line)
        if not m or m["mod"] not in mods: continue
        mod, verb, sym = m["mod"], m["verb"], m["sym"]
        if verb == "Built": built[mod] = secs(m["rest"]); 
        elif verb == "Replayed": replayed.add(mod)
        else: started.add(mod)
        if sym == "✖": failed.add(mod)
# a module that started (Building/Compiling) but never reported Built/Replayed failed or was cut off
for mod in started:
    if mod not in built and mod not in replayed: failed.add(mod)
rows = []
for mod in allm:
    if mod in failed: rows.append((mod, "", "failed"))
    elif mod in built: rows.append((mod, "" if built[mod] is None else f"{built[mod]:.1f}", "built"))
    elif mod in replayed: rows.append((mod, "", "replayed"))
    else: rows.append((mod, "", "not-built"))
with open(os.path.join(out, "build_times.tsv"), "w") as f:
    f.write("module\tseconds\tstatus\n")
    for r in rows: f.write("\t".join(r) + "\n")
open(os.path.join(out, "failed_modules.txt"), "w").write("".join(m + "\n" for m in sorted(failed)))
from collections import Counter
print(Counter(r[2] for r in rows))
