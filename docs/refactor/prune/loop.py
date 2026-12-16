#!/usr/bin/env python3
"""loop.py MAXROUNDS : the prune loop, run inside one compute allocation at the repository root.

Each round: incremental `lake build ShenWork` (the module list is the umbrella's imports); parse the errors;
repair the surviving sources by rule; repeat until the build is green.  A kept declaration is by construction
a reached one (or an instance), so an error inside a kept declaration is never repaired here: the loop STOPs and
prints it.  Automatic repairs (all recorded in prune/ledger.jsonl with the removed text):
  * error inside a `#print/#check/#eval/#reduce/#guard/#synth` command: delete the command;
  * `unknown namespace` / unknown name in an `open` line (also as a prefix `open .. in`): drop that name;
  * error inside a `variable` command (also as a prefix `variable .. in`): drop the binder groups with an error;
  * error inside `include`/`omit` (command or prefix): drop the names with an error;
Anything else (kept declaration, instance, notation, macro, export, unknown error shape) stops the loop.
"""
import os, re, sys, json, subprocess, collections, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
from prunelib import segment, code_extent, _strip_code

ROOT = os.getcwd()
LOGDIR = os.environ.get('LOOP_LOGDIR', os.path.join(ROOT, 'prune_logs'))
os.makedirs(LOGDIR, exist_ok=True)
LEDGER = open(os.path.join(LOGDIR, 'ledger.jsonl'), 'a')
ERR = re.compile(r'^error: ((?:\./)*[\w/.\-]+\.lean):(\d+):(\d+): (.*)$')
PROT = set(l.strip() for l in open('docs/refactor/prune/protected_files.txt'))
OPEN = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
HASH = re.compile(r'^#(print|check|eval|reduce|guard|synth|check_failure|exit)\b')


def build(tag):
    log = os.path.join(LOGDIR, f'build-{tag}.log')
    t0 = time.time()
    with open(log, 'w') as f:
        rc = subprocess.run(['lake', 'build', 'ShenWork'], stdout=f, stderr=subprocess.STDOUT).returncode
    return rc, log, time.time() - t0


def parse_errors(log):
    errs = collections.defaultdict(list)
    other = []
    for l in open(log, encoding='utf-8', errors='replace'):
        l = l.rstrip('\n')
        m = ERR.match(l)
        if m:
            p = re.sub(r'^(\./)+', '', m.group(1))
            errs[p].append((int(m.group(2)), int(m.group(3)), m.group(4)))
        elif l.startswith('error: ') and 'Lean exited with code' not in l and 'build failed' not in l:
            other.append(l)
    return errs, other


def ledger(rec):
    LEDGER.write(json.dumps(rec, ensure_ascii=False) + '\n'); LEDGER.flush()


def groups(code):
    """top-level bracket groups (start, end) of a `variable` command text (after the keyword)."""
    out = []; i = code.index('variable') + 8; n = len(code)
    while i < n:
        if code[i] in OPEN:
            depth = 0; j = i
            while j < n:
                if code[j] in OPEN: depth += 1
                elif code[j] in OPEN.values(): depth -= 1
                if depth == 0: break
                j += 1
            out.append((i, j + 1)); i = j + 1
        else:
            i += 1
    return out


def offset_of(lines, a, ln, col):
    return sum(len(x) + 1 for x in lines[a:ln]) + col


def fix_prefix_or_cmd(lines, a, b_, first_word, errpos, kind_hint):
    """Repair lines[a:b_] (one control command: open/variable/include/omit, possibly with trailing ` in`).
    errpos: list of (line0, col).  Returns (new_lines or None for delete, description) or raises ValueError."""
    text = '\n'.join(lines[a:b_])
    offs = [offset_of(lines, a, ln, col) for ln, col in errpos]
    tail = ' in' if re.search(r'\bin\s*$', text) else ''
    if first_word == 'variable':
        gs = groups(text)
        bad = [g for g in gs if any(g[0] <= o < g[1] for o in offs)]
        if not bad: raise ValueError('no binder group at error position')
        keep = [g for g in gs if g not in bad]
        if not keep: return None, f'variable dropped ({len(bad)} groups)'
        new = text
        for g in sorted(bad, reverse=True):
            s, e = g
            while s > 0 and new[s - 1] == ' ': s -= 1
            new = new[:s] + new[e:]
        return [l for l in new.split('\n') if l.strip()], f'variable binders dropped: {[text[g[0]:g[1]][:40] for g in bad]}'
    toks = [(m.start(), m.end(), m.group()) for m in re.finditer(r'\S+', text)]
    toks = [t for t in toks if not t[2].startswith('--')]
    if first_word in ('include', 'omit'):
        names = toks[1:]
        bad = [t for t in names if t[2] != 'in' and any(t[0] <= o < t[1] for o in offs)]
        # omit [inst] binders: a bracket group may contain several tokens; use groups for brackets
        if not bad:
            gs = []
            i = 0
            while i < len(text):
                if text[i] in OPEN:
                    depth = 0; j = i
                    while j < len(text):
                        if text[j] in OPEN: depth += 1
                        elif text[j] in OPEN.values(): depth -= 1
                        if depth == 0: break
                        j += 1
                    gs.append((i, j + 1)); i = j + 1
                else: i += 1
            badg = [g for g in gs if any(g[0] <= o < g[1] for o in offs)]
            if not badg: raise ValueError('no name at error position')
            keep = [t[2] for t in names if t[2] != 'in' and not any(g[0] <= t[0] < g[1] for g in badg)]
        else:
            keep = [t[2] for t in names if t[2] != 'in' and t not in bad]
        if not keep: return None, f'{first_word} dropped'
        return [first_word + ' ' + ' '.join(keep) + tail], f'{first_word} names dropped'
    if first_word == 'open':
        flat = ' '.join(text.split())
        if 'hiding' in flat or 'renaming' in flat: raise ValueError('open with hiding/renaming')
        m = re.match(r'^open\s+(scoped\s+)?([^(]*?)(\s*\((.*)\))?(\s+in)?$', flat)
        if not m: raise ValueError('open shape')
        sc = m.group(1) or ''
        nss = m.group(2).split(); names = m.group(4).split() if m.group(4) is not None else None
        # which tokens are bad: by name in the messages (positions in a flattened statement are unreliable)
        badnames = set()
        for ln, col in errpos:
            line = lines[ln]
            mm = re.match(r'[^\s()]+', line[col:])
            if mm: badnames.add(mm.group())
        if names is None:
            keep = [t for t in nss if t not in badnames]
            if keep == nss: raise ValueError('open: no token matched')
            return ([('open ' + sc + ' '.join(keep)).replace('  ', ' ') + tail] if keep else None), f'open namespaces dropped {sorted(badnames)}'
        if nss[-1] in badnames: return None, 'open dropped'
        kn = [n for n in names if n not in badnames]
        if kn == names: raise ValueError('open: no name matched')
        return ([('open ' + sc + ' '.join(nss) + ' (' + ' '.join(kn) + ')').replace('  ', ' ') + tail] if kn else None), 'open names dropped'
    raise ValueError('unhandled ' + first_word)


def repair_file(path, errs, round_no):
    """Return (edits applied, stops).  Edits are applied bottom-up on the file."""
    text = open(path, encoding='utf-8').read()
    lines = text.split('\n')
    blocks = segment(lines)
    sc = _strip_code(lines)
    stops = []
    plan = {}   # block start -> list of (line0, col)
    for ln, col, msg in errs:
        ln0 = ln - 1
        bl = [b for b in blocks if b['start'] <= ln0 < b['end']]
        if not bl:
            stops.append((ln, col, msg, 'error outside every command')); continue
        plan.setdefault(bl[0]['start'], []).append((ln0, col, msg))
    edits = []   # (a, b, new_lines or None, why)
    for bs, ee in plan.items():
        b = [x for x in blocks if x['start'] == bs][0]
        mainl = b['line']
        # errors in prefix lines
        pre = [e for e in ee if e[0] < mainl]
        main = [e for e in ee if e[0] >= mainl]
        fw = re.match(r'^\s*([#\w]+)', lines[mainl]).group(1) if re.match(r'^\s*([#\w]+)', lines[mainl]) else ''
        if main:
            kind = b['kind']
            head = lines[mainl]
            end = code_extent(lines, b)
            split_query = (head.strip() == '#print axioms' and end == mainl + 2
                           and re.fullmatch(r'\s+\S+\s*', lines[mainl+1]))
            if HASH.match(head) and (end == mainl + 1 or split_query):
                edits.append((bs, code_extent(lines, b), None, 'error in ' + head.split()[0])); continue
            if kind in ('open', 'variable', 'include', 'omit'):
                try:
                    new, why = fix_prefix_or_cmd(lines, mainl, code_extent(lines, b), kind, [(e[0], e[1]) for e in main], kind)
                except ValueError as ex:
                    stops.append((main[0][0] + 1, main[0][1], main[0][2], f'{kind}: {ex}')); continue
                edits.append((mainl, code_extent(lines, b), new, why)); continue
            stops.append((main[0][0] + 1, main[0][1], main[0][2], f'kept {kind} `{head[:70]}`')); continue
        # prefix-only errors: handle each prefix command separately
        pl = sorted({e[0] for e in pre})
        for l0 in pl:
            w = re.match(r'^\s*(open|variable|include|omit)\b', lines[l0])
            if not w:
                stops.append((l0 + 1, 0, pre[0][2], 'error in a prefix line of unknown form')); continue
            # the prefix command may span several lines: up to the next line at column 0
            e0 = l0 + 1
            while e0 < mainl and lines[e0][:1] in (' ', '\t'): e0 += 1
            try:
                new, why = fix_prefix_or_cmd(lines, l0, e0, w.group(1), [(e[0], e[1]) for e in pre if l0 <= e[0] < e0], w.group(1))
            except ValueError as ex:
                stops.append((l0 + 1, 0, pre[0][2], f'prefix {w.group(1)}: {ex}')); continue
            if new is not None and re.search(r'\bin\s*$', '\n'.join(lines[l0:e0])) and not re.search(r'\bin\s*$', new[-1]):
                new[-1] += ' in'
            edits.append((l0, e0, new, 'prefix ' + why))
    if stops and not edits:
        return 0, stops
    for a, e, new, why in sorted(edits, key=lambda x: -x[0]):
        old = lines[a:e]
        ledger(dict(round=round_no, file=path, line=a + 1, removed='\n'.join(old), new=(new or []), why=why))
        lines[a:e] = new or []
    open(path, 'w', encoding='utf-8').write('\n'.join(lines))
    return len(edits), []


def main():
    maxr = int(sys.argv[1])
    for r in range(1, maxr + 1):
        rc, log, secs = build(f'r{r}')
        errs, other = parse_errors(log)
        nerr = sum(len(v) for v in errs.values())
        print(f'ROUND {r} build rc={rc} secs={secs:.0f} error-files={len(errs)} errors={nerr} other={len(other)}', flush=True)
        if rc == 0 and not errs and not other:
            print('GREEN', flush=True); return 0
        if other:
            print('STOP_OTHER_ERRORS'); [print('  ' + x) for x in other[:20]]; return 3
        if not errs:
            print('STOP_NO_PARSED_ERRORS'); return 4
        total = 0; allstops = []
        for p, ee in sorted(errs.items()):
            if not p.startswith('ShenWork/') or '..' in p.split('/') or p in PROT or not os.path.exists(p):
                allstops.append((p, [(e[0], e[1], e[2], 'protected or missing file') for e in ee])); continue
            n, stops = repair_file(p, ee, r)
            total += n
            if stops: allstops.append((p, stops))
        if allstops:
            print('UNREPAIRED', len(allstops), 'files; commands repaired this round in other files:', total, flush=True)
            json.dump([(p, st) for p, st in allstops], open(os.path.join(LOGDIR, f'stops-r{r}.json'), 'w'), ensure_ascii=False)
            if total == 0:
                print('STOP_UNREPAIRED')
                for p, st in allstops[:80]:
                    print('FILE', p)
                    for s_ in st[:4]: print('   ', s_)
                return 2
        print(f'  repaired {total} commands', flush=True)
        if total == 0:
            print('STOP_NO_PROGRESS'); return 5
    print('STOP_MAXROUNDS'); return 6


if __name__ == '__main__':
    sys.exit(main())
