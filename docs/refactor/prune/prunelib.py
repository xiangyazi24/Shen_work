#!/usr/bin/env python3
"""Shared helpers for the prune: a top-level command segmenter for Lean source files.

segment(lines) returns blocks (start, end, kind, head): a block is one top-level command together with the
prefix lines that belong to it (docstring, `@[...]` line, `open/set_option/include/omit/variable ... in`).
Lines are 0-based, `end` exclusive.  kind is one of
  decl     theorem/lemma/def/abbrev/instance/structure/inductive/class/opaque/axiom/example/... (any modifiers)
  mutual   a `mutual ... end` block
  ns / sec / end   namespace, section, end
  open / variable / include / omit / universe / attribute / notation / macro / hash (#print, #check, ...) / other
  comment  a standalone `/- -/` or `--` comment block
The segmenter is validated against the Stage 2 spans (validate.py); it is a heuristic for column-0 commands.
"""
import re

DECL_KW = r'(?:theorem|lemma|def|abbrev|instance|structure|inductive|class\s+inductive|class|opaque|axiom|example|irreducible_def|' \
          r'coinductive|noncomputable\s+section_placeholder)'
MOD = r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|@\[[^\]]*\])\s+)*'
DECL_RE = re.compile(r'^' + MOD + DECL_KW + r'\b')
CONT_RE = re.compile(r'^(where|termination_by|decreasing_by|deriving(?!\s+instance)|with|else|then|from|at|:=|\||\)|\]|\}|⟩|\.|<;>|·)')
EXTRA_CMDS = {'import', 'prelude', 'export', 'initialize', 'builtin_initialize', 'run_cmd', 'run_meta', 'run_elab', 'alias',
              'assert_not_exists', 'assert_not_imported', 'library_note', 'add_decl_doc', 'suppress_compilation', 'unseal', 'seal',
              'declare_syntax_cat', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'binder_predicate', 'deriving',
              'initialize_simps_projections', 'lemma', 'theorem', 'macro_rules', 'recommended_spelling', 'compile_inductive',
              'irreducible_def', 'opaque', 'dsimproc', 'simproc', 'simproc_decl', 'register_option', 'register_simp_attr',
              'register_label_attr', 'notation3', 'elab_rules', 'attribute', 'local', 'scoped', 'protected', 'private',
              'noncomputable', 'unsafe', 'partial', 'nonrec', 'termination_by', 'decreasing_by', 'end', 'in', 'extend_docs',
              'omit', 'include', 'variable', 'universe', 'open', 'set_option', 'mutual', 'instance', 'class', 'structure',
              'inductive', 'def', 'abbrev', 'example', 'axiom', 'namespace', 'section', 'notation', 'macro', 'syntax', 'elab'}
PREFIX_KW = ('open', 'set_option', 'include', 'omit', 'variable', 'attribute', 'universe', 'local', 'scoped')


def _strip_code(lines):
    """Per line: (code with comments and strings blanked out, in_comment_at_start)."""
    out = []
    depth = 0
    for l in lines:
        start_depth = depth
        buf = []
        i = 0
        n = len(l)
        instr = False
        while i < n:
            if depth > 0:
                if l.startswith('/-', i):
                    depth += 1; i += 2; buf.append('  ')
                elif l.startswith('-/', i):
                    depth -= 1; i += 2; buf.append('  ')
                else:
                    i += 1; buf.append(' ')
                continue
            if instr:
                if l[i] == '\\' and i + 1 < n:
                    i += 2; buf.append('  ')
                elif l[i] == '"':
                    instr = False; i += 1; buf.append(' ')
                else:
                    i += 1; buf.append(' ')
                continue
            if l.startswith('--', i):
                buf.append(' ' * (n - i)); break
            if l.startswith('/-', i):
                depth += 1; i += 2; buf.append('  '); continue
            if l[i] == '"' and not (i > 0 and l[i - 1] == "'"):
                instr = True; i += 1; buf.append(' '); continue
            buf.append(l[i]); i += 1
        out.append((''.join(buf), start_depth))
    return out


def first_word(code):
    m = re.match(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*([#\w.]+)', code)
    return m.group(1) if m else ''


def segment(lines):
    sc = _strip_code(lines)
    n = len(lines)
    starts = []  # (line, kind, head)
    for i, l in enumerate(lines):
        code, d0 = sc[i]
        if d0 > 0:
            continue
        if not l or l[0] in ' \t':
            continue
        if l.startswith('--'):
            starts.append((i, 'linecomment', l)); continue
        if l.startswith('/--'):
            starts.append((i, 'doc', l)); continue
        if l.startswith('/-'):
            starts.append((i, 'comment', l)); continue
        if CONT_RE.match(l):
            continue
        fw = first_word(code)
        if l.startswith('@[') and DECL_RE.match(code) is None:
            starts.append((i, 'attrline', l)); continue
        if DECL_RE.match(code):
            starts.append((i, 'decl', l)); continue
        if fw == 'mutual':
            starts.append((i, 'mutual', l)); continue
        kind = {'namespace': 'ns', 'section': 'sec', 'end': 'end', 'open': 'open', 'variable': 'variable',
                'include': 'include', 'omit': 'omit', 'universe': 'universe', 'attribute': 'attribute',
                'notation': 'notation', 'macro': 'macro', 'syntax': 'macro', 'elab': 'macro', 'macro_rules': 'macro',
                'set_option': 'set_option', 'export': 'export', 'initialize': 'other', 'deriving': 'other'}.get(fw)
        if kind is None:
            if fw.startswith('#'): kind = 'hash'
            elif fw in EXTRA_CMDS: kind = 'other'
            else: continue   # not a command keyword: continuation of the previous command
        if fw == 'noncomputable' or code.startswith('noncomputable section'):
            kind = 'sec'
        if re.match(r'^(local|scoped)\s+(notation|macro|syntax|elab)', code):
            kind = 'notation'
        starts.append((i, kind, l))
    # raw blocks
    raw = []
    for k, (i, kind, head) in enumerate(starts):
        j = starts[k + 1][0] if k + 1 < len(starts) else n
        raw.append([i, j, kind, head])
    # mutual: extend to the matching `end`
    merged = []
    k = 0
    while k < len(raw):
        i, j, kind, head = raw[k]
        if kind == 'mutual':
            depth = 1
            m = k + 1
            while m < len(raw) and depth > 0:
                if raw[m][2] == 'mutual': depth += 1
                if raw[m][2] == 'end': depth -= 1
                m += 1
            merged.append([i, raw[m - 1][1], 'mutual', head]); k = m; continue
        merged.append(raw[k]); k += 1
    # prefix merge: doc, attrline, `... in` commands attach to the following command
    blocks = []
    pend = None
    for i, j, kind, head in merged:
        text = '\n'.join(sc[x][0] for x in range(i, j)).rstrip()
        is_prefix = kind in ('doc', 'attrline') or (
            kind in ('open', 'set_option', 'include', 'omit', 'variable', 'attribute', 'universe') and re.search(r'\bin$', text))
        if is_prefix:
            if pend is None: pend = i
            continue
        s = pend if pend is not None else i
        if kind in ('linecomment', 'comment') and pend is not None:
            continue
        if kind == 'linecomment' and pend is None:
            # a plain comment line: its own (comment) block
            blocks.append(dict(start=s, end=j, kind='comment', head=head, line=i)); continue
        pend = None
        blocks.append(dict(start=s, end=j, kind=kind, head=head, line=i))
    return blocks


def code_extent(lines, b):
    """Last line (exclusive) of a block that is not blank (trailing blank lines are not part of the command)."""
    e = b['end']
    while e > b['start'] + 1 and not lines[e - 1].strip():
        e -= 1
    return e


class NsTracker:
    """Namespace stack for resolving relative names while walking blocks."""
    def __init__(self):
        self.stack = []  # ('ns', name) or ('sec', None)

    def feed(self, b):
        k, h = b['kind'], b['head']
        if k == 'ns':
            m = re.match(r'^namespace\s+(\S+)', h)
            self.stack.append(('ns', m.group(1) if m else ''))
        elif k == 'sec':
            m = re.match(r'^(?:noncomputable\s+)?section\b\s*(\S*)', h)
            self.stack.append(('sec', m.group(1) if m else None))
        elif k == 'end':
            if self.stack: self.stack.pop()

    def prefixes(self):
        ns = [x[1] for x in self.stack if x[0] == 'ns' and x[1]]
        out = ['']
        cur = ''
        for x in ns:
            cur = cur + '.' + x if cur else x
            out.append(cur)
        return out  # '', A, A.B, ...

    def candidates(self, name):
        if name.startswith('_root_.'):
            return [name[7:]]
        return [(p + '.' + name) if p else name for p in reversed(self.prefixes())]
