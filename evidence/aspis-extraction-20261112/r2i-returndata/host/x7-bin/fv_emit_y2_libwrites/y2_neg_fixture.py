#!/usr/bin/env python3
"""Y2 negative control, evaluation fixture. A tool record; nothing here is a proof, and nothing here is a model of
the standard library for any proof: it exists only so that the negative control can be evaluated.

usage: y2_neg_fixture.py <raw dir of one y2_neg emission> <out dir>

Copies Types.lean and Funs.lean byte for byte, and writes TypesExternal_Template.lean / FunsExternal_Template.lean
with the bodiless std declarations of `core::cell::Cell` (new, get, set and the type) replaced by definitions, the
rest of the template unchanged. The definitions are the obvious ones (a cell is its value; new and get are the
identity; set returns Unit). The emitted call of Cell::set returns Unit and no cell (the template's own type), so no
definition of set can bring the write back to the caller: the result of a case does not depend on the fixture's
choice for set. Any other axiom in the templates is left as it is (an emission that needs one is not evaluable).
Prints every replacement and the sha256 of every file."""
import hashlib, re, shutil, sys
from pathlib import Path

R, O = Path(sys.argv[1]), Path(sys.argv[2])
O.mkdir(parents=True, exist_ok=True)
for f in ('Types.lean', 'Funs.lean'):
    shutil.copyfile(R / f, O / f)
BODY = {'core.cell.Cell.new': 'last', 'core.cell.Cell.get': 'last', 'core.cell.Cell.set': 'unit'}


def top_arrows(t):
    parts, d, cur = [], 0, ''
    for ch in t:
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
        if ch == '→' and d == 0: parts.append(cur.strip()); cur = ''
        else: cur += ch
    parts.append(cur.strip())
    return parts


def fix(text, log):
    # the type: `axiom core.cell.Cell (T : Type _) : Type`
    text, n = re.subn(r'^(@\[rust_type "core::cell::Cell"\]\n)?axiom core\.cell\.Cell \(T : Type _?\) : Type\s*$', 'abbrev core.cell.Cell (T : Type) : Type := T', text, flags=re.M)
    if n: log.append('type core.cell.Cell: `@[rust_type ..] axiom` -> abbrev core.cell.Cell (T : Type) : Type := T')
    # functions: `axiom NAME {binders} : A1 → ... → An → Result R` (possibly over several lines, name on its own line)
    out, i, L = [], 0, text.split('\n')
    while i < len(L):
        m = re.match(r'^axiom\s*(\S*)\s*(.*)$', L[i])
        if m:
            j = i + 1; block = L[i]
            while j < len(L) and L[j].strip() and not L[j].startswith('/--') and not L[j].startswith('@['):
                block += '\n' + L[j]; j += 1
            flat = ' '.join(block.split())
            mm = re.match(r'^axiom (\S+) ((?:[{(][^})]*[})]\s*)*):\s*(.*)$', flat)
            if mm and mm.group(1) in BODY:
                name, binders, ty = mm.group(1), mm.group(2).strip().replace('Type _', 'Type'), mm.group(3)
                args = top_arrows(ty)[:-1]
                vs = ['a%d' % k for k in range(len(args))]
                body = ('ok %s' % vs[-1]) if BODY[name] == 'last' else 'ok ()'
                new = 'def %s %s : %s :=\n  fun %s => %s' % (name, binders, ty, ' '.join(vs), body)
                log.append('%s: axiom -> %s' % (name, ' '.join(new.split())))
                out.append(new); i = j; continue
        out.append(L[i]); i += 1
    return '\n'.join(out)


log = []
for f in ('TypesExternal_Template.lean', 'FunsExternal_Template.lean'):
    if (R / f).exists():
        (O / f).write_text(fix((R / f).read_text(), log))
for l in log: print('replaced', l)
rest = [l for f in ('TypesExternal_Template.lean', 'FunsExternal_Template.lean') if (O / f).exists()
        for l in (O / f).read_text().splitlines() if l.startswith('axiom')]
print('axioms left in the fixture templates: %d %s' % (len(rest), rest))
for f in sorted(O.iterdir()):
    print('%s  %s' % (hashlib.sha256(f.read_bytes()).hexdigest(), f.name))
for f in ('Types.lean', 'Funs.lean'):
    assert (O / f).read_bytes() == (R / f).read_bytes()
print('Types.lean and Funs.lean byte-identical to the raw output')
