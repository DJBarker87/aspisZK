#!/usr/bin/env python3
"""Generate the cost-annotated mirror of the Aeneas Pool code (M-F1-7 Phase E).

Input : proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean  and a reach list (one name per line,
        the definitions that reach `permute_optimized_untraced`, from `#reach_audit`).
Output: Lean source defining, for each listed definition `f`, a definition
        `AspisE2E.PoolCost.C.f` whose body is the text of `f` with
          * every callee in the list renamed to its mirror,
          * `loop` renamed to `AspisE2E.PoolCost.loopC`,
          * the result type `Result T` replaced by `CR T` (= `StateT Nat Result T`).
Callees outside the list keep their name and are lifted into `CR` with count 0 by the monad lift.
"""
import re, sys

src_path, reach_path, out_path = sys.argv[1:4]
PERM = 'aspis_statement.poseidon2.permute_optimized_untraced'
reach = [l.strip() for l in open(reach_path) if l.strip()]
reach = [r[len('AspisX2.'):] if r.startswith('AspisX2.') else r for r in reach]
reach_set = set(reach)
reach_set.add(PERM)

lines = open(src_path).read().split('\n')
defs = {}
i = 0
while i < len(lines):
    l = lines[i]
    m = re.match(r'^def\s*(\S*)\s*$', l) or re.match(r'^def (\S+)', l)
    if m:
        name = m.group(1) or lines[i + 1].strip().split()[0]
        j = i + 1
        while j < len(lines) and (lines[j].strip() == '' or lines[j].startswith(' ')):
            j += 1
        # strip trailing blank lines
        k = j
        while lines[k - 1].strip() == '':
            k -= 1
        defs[name] = '\n'.join(lines[i:k])
        i = j
    else:
        i += 1

tok = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
PFX = 'AspisE2E.PoolCost.C.'

def split_header(text):
    """return (header, body) split at the first top-level ':=' ."""
    depth = 0
    for p in range(len(text) - 1):
        c = text[p]
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ':' and text[p + 1] == '=' and depth == 0:
            return text[:p], text[p:]
    raise ValueError('no :=')

def retype(header):
    depth = 0
    last = -1
    for p, c in enumerate(header):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ':' and depth == 0: last = p
    assert last >= 0
    rest = header[last + 1:]
    m = re.match(r'\s*Result\b', rest)
    assert m, header[-200:]
    return header[:last + 1] + rest.replace('Result', 'CR', 1)

# topological order: callees first
callees = {}
for name in reach:
    if name in defs:
        ts = set(tok.findall(defs[name]))
        callees[name] = [t for t in ts if t in reach_set and t != name and t != PERM]
order, seen = [], set()
def visit(n):
    if n in seen: return
    seen.add(n)
    for c in sorted(callees.get(n, [])): visit(c)
    order.append(n)
for n in reach: visit(n)
out = []
missing = []
for name in order:
    if name == PERM:
        continue
    if name not in defs:
        missing.append(name); continue
    text = defs[name]
    header, body = split_header(text)
    header = retype(header)
    text = header + body
    def sub(m):
        t = m.group(0)
        if t == 'loop': return 'AspisE2E.PoolCost.loopC'
        if t == 'def': return t
        if t in reach_set: return PFX + t
        return t
    text = tok.sub(sub, text)
    # the defined name itself
    text = re.sub(r'^def(\s+)' + re.escape(PFX + name), 'def\\1' + PFX + name, text)
    out.append(text)
if missing:
    sys.stderr.write('MISSING: %s\n' % missing)
    sys.exit(1)
open(out_path, 'w').write('\n\n'.join(out) + '\n')
print(len(out), 'mirrors')
