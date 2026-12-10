#!/usr/bin/env python3
"""Generate straight-line simulation and cost theorems for the Pool mirrors (M-F1-7 Phase E).

usage: gen_pool_cost_proofs.py Funs.lean pool_reach.txt costs.tsv manual.lean out.lean
costs.tsv rows:  <definition name> <TAB> <bound N | -> <TAB> <flags>
  flags: proj  (theorem takes `view` and `proj : FieldProjection2 view`, passed to callee lemmas that need it)
         manual (skip: proved by hand elsewhere)
         sim-only / cost-only
"""
import re, sys
src_path, reach_path, costs_path, manual_path, out_path = sys.argv[1:6]
reach = [l.strip() for l in open(reach_path) if l.strip()]
PERM = 'aspis_statement.poseidon2.permute_optimized_untraced'
reach_set = set(reach) | {PERM}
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
        k = j
        while lines[k - 1].strip() == '':
            k -= 1
        defs[name] = '\n'.join(lines[i:k])
        i = j
    else:
        i += 1
tok = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")

def mangle(n): return n.replace('.', '_')

def header_binders(text):
    # header up to first top-level ':=' ; binders = parenthesised groups before the final ':'
    depth = 0; end = None
    for p in range(len(text) - 1):
        c = text[p]
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ':' and text[p + 1] == '=' and depth == 0: end = p; break
    header = text[:end]
    depth = 0; last = -1
    for p, c in enumerate(header):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ':' and depth == 0: last = p
    params = header[:last]
    # strip 'def NAME'
    params = re.sub(r'^def\s+\S+', '', params.strip(), count=1).strip()
    # collect binder groups
    groups = []
    depth = 0; cur = ''
    for c in params:
        if c in '([{':
            if depth == 0: cur = ''
            depth += 1
            cur += c
        elif c in ')]}':
            depth -= 1
            cur += c
            if depth == 0: groups.append(cur)
        elif depth > 0:
            cur += c
    names = []
    for g in groups:
        if g[0] in '{[': continue
        body = g[1:-1]
        nm = body.split(' : ')[0] if ' : ' in body else body.split(':')[0]
        names += nm.split()
    return params, names

costs = {}
for l in open(costs_path):
    if not l.strip() or l.startswith('#'): continue
    f = l.rstrip('\n').split('\t')
    costs[f[0]] = (f[1], f[2].split(',') if len(f) > 2 else [])

manual = {}
cur = None
for l in open(manual_path).read().split('\n'):
    m = re.match(r'^-- BEGIN (\S+)$', l)
    if m: cur = m.group(1); manual[cur] = []; continue
    if l.startswith('-- END'): cur = None; continue
    if cur is not None: manual[cur].append(l)
order = []
seen = set()
callees = {n: [t for t in set(tok.findall(defs[n])) if t in reach_set and t != n] for n in reach if n in defs}
def visit(n):
    if n in seen: return
    seen.add(n)
    for c in sorted(callees.get(n, [])):
        if c != PERM: visit(c)
    order.append(n)
for n in reach: visit(n)

out = []
if PERM in manual: out.append('\n'.join(manual[PERM]))
for n in order:
    if n not in costs: continue
    N, flags = costs[n]
    if 'manual' in flags and 'stub' not in flags:
        if n in manual: out.append('\n'.join(manual[n]))
        else: sys.stderr.write('no manual fragment for %s\n' % n)
        continue
    stub = 'stub' in flags
    params, names = header_binders(defs[n])
    needs = 'proj' in flags
    extra = ''
    if needs:
        extra = '(view : AspisContracts.CoreSliceIteratorModel.FieldView2) (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view) '
    args = ' '.join(names)
    real = n
    mir = 'C.' + n
    def lemma_args(c, kind):
        cflags = costs.get(c, ('-', []))[1]
        base = ('sim_' if kind == 'sim' else 'cost_') + mangle(c)
        if 'proj' in cflags and needs: return base + ' view proj'
        return base
    sims = ', '.join(lemma_args(c, 'sim') for c in sorted(callees.get(n, [])))
    stub = 'stub' in flags
    body = ('  sorry' if stub else f"  unfold {mir} {real}\n  try dsimp only\n  simcost_auto [{sims}]")
    out.append(f"""theorem sim_{mangle(n)} {extra}{params} :
    SimCost ({mir} {args}) ({real} {args}) {N} := by
{body}
""")
    if n + '#extra' in manual: out.append('\n'.join(manual[n + '#extra']))
open(out_path, 'w').write('\n'.join(out))
print(len(out), 'theorems')
