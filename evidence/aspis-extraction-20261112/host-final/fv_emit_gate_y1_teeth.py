#!/usr/bin/env python3
"""X7 gate (ix) teeth (Y1): every Y1 check of gate (ix) is run on its planted cases inside each driver run, with the
scripts next to this one, and must give the expected verdict. A tool record; nothing here is a proof.

Cases (inputs in fv_emit_y1_teeth/, copied from lane Y1's plant runs; see host-final/README.md):
  ix   fv_emit_gate_backfn.py on planted emissions (Lean + LLBC): p1_iter_mut_rev (dep; rule U), s1_refcell_borrow_mut
       (dep; rule A, and rule C listed), mutants M1 (rules A and B, on control c3) and M4 (rule B, on control c4) must
       FAIL with those rules; the controls c1, c3, c4 (crate) must pass.
  E    fv_emit_gate_iterwalk.py (with the keeps file) on planted LLBCs: m1_nth_back E1, m8_generic_fwd E3,
       m10_byvalue_generic E2 must FAIL; m9_shared_generic must pass with an EXEMPT-SHARED line; c1_fwd_iter_mut must
       pass.
  C/D  fv_emit_gate_rulec_rows.py on this run's own listing (gates/ix-<P>.listed.tsv) with a copy of the program's
       trust maps from which one row is removed: the row of the first listed callee matched exactly whose
       normalised keys no other map row shares (so that no other row can stand in for it): must FAIL naming it.
  C2   fv_emit_gate_extmap.py on this run's externals.tsv, likewise with the row of the first such externals row
       removed: must FAIL naming that row.
  C3   fv_emit_gate_changelog.py: an unlisted class change, an entry without a change, the backfill without one
       entry, the Rent/Clock `get` collision with an entry naming one of the two and one naming just `get` must FAIL;
       the real v2 transition and the collision with both entries must pass.
usage: fv_emit_gate_y1_teeth.py <run dir> <trust/TRUST-MAPS.tsv>
Prints one line per case and a final `gate (ix-teeth) ...: pass|FAIL`. Writes only under <run dir>/gates/ix-teeth/."""
import os, subprocess, sys
from collections import Counter

B = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, B)
from fv_emit_gate_extmap import candidates, split_top, strip_note  # noqa: E402
T = os.path.join(B, 'fv_emit_y1_teeth')
O, CFG = sys.argv[1], sys.argv[2]
OUT = os.path.join(O, 'gates', 'ix-teeth')
os.makedirs(OUT, exist_ok=True)
results = []


def run(name, argv):
    p = subprocess.run([sys.executable, '-I'] + argv, capture_output=True, text=True)
    with open(os.path.join(OUT, name + '.txt'), 'w') as f:
        f.write(p.stdout + p.stderr)
    return p.stdout + p.stderr


def last(text):
    lines = [l for l in text.splitlines() if l.strip()]
    return lines[-1] if lines else ''


def case(name, ok, detail):
    results.append(ok)
    print('%-44s %s  %s' % (name, 'as expected' if ok else 'NOT AS EXPECTED', detail))


# ---- gate ix
LIB = os.path.join(B, 'fv_emit_gate_backfn_libtypes.tsv')
IX = [  # (case dir, Funs.lean dir, LLBC dir, expected: None = pass, else the rules that must fire)
    ('p1_iter_mut_rev-dep', None, None, 'U'),
    ('s1_refcell_borrow_mut-dep', None, None, 'A'),
    ('mutant-M1', None, 'c3_subslice_copy-crate', 'AB'),
    ('mutant-M4', None, 'c4_field_helper-crate', 'B'),
    ('c1_fwd_iter_mut-crate', None, None, None),
    ('c3_subslice_copy-crate', None, None, None),
    ('c4_field_helper-crate', None, None, None),
]
for d, _, ld, want in IX:
    D = os.path.join(T, 'ix', d)
    L = os.path.join(T, 'ix', ld or d, 'out.llbc')
    argv = [os.path.join(B, 'fv_emit_gate_backfn.py'), '--funs', os.path.join(D, 'Funs.lean'), '--lib-types', LIB,
            '--llbc', L, '--label', 'teeth-' + d, '--out', os.path.join(OUT, 'ix-' + d)]
    for opt, fn in (('--funs-external', 'FunsExternal_Template.lean'), ('--types', 'Types.lean'),
                    ('--types-external', 'TypesExternal_Template.lean')):
        if os.path.exists(os.path.join(D, fn)):
            argv += [opt, os.path.join(D, fn)]
    out = run('ix-' + d, argv)
    hits = open(os.path.join(OUT, 'ix-' + d + '.hits.tsv')).read().splitlines()[1:] if os.path.exists(
        os.path.join(OUT, 'ix-' + d + '.hits.tsv')) else []
    rules = sorted({h.split('\t')[0] for h in hits if h})
    v = last(out)
    if want is None:
        case('ix ' + d, ': pass' in v, v)
    else:
        case('ix ' + d, ': FAIL' in v and all(r in rules for r in want), '%s; rules %s, expected %s' % (v, ''.join(rules), want))
listed = os.path.join(OUT, 'ix-s1_refcell_borrow_mut-dep.listed.tsv')
nl = sum(1 for l in open(listed).read().splitlines()[1:] if l.startswith('C\t')) if os.path.exists(listed) else 0
case('ix s1_refcell_borrow_mut-dep listing (rule C)', nl > 0, '%d rule C rows listed' % nl)

# ---- E rules
KEEPS = os.path.join(B, 'fv_emit_gate_iterwalk_keeps.txt')
for f, want in (('m1_nth_back-dep', 'E1'), ('m8_generic_fwd-dep', 'E3'), ('m10_byvalue_generic-dep', 'E2'),
                ('m9_shared_generic-dep', 'EXEMPT-SHARED'), ('c1_fwd_iter_mut-dep', None)):
    out = run('e-' + f, [os.path.join(B, 'fv_emit_gate_iterwalk.py'), os.path.join(T, 'e', f + '.llbc'), 'y1_plant',
                         '--keeps', KEEPS, '--label', 'teeth-' + f])
    rules = {l.split('\t')[0] for l in out.splitlines() if '\t' in l}
    v = last(out)
    if want in ('E1', 'E2', 'E3'):
        case('E ' + f, ': FAIL' in v and want in rules, '%s; expected %s' % (v, want))
    elif want == 'EXEMPT-SHARED':
        case('E ' + f, ': pass' in v and want in rules, '%s; EXEMPT-SHARED line %s' % (v, 'present' if want in rules else 'MISSING'))
    else:
        case('E ' + f, ': pass' in v, v)

# ---- C/D rows and C2 on this run, with one map row removed
cfg = {}
for l in open(CFG).read().splitlines():
    if l.startswith('#') or l.startswith('program\t') or not l.strip():
        continue
    f = l.split('\t')
    cfg[f[0]] = f[1].split()
TD = os.path.dirname(CFG)


def unique_paths(prog):
    """map path cells whose every candidate key belongs to that row alone"""
    owner = Counter()
    rows = []
    for m in cfg[prog]:
        lines = [x for x in open(os.path.join(TD, m)).read().split('\n') if x and not x.startswith('#')][1:]
        for x in lines:
            cell = x.split('\t')[0]
            keys = set()
            for piece in split_top(strip_note(cell), ', '):
                keys |= candidates(piece)
            rows.append((cell, keys))
            owner.update(keys)
    return {cell for cell, keys in rows if all(owner[k] == 1 for k in keys)}


def without(prog, path, tag):
    """copies of the program's maps with every row whose path cell is `path` removed"""
    outs = []
    for m in cfg[prog]:
        lines = open(os.path.join(TD, m)).read().split('\n')
        keep = [x for x in lines if x.split('\t')[0] != path]
        q = os.path.join(OUT, '%s-%s-%s' % (prog, tag, os.path.basename(m)))
        open(q, 'w').write('\n'.join(keep))
        outs += ['--map', q]
    return outs


for P in ('verifier', 'pool'):
    raw = None
    for dd in os.listdir(os.path.join(O, P, 'aeneas', 'raw')):
        if os.path.exists(os.path.join(O, P, 'aeneas', 'raw', dd, 'FunsExternal_Template.lean')):
            raw = os.path.join(O, P, 'aeneas', 'raw', dd)
    rows_out = os.path.join(O, 'gates', 'ix-c-rows-%s.txt' % P)
    first = None
    uniq = unique_paths(P)
    if os.path.exists(rows_out):
        for l in open(rows_out).read().splitlines():
            f = l.split('\t')
            if len(f) >= 7 and f[0] in ('C', 'D') and f[-1] == 'ok' and '(exact)' in f[5] and f[2] in uniq:
                first = f[2]
                break
    if first is None or raw is None:
        case('C/D rows %s, a row removed' % P, False, 'no listed callee with an exact row in %s' % rows_out)
    else:
        out = run('crows-' + P, [os.path.join(B, 'fv_emit_gate_rulec_rows.py'), '--listed',
                                 os.path.join(O, 'gates', 'ix-%s.listed.tsv' % P), '--funs-external',
                                 os.path.join(raw, 'FunsExternal_Template.lean')] + without(P, first, 'crows') +
                  ['--label', 'teeth-' + P])
        named = any(first in l and ('FAIL' in l or 'no row' in l) for l in out.splitlines())
        case('C/D rows %s, a row removed' % P, ': FAIL' in last(out) and named, '%s; removed %s' % (last(out), first))
    ext = os.path.join(O, P, 'externals.tsv')
    erow = next((l.split('\t')[0] for l in open(ext).read().splitlines()[1:] if l.split('\t')[0] in uniq), None) \
        if os.path.exists(ext) else None
    if erow is None:
        case('C2 %s, a row removed' % P, False, 'no externals.tsv')
    else:
        out = run('c2-' + P, [os.path.join(B, 'fv_emit_gate_extmap.py'), '--externals', ext] + without(P, erow, 'c2') +
                  ['--label', 'teeth-' + P])
        named = any(l.startswith(erow + '\t') and 'FAIL' in l for l in out.splitlines())
        case('C2 %s, a row removed' % P, ': FAIL (1 rows' in last(out) and named, '%s; removed %s' % (last(out), erow))

# ---- C3
C = os.path.join(T, 'c3')
C3 = os.path.join(B, 'fv_emit_gate_changelog.py')
PE = os.path.join(C, 'externals-pool-r2f-17ac974ab2e.tsv')
VE = os.path.join(C, 'externals-verifier-0e08c52c3ca.tsv')
CL = os.path.join(C, 'changelog-9501ecb9b69.md')
FIRST, V2 = os.path.join(C, 'pool-map-r2f-first-a1c9c03137c.tsv'), os.path.join(C, 'pool-map-r2f-v2-dc146b86e44.tsv')
C3CASES = [
    ('control: first r2f map to v2', [CL, 'pool', PE, [FIRST], [V2], 'v2 maps', None], 'pass'),
    ('planted unlisted change', [CL, 'pool', PE, [FIRST], [os.path.join(C, 'PLANTED-POOL-MAP-unlisted-change.tsv')], 'v2 maps', None], 'FAIL (1 unlisted class changes, 0 entries'),
    ('planted entry without change', [os.path.join(C, 'PLANTED-CHANGELOG-entry-without-change.md'), 'pool', PE, [FIRST], [V2], 'v2 maps', None], 'FAIL (0 unlisted class changes, 1 entries'),
    ('planted backfill entry removed', [os.path.join(C, 'PLANTED-CHANGELOG-backfill-entry-3-removed.md'), 'verifier', VE,
                                        [os.path.join(C, 'verifier-sdk-map-d5be496dbdf.tsv'), os.path.join(C, 'verifier-r2-map-d5be496dbdf.tsv')],
                                        [os.path.join(C, 'verifier-sdk-map-0ab843154e4.tsv'), os.path.join(C, 'verifier-std-map-0ab843154e4.tsv')],
                                        'Backfill', 'r2 (d5be)'], 'FAIL (1 unlisted class changes, 0 entries'),
    ('collision: entry for Rent get only', [os.path.join(C, 'PLANTED-CHANGELOG-collision-rent-only.md'), 'pool', PE, [V2], [os.path.join(C, 'PLANTED-POOL-MAP-get-collision.tsv')], 'plant collision', None], 'FAIL (1 unlisted class changes, 0 entries'),
    ('collision: entries for both', [os.path.join(C, 'PLANTED-CHANGELOG-collision-both.md'), 'pool', PE, [V2], [os.path.join(C, 'PLANTED-POOL-MAP-get-collision.tsv')], 'plant collision', None], 'pass'),
    ('collision: entry naming just get', [os.path.join(C, 'PLANTED-CHANGELOG-collision-get-only.md'), 'pool', PE, [V2], [os.path.join(C, 'PLANTED-POOL-MAP-get-collision.tsv')], 'plant collision', None], 'FAIL (2 unlisted class changes, 1 entries'),
]
for i, (name, (cl, prog, ex, old, new, sec, tr), want) in enumerate(C3CASES):
    argv = [C3, '--changelog', cl, '--program', prog, '--externals', ex, '--section', sec, '--label', 'teeth-c3-%d' % i]
    for m in old:
        argv += ['--old', m]
    for m in new:
        argv += ['--new', m]
    if tr:
        argv += ['--transition', tr]
    out = run('c3-%d' % i, argv)
    v = last(out)
    ok = (': pass (' in v) if want == 'pass' else (want in v)
    if name == 'collision: entry for Rent get only':
        ok = ok and any('Rent}::get\t' in l and 'listed: solana_sysvar Rent::get' in l for l in out.splitlines())
    if name == 'collision: entry naming just get':
        ok = ok and 'ambiguous' in out
    case('C3 ' + name, ok, v)

n, k = len(results), sum(results)
print('gate (ix-teeth) Y1 plants of gates ix, ix-E, ix-C rows, ix-C2, ix-C3: %s (%d of %d cases as expected)' % (
    'pass' if n == k else 'FAIL', k, n))
