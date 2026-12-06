#!/usr/bin/env python3
"""Stage the unified build from git objects of one commit: every source of SELECTION.tsv at its tip_path, checked
by sha256, written under src/ by module name; the audit files; plan.json (imports inside the selection).
usage: stage_unified.py <bare-clone> <revision> <out-directory> [extra.tsv]
extra.tsv (module, path, sha256, group): modules outside the selection to try as a labelled group."""
import sys, subprocess, csv, io, hashlib, json, re, pathlib, collections
G, REV, OUT = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
def git(*a, inp=None): return subprocess.run(['git', '-C', G, *a], input=inp, capture_output=True, check=True).stdout
rev = git('rev-parse', REV).decode().strip()
sel = [r for r in csv.DictReader(io.StringIO(git('show', f'{rev}:build/proofs/selection/SELECTION.tsv').decode()), delimiter='\t') if r['rule'] != 'library']
AUD = {'FundAxioms': 'history/runs/superseded-lean/docs/research/future-version/refine/fund-switch-20261125/FundAxioms.lean',
       'UnifyHeadlineAudit': 'history/runs/superseded-lean/evidence/unify-20261125/lean/UnifyHeadlineAudit.lean',
       'UnifyCertificateAudit': 'history/runs/superseded-lean/evidence/unify-20261125/lean/UnifyCertificateAudit.lean'}
items = [(r['module'], r['tip_path'], r['sha256'], r['rule'] + '/' + r['from']) for r in sel] + [(m, p, None, 'audit') for m, p in AUD.items()]
if len(sys.argv) > 4:
    items += [tuple(l.rstrip('\n').split('\t')) for l in open(sys.argv[4]) if l.strip()]
out = git('cat-file', '--batch', inp=''.join(f'{rev}:{p}\n' for _, p, _, _ in items).encode())
names = ['single_pass_final', 'campaign_D4_final', 'campaign_bound_final', 'campaign_count_final', 'campaign_split_final']
camp = ('import AspisRRKSC5Final\n' + ''.join(f'#check AspisRR.RoundKSC5.{n}\n#print axioms AspisRR.RoundKSC5.{n}\n' for n in names)).encode()
blobs = {}; i = 0
for m, p, h, g in items:
    j = out.index(b'\n', i); head = out[i:j].split(); assert head[-1] != b'missing', p
    n = int(head[2]); b = out[j+1:j+1+n]; i = j + 2 + n
    assert h is None or hashlib.sha256(b).hexdigest() == h, (m, p)
    assert m not in blobs, m
    blobs[m] = (b, p, g)
blobs['CampaignAudit'] = (camp, '(generated: #check and #print axioms of the five campaign statements)', 'audit')
imp = re.compile(rb'^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.\']+)', re.M)
def uncomment(b):
    # Preserve line boundaries while removing nested Lean block and line comments.
    out = bytearray(); i = 0; depth = 0
    while i < len(b):
        pair = b[i:i+2]
        if pair == b"/-": depth += 1; out.extend(b"  "); i += 2
        elif depth and pair == b"-/": depth -= 1; out.extend(b"  "); i += 2
        elif not depth and pair == b"--":
            j = b.find(b"\n", i); j = len(b) if j < 0 else j
            out.extend(b" " * (j-i)); i = j
        else:
            out.append(b[i] if not depth or b[i] == 10 else 32); i += 1
    return bytes(out)

LIB = {"Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
EXTRA = {'AspisFormal.CircleFibreRoots': ['-DmaxRecDepth=20000'], 'R0P.CircleSampler': ['-DmaxHeartbeats=1000000']}
plan = {}; unres = collections.Counter()
for m, (b, p, g) in blobs.items():
    f = OUT / 'src' / (m.replace('.', '/') + '.lean'); f.parent.mkdir(parents=True, exist_ok=True); f.write_bytes(b)
    ds = sorted({d.decode() for d in imp.findall(uncomment(b))}); deps = [d for d in ds if d in blobs]
    for d in ds:
        if d not in blobs and d.split('.')[0] not in LIB: unres[m + ' -> ' + d] += 1
    plan[m] = {'path': p, 'sha256': hashlib.sha256(b).hexdigest(), 'deps': deps, 'group': g, 'extra': EXTRA.get(m, [])}
json.dump({'source_revision': rev, 'modules': plan}, open(OUT / 'plan.json', 'w'), indent=0)
# cycle check and depth
indeg = {m: len(v['deps']) for m, v in plan.items()}; rev_ = collections.defaultdict(list)
for m, v in plan.items():
    for d in v['deps']: rev_[d].append(m)
q = [m for m, k in indeg.items() if k == 0]; seen = 0
while q:
    x = q.pop(); seen += 1
    for y in rev_[x]:
        indeg[y] -= 1
        if indeg[y] == 0: q.append(y)
print('revision', rev, '| staged', len(plan), '| selected', len(sel), '| audit files', len(plan) - len(sel), '| orderable', seen, '| unresolved non-library imports:', dict(unres))
print('groups:', dict(collections.Counter(v['group'].split('/')[0] for v in plan.values())), '| modules with extra flags present:', [m for m in EXTRA if m in plan])
print('audit deps:', {m: len(plan[m]['deps']) for m in list(AUD) + ['CampaignAudit']})
