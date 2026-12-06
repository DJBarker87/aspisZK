#!/usr/bin/env python3
"""Compare the audit outputs of the unified build with the expected outputs recorded in the repository.
usage: compare_audits.py <repo> <revision> <audit-directory> <out.tsv>"""
import sys, subprocess, csv, io, re, json
repo, rev, aud, outp = sys.argv[1:5]
show = lambda p: subprocess.run(['git', '-C', repo, 'show', f'{rev}:{p}'], capture_output=True, check=True).stdout.decode()
rd = lambda n: open(f'{aud}/{n}.out', errors='replace').read()
norm = lambda s: ' '.join(s.split()); names = lambda x: [v.strip() for v in x.strip('[]').split(',') if v.strip()]
rows = []
# privacy: 32 headlines, statement text whitespace-normalised, axiom names as a list (logic of the privacy runner)
exp = [r for n in ('HEADLINES-AFTER.tsv', 'HEADLINES-AFTER-cert.tsv') for r in csv.DictReader(io.StringIO(show('history/runs/unify-20261125/' + n)), delimiter='\t')]
outs = {n: rd(n) for n in ('UnifyHeadlineAudit', 'UnifyCertificateAudit')}
for r in exp:
    n = r['headline']; text = outs['UnifyCertificateAudit' if r['environment'] == 'certificate' else 'UnifyHeadlineAudit']
    ms = list(re.finditer(r"(?m)^'" + re.escape(n) + r"'\s+depends on axioms:\s*(\[[^\]]*\])", text))
    if len(ms) != 1: rows.append(('privacy', n, 'MISSING', 'MISSING', len(names(r['axioms'])))); continue
    st = list(re.finditer(r'(?m)^' + re.escape(n) + r'(?=\s|:|\.\{)', text[:ms[0].start()]))
    check = text[st[-1].start():ms[0].start()].strip() if st else ''
    rows.append(('privacy', n, norm(check) == norm(r['check_output']), names(ms[0][1]) == names(r['axioms']), len(names(ms[0][1]))))
# campaign: five statements must occur exactly; whole output against the reference run
c = rd('CampaignAudit'); ref = show('history/research/future-version/refine/fresh-clone-x22-20261126/audit-output.txt')
fc = json.loads(show('history/research/future-version/refine/root-switch-20261125/FINAL-COMPARISON.json'))
strings = []
def walk(x):
    if isinstance(x, str) and 'AspisRR.RoundKSC5.' in x and len(x) > 60: strings.append(x)
    elif isinstance(x, dict): [walk(v) for v in x.values()]
    elif isinstance(x, list): [walk(v) for v in x]
walk(fc); strings = sorted(set(strings))
for nme in ('single_pass_final', 'campaign_D4_final', 'campaign_bound_final', 'campaign_count_final', 'campaign_split_final'):
    full = 'AspisRR.RoundKSC5.' + nme
    cand = [s for s in strings if s.startswith(full + ' ') or s.startswith(full + '\n')]
    exact = any(s.strip() in c for s in cand) if cand else 'NO-EXPECTED-STRING'
    ax = re.search(r"(?m)^'" + re.escape(full) + r"' depends on axioms: (\[[^\]]*\])", c)
    rows.append(('campaign', full, exact, bool(ax) and names(ax[1]) == ['propext', 'Classical.choice', 'Quot.sound'], len(names(ax[1])) if ax else 0))
rows.append(('campaign', '(whole output equals the reference fresh-clone run)', c == ref, norm(c) == norm(ref), ''))
# fund: byte equality with the recorded audit of the fund walk
try:
    f = rd('FundAxioms'); reff = show('history/research/future-version/refine/fund-switch-20261125/AXIOMS.txt')
    for nme, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", f): rows.append(('fund', nme, 'n/a (axioms only)', nme in reff, len(names(body))))
    rows.append(('fund', '(whole output equals the recorded audit)', f == reff, norm(f) == norm(reff), ''))
except FileNotFoundError: rows.append(('fund', 'FundAxioms', 'NOT RUN', 'NOT RUN', ''))
with open(outp, 'w') as fo:
    fo.write('area\theadline\tstatement matches\taxioms match\taxiom count\n'); [fo.write('\t'.join(map(str, r)) + '\n') for r in rows]
import collections
print(collections.Counter((r[0], str(r[2]), str(r[3])) for r in rows))
