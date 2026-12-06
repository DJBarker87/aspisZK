#!/usr/bin/env python3
"""Continue independent targets; await a committed receipt before each next call."""
import csv, hashlib, json, os, pathlib, subprocess, time
w = pathlib.Path(os.environ['W'])
def table(n): return list(csv.DictReader((w/n).open(), delimiter='\t'))
rows = {r['module']:r for r in table('MANIFEST.tsv')}
order = table('ORDER.tsv')
start = time.monotonic()
state = {}
first_blocker = {}
audits={}
def build(m, label, oneoff=False):
    sha = hashlib.sha256((w/'src'/pathlib.Path(*m.split('.')).with_suffix('.lean')).read_bytes()).hexdigest()
    prior = [(p,json.loads(p.read_text())) for p in (w/'receipts').glob('*/result.json')]
    same = [(p,r) for p,r in prior if r['target']==m and r['source_sha256']==sha]
    accepted=[(p,r) for p,r in same if r['exit']==0]
    if accepted: p,r=accepted[-1]
    elif same and not oneoff: p,r = same[-1]
    else:
        env=dict(os.environ)
        if oneoff:env['ROOTSWITCH_BIN_ONEOFF']='approved'
        result = subprocess.run(['bash',str(w/'tools/target.sh'),m,label],env=env)
        p = w/'receipts'/label/'result.json'
        if not p.exists():
            (w/'PAUSE-REASON').write_text(f'{m}: runner exit {result.returncode} before receipt; inspect disk/admission/guard\n')
            raise RuntimeError(('runner without receipt', m, result.returncode))
        r=json.loads(p.read_text())
    while not (p.parent/'ACK').exists(): time.sleep(.25)
    return 'compiled' if r['exit']==0 else 'failed'
def audit_ready(final=False):
    for src in sorted((w/'src').glob('RootsAudit_*.lean')):
        m=src.stem
        if m in audits:continue
        imports=[line.split()[1] for line in src.read_text().splitlines() if line.startswith('import ')]
        bad=[d for d in imports if d in rows and rows[d]['cone']=='1' and state.get(d)!='compiled']
        if bad:
            if final:
                audits[m]='blocked';first_blocker[m]=first_blocker.get(bad[0],bad[0])
        else:audits[m]=build(m,'audit-'+m.removeprefix('RootsAudit_'))
    (w/'AUDITS.json').write_text(json.dumps(audits)+'\n')
for row in order:
    m = row['module']
    deps = [d for d in rows[m]['imports'].split(',') if d in rows and rows[d]['cone']=='1']
    bad = [d for d in deps if state.get(d)!='compiled']
    if bad:
        state[m]='blocked'; first_blocker[m]=first_blocker.get(bad[0],bad[0])
    else:
        state[m]=build(m, 'walk-'+row['sequence'].zfill(5))
        if m=='BinHonestStartFrames' and state[m]=='failed':
            prior=[(p,json.loads(p.read_text())) for p in (w/'receipts').glob('*/result.json')]
            same=[(p,r) for p,r in prior if r['target']==m]
            if len(same)==1:
                log=(same[0][0].parent/'output').read_text(errors='replace').lower()
                if any(x in log for x in ('memory','killed','oom')):
                    state[m]=build(m,'walk-'+row['sequence'].zfill(5)+'-oneoff',oneoff=True)
        if state[m]=='failed': first_blocker[m]=m
    (w/'STATE.json').write_text(json.dumps(dict(state=state, first_blocker=first_blocker))+'\n')
    audit_ready()
audit_ready(final=True)
summary=dict(cone=len(order),compiled=list(state.values()).count('compiled'),failed=list(state.values()).count('failed'),
             blocked=list(state.values()).count('blocked'), first_blocker=first_blocker, audits=audits,
             wall_seconds=round(time.monotonic()-start,3))
(w/'SUMMARY.json').write_text(json.dumps(summary)+'\n');(w/'DONE').write_text('complete\n')
