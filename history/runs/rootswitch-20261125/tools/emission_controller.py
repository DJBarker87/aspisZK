#!/usr/bin/env python3
"""One source-dependent emission target per scope, with committed receipt barriers."""
import json,os,subprocess,time
from emission_core import W,ROWS,table,deps,context,matching,receipts
state={};first={};audits={};start=time.monotonic()
layout=json.loads((W/'STATE.json').read_text());layout_state=layout['state']
def blocker(ds):
    for d in ds:
        if ROWS[d]['cone']=='1' and state.get(d)!='compiled':return first.get(d,d)
        if ROWS[d]['cone']=='0' and ROWS[d]['layout_cone']=='1' and layout_state.get(d)!='compiled':
            return layout['first_blocker'].get(d,d)
def build(m,label,oneoff=False):
    same=matching(m,receipts());good=[r for r in same if r['exit']==0]
    if good:r=good[-1]
    elif same and not oneoff:r=same[-1]
    else:
        env=dict(os.environ)
        if oneoff:env['ROOTSWITCH_EMISSION_ONEOFF']='approved'
        rc=subprocess.run(['bash',str(W/'tools/emission_target.sh'),m,label],env=env).returncode
        p=W/'receipts'/label/'result.json'
        if not p.exists():
            (W/'EMISSION-PAUSE-REASON').write_text(f'{m}: runner exit {rc} before receipt; inspect disk/admission/guard\n')
            raise RuntimeError(('runner without receipt',m,rc))
        r=json.loads(p.read_text())
    while not (W/'receipts'/r['run']/'ACK').exists():time.sleep(.25)
    return 'compiled' if r['exit']==0 else 'failed'
def audit_ready(final=False):
    for row in table('EMISSION-HEADLINES.tsv'):
        a=row['audit_module']
        if a in audits:continue
        b=blocker(deps(a))
        if b:
            if final:audits[a]='blocked'
        else:audits[a]=build(a,'emit-audit-'+row['root']+'-'+context(a)[:10])
    (W/'EMISSION-AUDITS.json').write_text(json.dumps(audits)+'\n')
for row in table('EMISSION-ORDER.tsv'):
    m=row['module'];b=blocker(deps(m))
    if b:state[m]='blocked';first[m]=b
    else:
        label='emit-'+row['sequence'].zfill(5)+'-'+context(m)[:10]
        state[m]=build(m,label)
        if m=='ProverAspis.Funs' and state[m]=='failed':
            same=matching(m,receipts())
            if len(same)==1:
                log=(W/'receipts'/same[0]['run']/'output').read_text(errors='replace').lower()
                if any(s in log for s in ['memory','killed','oom']):state[m]=build(m,label+'-oneoff',True)
        if state[m]=='failed':first[m]=m
    (W/'EMISSION-STATE.json').write_text(json.dumps(dict(state=state,first_blocker=first))+'\n')
    audit_ready()
audit_ready(True)
summary=dict(cone=len(state),compiled=list(state.values()).count('compiled'),failed=list(state.values()).count('failed'),
             blocked=list(state.values()).count('blocked'),first_blocker=first,audits=audits,wall_seconds=round(time.monotonic()-start,3))
(W/'SUMMARY-emission.json').write_text(json.dumps(summary)+'\n');(W/'DONE-emission').write_text('complete\n')
