from pathlib import Path
import json,re
D=Path(__file__).resolve().parent;R=D.parents[1]/'REKEY-X21-20261117-round5b'
rows=json.load(open(D/'COMPILES.json'));old=next(x for x in json.load(open(R/'COMPILES.json')) if x['module']==rows[0]['module'])
def axioms(log):return {x.strip() for group in re.findall(r'depends on axioms: \[([^\]]*)\]',log) for x in group.split(',')}
r=rows[0];names=axioms(r['axioms_log']);assert names==axioms(old['axioms_log'])
a=json.load(open(R/'AXIOMS.json'));logical=set(a['logical_axioms']);lookup={x['axiom']:x for x in a['external_axioms']}
def check(ns):assert ns<=logical|lookup.keys()
try:check(names|{'Planted.UnknownAxiom'});raise RuntimeError('plant did not fire')
except AssertionError:pass
check(names);assert r['exit']==0
(D/'AXIOMS.json').write_text(json.dumps({'status':'Status: target not yet established','LEAN_PATH':r['LEAN_PATH'],'same_axiom_union_as_Stream_A_target':True,'planted_unknown_axiom_rejected':True,'logical_axioms':sorted(names&logical),'external_axioms':[lookup[n] for n in sorted(names-logical)]},indent=2)+'\n')
print('axioms',len(names),'external',len(names-logical))
