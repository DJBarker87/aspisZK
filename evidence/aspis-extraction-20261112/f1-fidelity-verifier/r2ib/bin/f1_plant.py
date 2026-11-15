#!/usr/bin/env python3
"""Status: target not yet established. Six inherited program-observation plants; atomic replacements."""
from pathlib import Path
import sys,json
assert sys.argv[1]=='program'
d=Path(sys.argv[2])
def get(n):return (d/n).read_text()
def put(n,s):
 p=d/n;q=p.with_name(p.name+'.new');q.write_text(s);q.replace(p)
j=json.loads(get('transfer-settle.lean.json'));j['result']='Err(InvalidAccountData)';put('transfer-settle.lean.json',json.dumps(j)+'\n')
s=get('transfer-cert-settle.lean.err');put('transfer-cert-settle.lean.err','\n'.join(l for l in s.splitlines() if 'F1REC\tlog' not in l)+'\n')
out=[]
for l in get('withdrawal-settle.lean.err').splitlines():
 if l.startswith('F1REC\treturn\t') and len(l.split('\t')[2])>10:
  p=l.split('\t');h=p[2];p[2]=h[:20]+('0' if h[20]!='0' else '1')+h[21:];l='\t'.join(p)
 out.append(l)
put('withdrawal-settle.lean.err','\n'.join(out)+'\n')
s=get('transfer-close.lean.err').splitlines();w=[l for l in s if l.startswith('F1REC\twrite')];o=[l for l in s if not l.startswith('F1REC\twrite')];put('transfer-close.lean.err','\n'.join(o+[w[1],w[0],w[2]])+'\n')
put('withdrawal-node-settle.rust.stdout',get('withdrawal-node-settle.rust.stdout').replace('Merkle','Query'))
j=json.loads(get('withdrawal-close.rust.json'))
for a in j['after']:
 if a['lamports']==300317160:a['lamports']+=1
put('withdrawal-close.rust.json',json.dumps(j)+'\n')
