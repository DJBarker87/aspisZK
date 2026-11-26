#!/usr/bin/env python3
"""Pin the item-29 reverse cone without changing first-pass sources or receipts."""
import csv, hashlib, json, pathlib
E=pathlib.Path('evidence/rootswitch-20261125')
def table(p):return list(csv.DictReader(p.open(),delimiter='\t'))
def write(n,rows):
    with (E/n).open('w') as f:
        w=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
rows=table(E/'MANIFEST.tsv');by={r['module']:r for r in rows}
roots={m for m in by if m.startswith('ProverAspis.')};assert len(roots)==4
cone=set(roots)
while True:
    new=cone|{m for m,r in by.items() if set(r['imports'].split(','))&cone}
    if new==cone:break
    cone=new
order=[r['module'] for n in ['ORDER.tsv','ORDER-cert.tsv'] for r in table(pathlib.Path('evidence/unify-20261125')/n)]
assert len(order)==len(by)
for r in rows:
    m=r['module'];r['layout_cone']=r['cone'];r['cone']=str(int(m in cone))
    r['host_source']='src/'+m.replace('.','/')+'.lean'
    if m in roots:
        r['tip_path']='evidence/node-tag-20261123/union-src/'+m.replace('.','/')+'.lean'
        b=pathlib.Path(r['tip_path']).read_bytes();r['sha256']=hashlib.sha256(b).hexdigest()
        r['host_source']='emission-src/'+m.replace('.','/')+'.lean';r['origin']='49088c61414'
write('EMISSION-MANIFEST.tsv',rows)
write('EMISSION-ORDER.tsv',[dict(sequence=i+1,module=m) for i,m in enumerate(order) if m in cone])
audits=[]
for r in table(E/'HEADLINES-BEFORE.tsv'):
    root=r.get('audit_root','') or r['module']
    if root in cone:audits.append(dict(headline=r['headline'],root=root,audit_module='RootsAudit_'+root))
write('EMISSION-HEADLINES.tsv',audits)
summary=dict(modules=len(cone),layout_overlap=sum(r['layout_cone']=='1' and r['cone']=='1' for r in rows),
             roots=sorted(roots),headlines=len(audits),source_pin='49088c61414')
(E/'EMISSION-PLAN.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
