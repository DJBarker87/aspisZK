#!/usr/bin/env python3
"""Check retained static export against the selected symbolic source constants."""
import csv,hashlib,json,pathlib,re
E=pathlib.Path(__file__).resolve().parents[1]
root=E.parents[1]
manifest=list(csv.DictReader((root/'evidence/unify-20261125/MANIFEST-66.tsv').open(),delimiter='\t'))
row=next(x for x in manifest if x['module']=='R0P.CopyConstants')
p=root/row['source_path']; raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()==row['sha256']
s=json.loads((E/'cert/r007/public-static.json').read_text())
mask=re.search(r'def copyActiveRowMasks[^\n]*:= !\[([^\]]*)\]',raw.decode())
values=list(map(int,mask[1].split(',')))
assert values==s['active_masks']
inactive=[r for r in range(1024) if not values[r//16]&(1<<(r%16))]
assert inactive==s['inactive'] and len(inactive)==810 and inactive[0]==0 and inactive[-1]==1023
tau=[3,4,2,0,1]
order=[sum(((j>>(2*d))&3)<<(2*tau[d]) for d in range(5)) for j in range(1024)]
assert order==s['coefficient_to_row'] and all(order[order[j]]==j for j in range(1024))
assert s['first']==list(range(56)) and s['nodes']==list(range(28))
out={'static_export_sha256':hashlib.sha256((E/'cert/r007/public-static.json').read_bytes()).hexdigest(),
     'selected_mask_module':row['module'],'selected_mask_source':row['source_path'],
     'selected_mask_sha256':row['sha256'],'mask_values':len(values),'inactive_rows':len(inactive),
     'pivot':inactive[0],'coefficient_indices':len(order),'first_coefficients':56,'nodes':28,
     'result':'all displayed static data agree; scan record, not a Lean certificate'}
(E/'cert/STATIC-BINDING.json').write_text(json.dumps(out,indent=2)+'\n')
print('Static source binding: 64 masks, 810 inactive rows, 1024 coefficient indices, 56 first indices, 28 nodes')
