#!/usr/bin/env python3
"""Status: target not yet established. Compare the round gate's measured CU fields.
The function-level rows here are the verifier invocation and the Pool's own
part (Pool CU less verifier CU), as in preceding round records. Internal Rust
helpers are not independently metered by this harness.
"""
import copy,csv,json,sys
from pathlib import Path
STATUS='Status: target not yet established'
HEAD_MAX=1264035;FROZEN_MAX=1262410

def load(path):
 d=json.loads(Path(path).read_text());out={}
 for scene in d['results']:
  for elf in scene['elfs']:
   for run in elf['runs']:
    key=(scene['scenario'],elf['elf'],run['variant'])
    out[key]=(scene,run)
 return d,out

def limits(head,round_):
 errors=[]
 successful=[r for _,r in round_.values() if r.get('error') is None]
 peak=max(r['transaction_cu'] for r in successful)
 if peak>HEAD_MAX*1.01:errors.append('heaviest +1%')
 if peak>FROZEN_MAX*1.02:errors.append('cumulative +2%')
 for k,(_,b) in round_.items():
  if k not in head or b.get('error') is not None:continue
  a=head[k][1]
  if b['verifier_cu']>a['verifier_cu']*1.05:errors.append('verifier invocation +5%')
  if b['pool_cu']-b['verifier_cu']>(a['pool_cu']-a['verifier_cu'])*1.05:errors.append('Pool own part +5%')
 return sorted(set(errors))

headfile,roundfile,out=map(Path,sys.argv[1:]);hd,h=load(headfile);rd,r=load(roundfile)
assert hd['pool_elf_sha256']=='3c530d3445d779392b0871acbe47c4f0bb86cd7d44172122f29971ea4e2b28b0'
assert set(h)==set(r)
# Threshold plants BEFORE comparing the real pair.
plants=[]
key=next(k for k,v in h.items() if v[1].get('error') is None)
for name in ['heaviest +1%','cumulative +2%','verifier invocation +5%','Pool own part +5%']:
 p=copy.deepcopy(r);x=p[key][1];a=h[key][1]
 if name=='heaviest +1%':x['transaction_cu']=int(HEAD_MAX*1.01)+1
 elif name=='cumulative +2%':x['transaction_cu']=int(FROZEN_MAX*1.02)+1
 elif name=='verifier invocation +5%':x['verifier_cu']=int(a['verifier_cu']*1.05)+1
 else:x['pool_cu']=x['verifier_cu']+int((a['pool_cu']-a['verifier_cu'])*1.05)+1
 assert name in limits(h,p),(name,limits(h,p))
 plants.append({'status':STATUS,'plant':name,'detected':True})
rows=[]
for k,(scene,b) in sorted(r.items()):
 s,a=h[k]
 for field in ['pinned_proof_sha256','summed_proof_sha256']:assert s[field]==scene[field],(k,field)
 assert a['error']==b['error'],(k,'error')
 assert a['post_state_sha256']==b['post_state_sha256'],(k,'post state')
 row=dict(status=STATUS,scenario=k[0],elf=k[1],variant=k[2],head_cu=a['transaction_cu'],round_cu=b['transaction_cu'],delta=b['transaction_cu']-a['transaction_cu'])
 for field in ['verifier_cu','pool_cu']:
  row['head_'+field]=a.get(field,'');row['round_'+field]=b.get(field,'')
 if a.get('verifier_cu') and b.get('verifier_cu'):
  row['verifier_percent']=100*(b['verifier_cu']/a['verifier_cu']-1)
  row['pool_own_percent']=100*((b['pool_cu']-b['verifier_cu'])/(a['pool_cu']-a['verifier_cu'])-1)
 else:row['verifier_percent']='';row['pool_own_percent']=''
 rows.append(row)
with out.open('w') as f:
 writer=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(rows)
errors=limits(h,r)
summary=dict(status=STATUS,head=HEAD_MAX,frozen=FROZEN_MAX,round_peak=max(x['round_cu'] for x in rows),checks=errors,plants=plants)
(out.with_suffix('.json')).write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
if errors:sys.exit(1)
