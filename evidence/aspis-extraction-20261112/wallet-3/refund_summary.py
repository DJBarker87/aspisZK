#!/usr/bin/env python3
"""Status: target not yet established. Summarize finalized public zero balances."""
import json,pathlib
w=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-3'
r=w/'local-10/public';payer=json.loads((r/'result.json').read_text())['refund_destination']
transactions=[]
for path in r.glob('*.finalized.json'):
 v=json.loads(path.read_text())['transaction'];raw=json.loads(path.with_name(path.name.replace('.finalized.json','.json')).read_text())
 if v['meta']['err'] is not None:continue
 keys=v['transaction']['message']['accountKeys']+v['meta'].get('loadedAddresses',{}).get('writable',[])+v['meta'].get('loadedAddresses',{}).get('readonly',[])
 transactions.append((raw,v,keys))
def zeroed(address):
 out=[]
 for raw,v,keys in transactions:
  if address not in keys:continue
  i=keys.index(address)
  if v['meta']['preBalances'][i]>0 and v['meta']['postBalances'][i]==0:
   out.append(dict(signature=raw['signature'],bytes_sha256=raw['bytes_sha256'],slot=v['slot'],before=v['meta']['preBalances'][i],after=0))
 return out
rows=[]
for path in r.glob('recovery-*.json'):
 p=json.loads(path.read_text())[0];base=p['accounts'][0][0];proof=p['accounts'][1][0]
 closes=zeroed(proof);refunds=zeroed(base)
 if closes:
  assert len(closes)==len(refunds)==1
  rows.append(dict(base=base,proof=proof,proof_close=closes[0],base_refund=refunds[0],refund_destination=payer))
 else:
  assert not refunds
  rows.append(dict(base=base,proof=proof,status='unfunded: allowance failed before funding; resume guard checked both zero'))
assert len([x for x in rows if 'proof_close' in x])==3
v=dict(status='target not yet established',refund_destination=payer,selected_accounts=rows,keys_retained=True,cleanup_performed=False)
(r/'refund-summary.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps(v,indent=2))
