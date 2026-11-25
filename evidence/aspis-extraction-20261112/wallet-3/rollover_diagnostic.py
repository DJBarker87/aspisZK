#!/usr/bin/env python3
"""Status: target not yet established. Replay retained AS8D with heap request."""
import base64,json,os,pathlib,subprocess,urllib.request
from solders.transaction import VersionedTransaction
root=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-3/local-04'
public=root/'public'
raw=next(json.loads(p.read_text()) for p in public.glob('*.json') if json.loads(p.read_text()).get('label')=='keeper-0-255')
tx=VersionedTransaction.from_bytes(bytes.fromhex(raw['wire_hex']));m=tx.message;h=m.header
opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
def rpc(method,params):
 q=urllib.request.Request(os.environ['ASPIS_LOCAL_RPC'],json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode(),{'Content-Type':'application/json'})
 return json.load(opener.open(q,timeout=30))['result']
accounts=[]
for i in m.instructions[1].accounts:
 key=m.account_keys[i]
 v=rpc('getAccountInfo',[str(key),dict(encoding='base64',commitment='finalized')])['value']
 accounts.append(dict(index=int(i),address=str(key),value=v))
def flags(i):
 return (i<h.num_required_signatures,i<h.num_required_signatures-h.num_readonly_signed_accounts if i<h.num_required_signatures else i<len(m.account_keys)-h.num_readonly_unsigned_accounts)
ixs=[]
for instruction in m.instructions:
 a=[]
 for i in instruction.accounts:
  sign,write=flags(i);a.append([str(m.account_keys[i]),sign,write])
 ixs.append(dict(program=str(m.account_keys[instruction.program_id_index]),accounts=a,data=bytes(instruction.data).hex()))
ixs.insert(0,dict(program=ixs[0]['program'],accounts=[],data=(bytes([1])+(262144).to_bytes(4,'little')).hex()))
w=root.parent
p=subprocess.Popen([str(w.parent/'wallet-2/venv/bin/python'),str(w/'src/crates/aspis-wallet/examples/local_rpc.py'),str(root/'private'),str(public)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
q=dict(op='named',label='keeper-rollover-heap-diagnostic',instructions=ixs,keys=['payer','governance'])
p.stdin.write(json.dumps(q)+'\n');p.stdin.flush();result=json.loads(p.stdout.readline());p.stdin.close();p.wait()
report=dict(status='target not yet established',original_label=raw['label'],original_sha256=raw['bytes_sha256'],public_accounts=accounts,heap_request_bytes=262144,result=result)
(public/'rollover-diagnostic.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],result=result)))
