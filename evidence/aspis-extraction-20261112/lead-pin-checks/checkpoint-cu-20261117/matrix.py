#!/usr/bin/env python3
"""Status: target not yet established. Controlled account-image diagnostics, pinned ELF, no program build."""
import base64,hashlib,json,os,pathlib,struct,subprocess,time,urllib.request
from solders.pubkey import Pubkey
from solders.instruction import Instruction,AccountMeta
from solders.message import Message
from solders.transaction import Transaction,VersionedTransaction
from solders.hash import Hash
W=pathlib.Path.home()/'project-offloads/future-version-20261111'; D=W/'poolcu-1'
url=os.environ['ASPIS_LOCAL_RPC']
def rpc(m,p):
 r=urllib.request.Request(url,json.dumps(dict(jsonrpc='2.0',id=1,method=m,params=p)).encode(),{'Content-Type':'application/json'})
 with urllib.request.urlopen(r,timeout=15) as f:v=json.load(f)
 if 'error' in v:raise RuntimeError(str(v['error']))
 return v['result']
a=json.loads((D/'baseline/accounts.json').read_text()); ac=dict(zip(a['keys'],a['value']))
ids=json.loads((W/'wallet-4/local-01/public/setup-identities.json').read_text()); master=ids['master']; lanes=ids['lanes']; payer=ids['keys']['payer']
program='4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1'
assert hashlib.sha256((W/'wallet-4/artifacts/pool.so').read_bytes()).hexdigest()=='ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e'
roots=[struct.pack('<8I',*r) for r in json.loads((D/'empty-roots.json').read_text())['roots']]
oldwire=bytes.fromhex(json.loads((W/'wallet-4/local-01/public/4KJqr5wJafYZ9NH3GgGbssYc8SxhNVX4VGfBwvTcowoEjMaKXq1Awt8Uxin5UEx76qzvkH955r8bm8eFMLBjbbUu.json').read_text())['wire_hex']); old=VersionedTransaction.from_bytes(oldwire)
ixs=[]
for i in old.message.instructions:
 ixs.append(Instruction(old.message.account_keys[i.program_id_index],bytes(i.data),[AccountMeta(old.message.account_keys[n],old.message.is_signer(n),n<3) for n in i.accounts]))
# Original compiled message privileges are taken from the header, not inferred.
def original_ix(i):
 h=old.message.header; keys=old.message.account_keys; total=len(keys)
 def writable(n):return n<h.num_required_signatures-h.num_readonly_signed_accounts if n<h.num_required_signatures else n<total-h.num_readonly_unsigned_accounts
 return Instruction(keys[i.program_id_index],bytes(i.data),[AccountMeta(keys[n],old.message.is_signer(n),writable(n)) for n in i.accounts])
ixs=[original_ix(i) for i in old.message.instructions]
results=[]
cases=[('occupied-'+str(n),n,'unit',False,0) for n in range(9)]
cases += [('retained',3,'retained',True,0),('one-257',1,'long',False,0),('two-257',2,'long',False,0),('unchanged-two',2,'unit',True,0),('extra-account',1,'unit',False,1),('missing-account',1,'unit',False,-1)]
for name,n,shape,history,extra in cases:
 run=D/'matrix'/name; genesis=run/'genesis'; genesis.mkdir(parents=True)
 images={k:dict(ac[k]) for k in [payer,master]+lanes}
 md=bytearray(base64.b64decode(images[master]['data'][0]));md[320:384]=bytes(64)
 # Keep sequence 1 / has_checkpoint true. One changed lane remains in unchanged-two.
 if history and name=='unchanged-two':md[320:328]=struct.pack('<Q',1)
 if shape=='retained':md=bytearray(base64.b64decode(ac[master]['data'][0]))
 images[master]['data']=[base64.b64encode(md).decode(),'base64']
 for j,k in enumerate(lanes):
  d=bytearray(base64.b64decode(ac[k]['data'][0])); unit=base64.b64decode(ac[lanes[6]]['data'][0]);long=base64.b64decode(ac[lanes[7]]['data'][0])
  if shape!='retained':
   if j<n:d[80:]=(long if shape=='long' else unit)[80:]
   else:d[88:96]=bytes(8);d[96:128]=roots[20];d[128:768]=b''.join(roots[:20])
  images[k]['data']=[base64.b64encode(d).decode(),'base64']
 for k,v in images.items():(genesis/(k+'.json')).write_text(json.dumps(dict(pubkey=k,account=v)))
 cmd=['solana-test-validator','--quiet','--ledger',str(run/'ledger'),'--bind-address','127.0.0.1','--rpc-port','19899','--faucet-port','19901','--gossip-port','19902','--dynamic-port-range','19910-19950','--ticks-per-slot','8','--limit-ledger-size','50000','--account-dir',str(genesis),'--bpf-program',program,str(W/'wallet-4/artifacts/pool.so')]
 with open(run/'validator.log','w') as log:
  proc=subprocess.Popen(cmd,stdout=log,stderr=log)
  try:
   for _ in range(60):
    if proc.poll() is not None:raise RuntimeError('validator exited '+str(proc.returncode))
    try:
     if rpc('getHealth',[])=='ok':break
    except Exception:pass
    time.sleep(1)
   else:raise RuntimeError('health timeout')
   use=ixs[:]
   if extra:
    v=use[1];metas=list(v.accounts)
    if extra>0:metas.append(AccountMeta(Pubkey.from_string('SysvarC1ock11111111111111111111111111111111'),False,False))
    else:metas.pop()
    use[1]=Instruction(v.program_id,v.data,metas)
   tx=Transaction.new_unsigned(Message.new_with_blockhash(use,Pubkey.from_string(payer),Hash.default()))
   sim=rpc('simulateTransaction',[base64.b64encode(bytes(tx)).decode(),dict(encoding='base64',replaceRecentBlockhash=True,sigVerify=False,commitment='confirmed')])
   result=dict(status='target not yet established',case=name,occupied=n,shape=shape,history=history,extra=extra,**sim)
   (run/'simulation.json').write_text(json.dumps(result,indent=2));results.append(result)
   (D/'matrix-results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2))
   print(name,sim['value']['err'],sim['value'].get('unitsConsumed'),flush=True)
  finally:
   proc.terminate()
   try:proc.wait(timeout=20)
   except subprocess.TimeoutExpired:proc.kill();proc.wait()
