# Status: target not yet established.
import os,json,time,base64,pathlib,urllib.request,hashlib
from solders.transaction import VersionedTransaction
W=pathlib.Path.home()/'project-offloads/future-version-20261111'
D=W/'poolcu-1'
def rpc(method,params):
    req=urllib.request.Request(os.environ['ASPIS_LOCAL_RPC'],json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode(),{'Content-Type':'application/json'})
    with urllib.request.urlopen(req,timeout=60) as r: v=json.load(r)
    if 'error' in v: raise RuntimeError(v['error'])
    return v['result']
for _ in range(120):
    try:
        if rpc('getHealth',[])=='ok':break
    except Exception:pass
    time.sleep(1)
else:raise RuntimeError('validator not ready')
f=W/'wallet-4/local-01/public/4KJqr5wJafYZ9NH3GgGbssYc8SxhNVX4VGfBwvTcowoEjMaKXq1Awt8Uxin5UEx76qzvkH955r8bm8eFMLBjbbUu.json'
wire=bytes.fromhex(json.loads(f.read_text())['wire_hex'])
assert hashlib.sha256(wire).hexdigest()=='f2daf11be87e1948b27049795abb5d077a92c6677d6766fdd76a736e8774b60f'
v=rpc('simulateTransaction',[base64.b64encode(wire).decode(),dict(encoding='base64',sigVerify=False,replaceRecentBlockhash=True,commitment='confirmed')])
(D/'baseline/simulation.json').write_text(json.dumps(dict(status='target not yet established',**v),indent=2))
ids=json.loads((W/'wallet-4/local-01/public/setup-identities.json').read_text())
t=VersionedTransaction.from_bytes(wire)
keys=list(map(str,t.message.account_keys))
a=rpc('getMultipleAccounts',[keys,dict(encoding='base64',commitment='confirmed')])
(D/'baseline/accounts.json').write_text(json.dumps(dict(status='target not yet established',keys=keys,**a),indent=2))
print('baseline',v['value']['err'],v['value'].get('unitsConsumed'))
for k,ac in zip(keys,a['value']):
    if ac:
        data=base64.b64decode(ac['data'][0])
        if data[:4]==b'ASL8': print('lane',data[5],int.from_bytes(data[88:96],'little'))
