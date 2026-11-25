#!/usr/bin/env python3
"""Status: target not yet established. Verify actual immutable loader-v3 bytes locally."""
import base64,hashlib,ipaddress,json,os,pathlib,time,urllib.parse,urllib.request,sys
from solders.pubkey import Pubkey
url=os.environ['ASPIS_LOCAL_RPC'];u=urllib.parse.urlsplit(url)
assert u.scheme=='http' and ipaddress.ip_address(u.hostname).is_loopback and not u.username and not u.password
opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
loader=Pubkey.from_string('BPFLoaderUpgradeab1e11111111111111111111111')
programs=[
('verifier','8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC','ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9'),
('pool','4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1','ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e'),
('upload','9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5','9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874'),
('registry','9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q','7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab'),
('ancillary-noop','noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV','79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9')]
def account(key):
    request=urllib.request.Request(url,json.dumps(dict(jsonrpc='2.0',id=1,method='getAccountInfo',params=[str(key),dict(encoding='base64',commitment='finalized')])).encode(),{'Content-Type':'application/json'})
    with opener.open(request,timeout=15) as response:r=json.load(response)
    value=r['result']['value'];assert value is not None
    return value,base64.b64decode(value['data'][0],validate=True)
def check(pmeta,pbytes,dmeta,dbytes,data_key,expected):
    assert pmeta['owner']==str(loader) and pmeta['executable']
    assert pbytes==bytes([2,0,0,0])+bytes(data_key)
    assert dmeta['owner']==str(loader) and not dmeta['executable']
    assert dbytes[:4]==bytes([3,0,0,0]) and dbytes[12]==0 and len(dbytes)>45
    assert hashlib.sha256(dbytes[45:]).hexdigest()==expected
results=[]
for name,key,expected in programs:
    key=Pubkey.from_string(key);data_key=Pubkey.find_program_address([bytes(key)],loader)[0]
    for attempt in range(30):
        try:pmeta,pbytes=account(key);dmeta,dbytes=account(data_key);break
        except Exception:
            if attempt==29:raise SystemExit('local loaded-program audit unavailable')
            time.sleep(1)
    mutant=dbytes[:-1]+bytes([dbytes[-1]^1])
    try:check(pmeta,pbytes,dmeta,mutant,data_key,expected)
    except AssertionError:plant='FIRE'
    else:raise SystemExit('ELF mutation was not detected')
    check(pmeta,pbytes,dmeta,dbytes,data_key,expected)
    results.append(dict(program=name,address=str(key),programdata=str(data_key),elf_sha256=expected,elf_bytes=len(dbytes)-45,immutable=True,plant=plant,real='PASS'))
report=dict(status='target not yet established',programs=results)
pathlib.Path(sys.argv[1]).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
