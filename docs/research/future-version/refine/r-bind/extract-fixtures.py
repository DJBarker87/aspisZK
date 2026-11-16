#!/usr/bin/env python3
"""Extract deployed semantic public bytes independently of the Lean Wire encoder.

Inputs are immutable Git blobs inventoried in round one. All offsets below
are from pinned Rust codecs, not transaction instruction/public-byte equality.
"""
import base64, hashlib, json, pathlib, struct, subprocess
HERE=pathlib.Path(__file__).resolve().parent
C=json.loads((HERE/'accepted-run-candidates.json').read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
def load(kind, suffix):
    r=next(r for r in C if r['path'].endswith(kind+'-'+suffix+'.json'))
    b=subprocess.check_output(['git','cat-file','blob',r['git_blob']])
    assert sha(b)==r['sha256']
    return json.loads(b),{k:r[k] for k in ['path','git_blob','sha256']}
def b58(b):
    alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    n=int.from_bytes(b,'big');s=''
    while n: n,r=divmod(n,58);s=alphabet[r]+s
    return '1'*(len(b)-len(b.lstrip(b'\0')))+s
def fields(b):
    assert len(b)%4==0
    xs=list(struct.unpack('<'+'I'*(len(b)//4),b));assert all(x<2147483647 for x in xs)
    return xs
out=[]
for kind in ['transfer','withdrawal']:
    plan,pp=load(kind,'proof-plan');record,rp=load(kind,'settle-recording');settle,sp=load(kind,'settle')
    assert settle['finalized'] and settle['error'] is None
    assert record['signature']==settle['signature']
    request=bytes.fromhex(plan['settle']['data'])
    assert request==bytes.fromhex(record['instructions'][0]['data_hex'])
    payment=request[104:320];assert len(payment)==216
    assert payment[:8]==(b'ASCP\x01\x01\x01\x00' if kind=='transfer' else b'ASWP\x01\x02\x01\x00')
    pool=payment[8:40];domain=payment[40:72]
    assert b58(pool)=='8Vst5yiuUKaBBDMSYxLyXdWGw9bYkD5pHKS7ZjVtZTGN'
    assert domain==bytes([5])*32
    pre={a['key']:base64.b64decode(a['data_base64']) for a in record['pre']['accounts'] if a['exists']}
    post={a['key']:base64.b64decode(a['data_base64']) for a in record['post']['accounts'] if a['exists']}
    lane_key=plan['settle']['accounts'][2][0];proof_key=plan['proof_account']
    lane=pre[lane_key];tree=lane[80:768];after=pre[proof_key][:688]
    assert lane[:4]==b'ASL8' and lane[40:72]==pool and tree[:4]==b'ASPT'
    assert after[:8]==b'ASJA\x01\x01\x01\x01'
    old_index=tree[8:16];frontier=tree[48:688]
    nextroot=after[16:48];nextfrontier=after[48:688]
    assert int.from_bytes(after[8:16],'little')==int.from_bytes(old_index,'little')+1
    assert post[lane_key][88:768]==after[8:688]
    checkpoint=pre[plan['settle']['accounts'][1][0]]
    assert checkpoint[8:40]==pool and checkpoint[40:72]==domain
    assert checkpoint[72:80]==payment[72:80] and checkpoint[80:112]==payment[80:112]
    anchor=payment[80:112];nullifier=payment[112:144];asset=payment[144:148];change=payment[184:216]
    for b in [anchor,nullifier,asset,change,frontier,nextroot,nextfrontier]: fields(b)
    if kind=='transfer':
        recipient=payment[152:184];fields(recipient)
        prefix=b'\x00'+anchor+nullifier+asset+b'\x01'+recipient+change+b'\x00'
        destination=None;amount=None
    else:
        amount=payment[148:152];fields(amount);destination=payment[152:184]
        assert b58(destination)=='DS6q8m2HspbTzagTA4KMbzsQMBpU13Aarjf2WYLpgVM9'
        prefix=b'\x01'+anchor+nullifier+asset+b'\x00'+change+b'\x01'+amount
    public=prefix+old_index+frontier+nextroot+nextfrontier+pool+domain
    public+=b'\x00' if destination is None else b'\x01'+destination
    assert len(public)==(1520 if kind=='transfer' else 1524)
    fixture=dict(kind=kind,inputs=[pp,rp,sp],signature=record['signature'],slot=settle['slot'],
        request_sha256=sha(request),lane_key=lane_key,lane_pre_sha256=sha(lane),proof_key=proof_key,
        proof_pre_sha256=sha(pre[proof_key]),checkpoint_sha256=sha(checkpoint),
        public_bytes_hex=public.hex(),public_bytes_sha256=sha(public),length=len(public),
        next_pair_index=int.from_bytes(old_index,'little'),anchor=fields(anchor),nullifier=fields(nullifier),
        asset=fields(asset)[0],change=fields(change),
        recipient=fields(recipient) if kind=='transfer' else None,
        amount=fields(amount)[0] if amount is not None else None,
        snapshot_frontier=[fields(frontier[i:i+32]) for i in range(0,640,32)],
        next_root=fields(nextroot),next_frontier=[fields(nextfrontier[i:i+32]) for i in range(0,640,32)],
        pool=list(pool),deployment_domain=list(domain),destination=list(destination) if destination else None,
        offsets=dict(payment_in_request=[104,320],pool_in_payment=[8,40],domain_in_payment=[40,72],
          anchor_in_payment=[80,112],nullifier_in_payment=[112,144],asset_in_payment=[144,148],
          amount_in_payment=[148,152],recipient_or_destination_in_payment=[152,184],change_in_payment=[184,216],
          tree_in_lane=[80,768],index_in_tree=[8,16],frontier_in_tree=[48,688],
          afterstate_in_recorded_proof_account=[0,688],next_root_in_afterstate=[16,48],next_frontier_in_afterstate=[48,688]),
        scope='Offline extraction from recorded freeze snapshots, checked against finalized post-lane state. No emitted serializer execution or arbitrary-input refinement is claimed.')
    (HERE/(kind+'-public-bytes.json')).write_text(json.dumps(list(public),indent=2)+'\n')
    out.append(fixture)
(HERE/'extracted-fixtures.json').write_text(json.dumps(out,indent=2)+'\n')
for f in out:print(f['kind'],f['length'],f['public_bytes_sha256'])
