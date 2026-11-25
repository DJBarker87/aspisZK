#!/usr/bin/env python3
"""Status: target not yet established. Independent RFC9180 decryption of actual wires.
Only expected-opening comparisons/counts are exported. Viewing/spending keys,
private salts and recovered plaintext never leave this host or enter a log.
"""
import base64,hashlib,hmac,json,pathlib,subprocess,sys
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey,X25519PublicKey
from cryptography.hazmat.primitives.serialization import Encoding,PublicFormat
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.exceptions import InvalidTag
root=pathlib.Path(sys.argv[1]);helper=sys.argv[2];public=root/'public'
private=json.loads((root/'private/notes.json').read_text());notes=private['notes']
keeper_notes=[json.loads(p.read_text()) for p in (root/'private').glob('keeper-*.json')]
notes=notes+keeper_notes
roles=['deposit','transfer-recipient','transfer-change','withdrawal-change']+['keeper-deposit']*len(keeper_notes)
sk=X25519PrivateKey.from_private_bytes(bytes.fromhex(private['view']));pk=sk.public_key().public_bytes(Encoding.Raw,PublicFormat.Raw)
# Pinned POOL_V1_FORMAT_BINDING, independently derived in WALLET-1's RFC9180 reference.
binding=bytes.fromhex('415350504f4f4c31020201030114080101020201010000000000000000000000')
kem=b'KEM'+bytes.fromhex('0020');suite=b'HPKE'+bytes.fromhex('002000010003')
info=b'aspis:pool-v1:note-envelope:hpke-base:x25519-hkdf-sha256:chacha20poly1305:v1'
def extract(salt,ikm):return hmac.new(salt or bytes(32),ikm,hashlib.sha256).digest()
def expand(prk,info,n):
    out=b'';prev=b''
    for i in range(1,(n+31)//32+1):prev=hmac.new(prk,prev+info+bytes([i]),hashlib.sha256).digest();out+=prev
    return out[:n]
def lex(salt,label,ikm,s):return extract(salt,b'HPKE-v1'+s+label+ikm)
def lexpand(prk,label,info,n,s):return expand(prk,n.to_bytes(2,'big')+b'HPKE-v1'+s+label+info,n)
def decrypt(payload,aad):
    assert len(payload)==144 and payload[:16]==b'ASNE'+bytes([1,0,0,32,0,1,0,3,0,96,0,0])
    enc=payload[16:48];dh=sk.exchange(X25519PublicKey.from_public_bytes(enc))
    shared=lexpand(lex(b'',b'eae_prk',dh,kem),b'shared_secret',enc+pk,32,kem)
    context=b'\0'+lex(b'',b'psk_id_hash',b'',suite)+lex(b'',b'info_hash',info,suite)
    secret=lex(shared,b'secret',b'',suite)
    key=lexpand(secret,b'key',context,32,suite);nonce=lexpand(secret,b'base_nonce',context,12,suite)
    return ChaCha20Poly1305(key).decrypt(nonce,payload[48:],aad)
def commitment(note):
    q=dict(owner=note['owner'],salt=note['salt'],value=note['value'],asset=77)
    r=subprocess.run([helper],input=json.dumps(q)+'\n',text=True,capture_output=True,check=True)
    return bytes.fromhex(json.loads(r.stdout)['commitment'])
cms=[commitment(n) for n in notes]
records=[];proofs={};payloads=[]
UPLOAD='9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5'
for path in public.glob('*.json'):
    r=json.loads(path.read_text())
    if not isinstance(r,dict) or 'wire_hex' not in r:continue
    tx=VersionedTransaction.from_bytes(bytes.fromhex(r['wire_hex']));receipt=path.with_suffix('.finalized.json')
    final=json.loads(receipt.read_text())['transaction'] if receipt.exists() else None
    loaded=final['meta'].get('loadedAddresses',{}) if final else {}
    keys=list(tx.message.account_keys)+[Pubkey.from_string(p) for p in loaded.get('writable',[])]+[Pubkey.from_string(p) for p in loaded.get('readonly',[])]
    if final and final['meta']['err'] is None:
        for i in tx.message.instructions:
            data=bytes(i.data)
            if str(keys[i.program_id_index])==UPLOAD and data[:2]==bytes([1,32]):
                target=str(keys[i.accounts[0]]);offset=int.from_bytes(data[34:38],'little');body=data[38:]
                previous=proofs.setdefault(target,{}).setdefault(offset,body);assert previous==body
    records.append((r,tx,final))
assembled={}
for target,chunks in proofs.items():
    body=b''
    for offset,chunk in sorted(chunks.items()):assert offset==len(body);body+=chunk
    assert len(body)==56503 and body[:4]==b'ASJA'
    assembled[target]=body
for r,tx,final in records:
    for index,i in enumerate(tx.message.instructions):
        data=bytes(i.data)
        if data.startswith(b'AS8D') and final and final['meta']['err'] is None:
            candidates=[j for j,n in enumerate(notes) if data[8:40].hex()==n['owner'] and data[48:80].hex()==n['salt']]
            assert len(candidates)==1
            j=candidates[0];assert int.from_bytes(data[40:44],'little')==notes[j]['value']
            position=0 if j==0 else notes[j]['index']*2
            master=Pubkey.from_string(json.loads((public/'setup-identities.json').read_text())['master'])
            payloads.append((data[80:],bytes(master),position,cms[j],j))
        if data.startswith(b'ASC8'):
            assert len(data)==496 and index+1==len(tx.message.instructions)-1
            assert data[4]==1 and data[7]==1 and data[12:16]==bytes(4)
            assert int.from_bytes(data[8:10],'little')==index and int.from_bytes(data[10:12],'little')==index+1
            request=bytes(tx.message.instructions[index+1].data)
            assert request.startswith(b'ASQ8') and hashlib.sha256(request[:320]).digest()==data[112:144]
            target=str(Pubkey.from_bytes(data[80:112]));body=assembled[target]
            pair_index=int.from_bytes(body[8:16],'little')-1;assert pair_index>=0
            if data[6]==3:
                assert data[144:176]==cms[1] and data[176:208]==cms[2]
                payloads.extend([(data[208:352],data[16:48],pair_index*2,cms[1],1),(data[352:496],data[16:48],pair_index*2+1,cms[2],2)])
            else:
                assert data[6]==2 and data[176:208]==cms[3]
                payloads.append((data[352:496],data[16:48],pair_index*2,cms[3],3))
            if final and final['meta']['err'] is None and final['meta'].get('returnData'):
                ret=final['meta']['returnData'];raw=base64.b64decode(ret['data'][0])
                assert ret['programId']=='4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1' and raw[:4]==b'ASR8' and raw[104:]==body[:688]
checks=[]
for payload,pool,index,cm,note_index in payloads:
    aad=b'ASNC'+bytes([1,1,0,0])+binding+pool+bytes([5])*32+index.to_bytes(8,'little')+cm
    assert len(aad)==144
    # First prove this reference rejects a real ciphertext with a corrupted tag.
    bad=payload[:-1]+bytes([payload[-1]^1])
    try:decrypt(bad,aad)
    except InvalidTag:pass
    else:raise SystemExit('HPKE tag plant did not FIRE')
    wrong=bytearray(aad);wrong[104]^=1
    try:decrypt(payload,bytes(wrong))
    except InvalidTag:pass
    else:raise SystemExit('HPKE position plant did not FIRE')
    clear=decrypt(payload,aad);n=notes[note_index]
    expected=b'ASPN'+bytes([1,1,0,0])+bytes.fromhex(n['owner'])+n['value'].to_bytes(4,'little')+(77).to_bytes(4,'little')+bytes.fromhex(n['salt'])
    assert clear==expected
    checks.append(dict(role=roles[note_index],tag_plant='FIRE',position_plant='FIRE',real='PASS'))
assert len(payloads)>=6 and {r['role'] for r in checks}>={'deposit','transfer-recipient','transfer-change','withdrawal-change','keeper-deposit'}
report=dict(status='target not yet established',scheme='independent RFC9180 X25519/HKDF-SHA256/ChaCha20-Poly1305 reference',payloads=len(checks),checks=checks,proof_accounts_reconstructed=len(assembled),private_values_exported=False)
(public/'payload-audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
