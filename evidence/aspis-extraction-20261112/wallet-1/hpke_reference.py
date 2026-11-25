#!/usr/bin/env python3
"""Status: target not yet established.
Independent RFC9180 key schedule + cryptography X25519/AEAD reference.
Old published fixture is an input, never read bytes produced by the new wallet.
New AAD comes from the pin's format.rs registry/entry version constants.
"""
from pathlib import Path
import hashlib, hmac, json
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
ROOT=Path(__file__).resolve().parents[3]
original=(ROOT/'crates/aspis-pool-wallet-v1/src/lib.rs').read_text()
import re
# Read the pre-existing known-answer inputs, not new-wallet output.
vectors=re.findall(r'concat!\((.*?)\)',original,re.S)
def hex_concat(s): return ''.join(re.findall(r'"([0-9a-f]+)"',s))
old_aad=bytes.fromhex(hex_concat(vectors[0]))
old_payload=bytes.fromhex(hex_concat(vectors[1]))
kem_suite=b'KEM'+bytes.fromhex('0020')
suite=b'HPKE'+bytes.fromhex('002000010003')
def extract(salt,ikm): return hmac.new(salt or bytes(32),ikm,hashlib.sha256).digest()
def expand(prk,info,length):
    out=b''; previous=b''
    for i in range(1,(length+31)//32+1):
        previous=hmac.new(prk,previous+info+bytes([i]),hashlib.sha256).digest(); out+=previous
    return out[:length]
def lex(salt,label,ikm,s): return extract(salt,b'HPKE-v1'+s+label+ikm)
def lexpand(prk,label,info,length,s): return expand(prk,length.to_bytes(2,'big')+b'HPKE-v1'+s+label+info,length)
sk_bytes=lexpand(lex(b'',b'dkp_prk',bytes([0x42])*32,kem_suite),b'sk',b'',32,kem_suite)
sk=X25519PrivateKey.from_private_bytes(sk_bytes)
pk=sk.public_key().public_bytes(Encoding.Raw,PublicFormat.Raw)
assert pk.hex()=='ae3bf1cd87c2d2ed25af4a1a239eed04a990f00e7403e4c8065927de010fd17a'
enc=old_payload[16:48]
dh=sk.exchange(X25519PublicKey.from_public_bytes(enc))
shared=lexpand(lex(b'',b'eae_prk',dh,kem_suite),b'shared_secret',enc+pk,32,kem_suite)
info=b'aspis:pool-v1:note-envelope:hpke-base:x25519-hkdf-sha256:chacha20poly1305:v1'
context=b'\0'+lex(b'',b'psk_id_hash',b'',suite)+lex(b'',b'info_hash',info,suite)
secret=lex(shared,b'secret',b'',suite)
key=lexpand(secret,b'key',context,32,suite)
nonce=lexpand(secret,b'base_nonce',context,12,suite)
plaintext=ChaCha20Poly1305(key).decrypt(nonce,old_payload[48:],old_aad)
assert plaintext[:8]==bytes.fromhex('4153504e01010000')
assert int.from_bytes(plaintext[40:44],'little')==77
assert int.from_bytes(plaintext[44:48],'little')==9
assert plaintext[48:]==b''.join((300+17*i).to_bytes(4,'little') for i in range(8))
assert ChaCha20Poly1305(key).encrypt(nonce,plaintext,old_aad)==old_payload[48:]
# format.rs: registry and entry version are now 2, not the legacy vector's 1.
format_source=(ROOT/'crates/aspis-statement/src/pool_v1/verifier_registry.rs').read_text()
assert 'pub const POOL_V1_VERIFIER_REGISTRY_VERSION: u8 = 2;' in format_source
assert 'pub const POOL_V1_VERIFIER_ENTRY_VERSION: u8 = 2;' in format_source
new_aad=bytearray(old_aad)
# ASNC header 8 + binding offsets 17 (registry) and 18 (entry).
assert new_aad[25:27]==b'\1\1'
new_aad[25:27]=b'\2\2'
new_payload=old_payload[:48]+ChaCha20Poly1305(key).encrypt(nonce,plaintext,bytes(new_aad))
print(json.dumps(dict(status='target not yet established',old_fixture='independently verified',
    aad=bytes(new_aad).hex(),payload=new_payload.hex()),indent=2))
