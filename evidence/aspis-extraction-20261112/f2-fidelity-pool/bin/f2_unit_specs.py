#!/usr/bin/env python3
"""F2 (tool record, not a proof): unit specs for the five CPI read boundaries of account_write.rs (43f80fd9d67),
each boundary run on its own (f2_boundary_unit for the reference, F2Main --unit for the realisation). The callee
instructions are the ones the Pool sends through each boundary (System CreateAccount, Assign, CreateAccountWithSeed;
SPL Token InitializeAccount3, TransferChecked), with their bincode / SPL encodings written out here. The mint and
the payer are taken from the recorded Aspis deposit-0 (pre-state); the other accounts are fresh keys with stated
contents. Devnet rent (lamports = (128 + space) * 5,080).
usage: f2_unit_specs.py <Aspis receipts dir> <out dir>"""
import base64, hashlib, json, os, struct, sys

ALPH = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58(b):
    n = int.from_bytes(b, 'big'); s = ''
    while n: n, r = divmod(n, 58); s = ALPH[r] + s
    return '1' * (len(b) - len(b.lstrip(b'\0'))) + s
def unb58(s):
    n = 0
    for c in s: n = n * 58 + ALPH.index(c)
    return n.to_bytes(32, 'big')
def fresh(tag): return hashlib.sha256(b'f2-unit-' + tag.encode()).digest()
def rent(space): return (128 + space) * 5080
SYS, TOKEN = '11111111111111111111111111111111', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
cfg = json.load(open(os.path.join(src, '..', '..', 'ASPIS_devnet.json')))
POOL = cfg['programs']['pool']
dep = json.load(open(os.path.join(src, 'deposit-0-recording.json')))
pre = {a['key']: a for a in dep['pre']['accounts'] if a.get('exists')}
PAYER = dep['keys'][0]
MINT = [k for k, a in pre.items() if a['owner'] == TOKEN and a.get('space') == 82][0]
mint_data = base64.b64decode(pre[MINT]['data_base64'])
DECIMALS = mint_data[44]
def acct(key, lamports, owner, data=b''): return {'key': key, 'lamports': lamports, 'owner': owner, 'executable': False, 'data_hex': data.hex()}
def meta(key, s, w): return {'key': key, 'is_signer': s, 'is_writable': w}
def token_account(mint, owner, amount):
    return unb58(mint) + unb58(owner) + struct.pack('<Q', amount) + b'\0' * 36 + b'\x01' + b'\0' * 12 + b'\0' * 8 + b'\0' * 36
payer_acct = acct(PAYER, pre[PAYER]['lamports'], SYS)
mint_acct = acct(MINT, pre[MINT]['lamports'], TOKEN, mint_data)
T = b58(fresh('target'))
B = b58(fresh('base'))
SEED = b'f2unitseed'
TS = b58(hashlib.sha256(unb58(B) + SEED + unb58(POOL)).digest())
P2 = b58(fresh('payer-with-data'))
V, S, D, A = b58(fresh('vault')), b58(fresh('source')), b58(fresh('dest')), b58(fresh('authority'))
def create(frm, to, lamports, space, owner): return struct.pack('<IQQ', 0, lamports, space) + unb58(owner)
def assign(owner): return struct.pack('<I', 1) + unb58(owner)
def create_seed(base, seed, lamports, space, owner): return struct.pack('<I', 3) + unb58(base) + struct.pack('<Q', len(seed)) + seed + struct.pack('<QQ', lamports, space) + unb58(owner)
def transfer_checked(amount): return bytes([12]) + struct.pack('<Q', amount) + bytes([DECIMALS])
specs = []
def spec(name, boundary, accounts, caller, prog, metas, data, indices, note):
    specs.append({'name': name, 'boundary': boundary, 'program_id': POOL, 'fee_payer': b58(fresh('fee-payer')),
                  'slot': dep['clock']['slot'], 'accounts': accounts, 'caller_accounts': caller,
                  'callee': {'program': prog, 'accounts': metas, 'data_hex': data.hex()}, 'indices': indices, 'note': note})
sysc = [meta(PAYER, True, True), meta(T, True, True), meta(SYS, False, False)]
# invoke_signed_copy_v1 (checkpoint, page, marker creations)
spec('unit-signed-copy-create', 'invoke_signed_copy_v1', [payer_acct], sysc, SYS,
     [meta(PAYER, True, True), meta(T, True, True)], create(PAYER, T, rent(192), 192, POOL), [1],
     'CreateAccount of a fresh 192-byte account owned by the Pool; copy of the created account')
spec('unit-signed-copy-assign-prefunded', 'invoke_signed_copy_v1', [payer_acct, acct(T, rent(192), SYS, b'\0' * 192)], sysc, SYS,
     [meta(T, True, True)], assign(POOL), [1], 'Assign of a prefunded, allocated account; copy of it')
spec('unit-signed-copy-create-with-seed', 'invoke_signed_copy_v1', [payer_acct],
     [meta(B, True, False), meta(TS, False, True), meta(PAYER, True, True), meta(SYS, False, False)], SYS,
     [meta(PAYER, True, True), meta(TS, False, True), meta(B, True, False)], create_seed(B, SEED, rent(208), 208, POOL), [1],
     'CreateAccountWithSeed of a 208-byte account (the marker form); copy of it')
spec('unit-signed-copy-index-outside', 'invoke_signed_copy_v1', [payer_acct], sysc, SYS,
     [meta(PAYER, True, True), meta(T, True, True)], create(PAYER, T, rent(192), 192, POOL), [5],
     'the call succeeds, the index is outside the infos: the text indexes and panics')
spec('unit-signed-copy-already-in-use', 'invoke_signed_copy_v1', [payer_acct, acct(T, 1, SYS)], sysc, SYS,
     [meta(PAYER, True, True), meta(T, True, True)], create(PAYER, T, rent(192), 192, POOL), [1],
     'CreateAccount on an account holding lamports: the System program fails (AccountAlreadyInUse)')
# invoke_signed_copy_owner_and_account_v1 (initialize)
spec('unit-owner-and-account-create', 'invoke_signed_copy_owner_and_account_v1', [payer_acct], sysc, SYS,
     [meta(PAYER, True, True), meta(T, True, True)], create(PAYER, T, rent(384), 384, POOL), [0, 1],
     'CreateAccount of the master form (384 bytes); the payer owner and the created account')
spec('unit-owner-and-account-assign-data-payer', 'invoke_signed_copy_owner_and_account_v1',
     [acct(P2, 1_000_000_000, SYS, b'\x07' * 40000), acct(T, rent(768), SYS, b'\0' * 768)],
     [meta(P2, True, True), meta(T, True, True), meta(SYS, False, False)], SYS, [meta(T, True, True)], assign(POOL), [0, 1],
     'a payer holding 40,000 bytes of data and a prefunded, allocated lane-size account: Assign; the payer owner (no payer data copied)')
spec('unit-owner-and-account-create-data-payer', 'invoke_signed_copy_owner_and_account_v1',
     [acct(P2, 1_000_000_000, SYS, b'\x07' * 40000)],
     [meta(P2, True, True), meta(T, True, True), meta(SYS, False, False)], SYS,
     [meta(P2, True, True), meta(T, True, True)], create(P2, T, rent(768), 768, POOL), [0, 1],
     'CreateAccount from a payer holding data: the System transfer refuses (from must not carry data)')
# invoke_copy_v1 (initialize: the vault after InitializeAccount3)
spec('unit-copy-initialize-account3', 'invoke_copy_v1', [mint_acct, acct(V, rent(165), TOKEN, b'\0' * 165)],
     [meta(V, False, True), meta(MINT, False, False), meta(TOKEN, False, False)], TOKEN,
     [meta(V, False, True), meta(MINT, False, False)], bytes([18]) + unb58(A), [0],
     'InitializeAccount3 of a Token-owned zeroed account; copy of it')
# invoke_copy_two_v1 (deposit) and invoke_signed_copy_two_v1 (withdrawal): TransferChecked
tok = [mint_acct, acct(S, rent(165), TOKEN, token_account(MINT, A, 5000)), acct(D, rent(165), TOKEN, token_account(MINT, B, 7)),
       acct(A, 1_000_000, SYS)]
tcall = [meta(S, False, True), meta(MINT, False, False), meta(D, False, True), meta(A, True, False), meta(TOKEN, False, False)]
tmetas = [meta(S, False, True), meta(MINT, False, False), meta(D, False, True), meta(A, True, False)]
spec('unit-copy-two-transfer', 'invoke_copy_two_v1', tok, tcall, TOKEN, tmetas, transfer_checked(1000), [0, 2],
     'TransferChecked of 1,000; copies of source and destination')
spec('unit-signed-copy-two-transfer', 'invoke_signed_copy_two_v1', tok, tcall, TOKEN, tmetas, transfer_checked(1000), [0, 2],
     'the same through the signed boundary')
spec('unit-copy-two-transfer-insufficient', 'invoke_copy_two_v1', tok, tcall, TOKEN, tmetas, transfer_checked(6000), [0, 2],
     'TransferChecked of more than the source holds: the Token program fails (InsufficientFunds)')
for s in specs:
    with open(os.path.join(out, s['name'] + '.unit.json'), 'w') as f:
        json.dump(s, f, indent=1, sort_keys=True)
    print(s['name'], s['boundary'], s['indices'])
