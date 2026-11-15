#!/usr/bin/env python3
"""Lane R2F, fix of round 2f (tool record, not a proof): LiteSVM specs for Stream C's two counterexamples to round 2f
(17ac974ab2e), derived by a stated change from specs that F2's generator (f2_fixtures_r2f.py) wrote from the recorded
Aspis devnet transactions. Rent as in f2_pool_replay (devnet: 2,540 lamports per byte-year, threshold 2.0).
R1 (17ac974ab2e copied the data of both verifier-registry slots before the marker creation and before their checks):
  r2f-fix-transfer-registry-oversized   transfer-settle, registry slot 0 (instruction account 7) holding 100,000 bytes
  r2f-fix-transfer-entry-oversized      transfer-settle, registry slot 1 (account 8) holding 100,000 bytes
  r2f-fix-transfer-registry-foreign     transfer-settle, slot 0 owned by the upgradeable loader, 100,000 bytes
  r2f-fix-transfer-entry-foreign        transfer-settle, slot 1 owned by the upgradeable loader, 100,000 bytes
  r2f-fix-withdrawal-registry-oversized withdrawal-settle, slot 0 holding 100,000 bytes
  r2f-fix-withdrawal-entry-oversized    withdrawal-settle, slot 1 holding 100,000 bytes
R2 (17ac974ab2e's creation boundaries copied the payer's data): the Pool's payer is a separate signer (a fee payer may
not carry data), System-owned with 40,000 bytes of data and 10 SOL; the created account is prefunded with its full
rent, so the creation is Allocate and Assign (no Transfer from the payer):
  r2f-fix-transfer-payer-data-marker-prefunded   transfer-settle, marker (account 4) prefunded
  r2f-fix-checkpoint-payer-data-prefunded        forest-checkpoint, checkpoint (account 9) prefunded
  r2f-fix-deposit0-payer-data-page-prefunded     deposit-0, page 0 (account 2) prefunded
usage: r2f_fixtures_fix.py <generated spec dir> <out dir>"""
import copy, json, os, sys
src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
SYSTEM = '11111111111111111111111111111111'
UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111'
def rent(n):
    return (128 + n) * 2540 * 2
def load(name):
    return json.load(open(os.path.join(src, name + '.spec.json')))
def account(spec, key):
    for a in spec['accounts']:
        if a['key'] == key:
            return a
    return None
def put(spec, key, lamports, owner, data_hex):
    spec['accounts'] = [a for a in spec['accounts'] if a['key'] != key] + [
        {'key': key, 'lamports': lamports, 'owner': owner, 'executable': False, 'data_hex': data_hex}]
def emit(spec, name, change):
    spec = copy.deepcopy(spec)
    spec['name'] = name
    spec['source']['constructed'] = change
    return spec
lines = []
def write(spec):
    json.dump(spec, open(os.path.join(out, spec['name'] + '.spec.json'), 'w'), indent=1, sort_keys=True)
    lines.append('%s: %s' % (spec['name'], spec['source']['constructed']))
# R1
for base, tag in (('transfer-settle', 'transfer'), ('withdrawal-settle', 'withdrawal')):
    b = load(base)
    for slot, role in ((7, 'registry'), (8, 'entry')):
        key = b['instruction']['accounts'][slot]['key']
        a = account(b, key)
        assert a is not None, (base, slot)
        variants = [('oversized', a['owner'])] + ([('foreign', UPGRADEABLE)] if tag == 'transfer' else [])
        for kind, owner in variants:
            s = emit(b, 'r2f-fix-%s-%s-%s' % (tag, role, kind),
                     '%s with instruction account %d (%s, verifier-registry slot %d) owned by %s and holding 100,000 zero bytes'
                     % (base, slot, key, slot - 7, owner))
            put(s, key, rent(100000), owner, '00' * 100000)
            write(s)
# R2
P2 = '8gn3wGpZJMRk3fCEtMgfH8gDu8Ns7qzfD6H5fQfVzVDq'  # base58 of b'r2f payer holding account data' padded to 32 bytes
for base, index, target_index, size, name in (
        ('transfer-settle', 5, 4, 208, 'r2f-fix-transfer-payer-data-marker-prefunded'),
        ('forest-checkpoint', 10, 9, 192, 'r2f-fix-checkpoint-payer-data-prefunded'),
        ('deposit-0', 8, 2, 8256, 'r2f-fix-deposit0-payer-data-page-prefunded')):
    b = load(base)
    metas = b['instruction']['accounts']
    assert metas[index]['is_signer'] and metas[index]['is_writable'], (base, index)
    target = metas[target_index]['key']
    assert account(b, target) is None, (base, target)
    s = emit(b, name, '%s with the Pool payer (instruction account %d) replaced by %s, a System-owned signer with 40,000 '
             'bytes of data and 10 SOL (the fee payer %s unchanged), and instruction account %d (%s) prefunded with its '
             'full rent (%d lamports for %d bytes), System-owned and empty' % (base, index, P2, b['payer'], target_index,
             target, rent(size), size))
    s['instruction']['accounts'][index] = {'key': P2, 'is_signer': True, 'is_writable': True}
    put(s, P2, 10_000_000_000, SYSTEM, '00' * 40000)
    put(s, target, rent(size), SYSTEM, '')
    write(s)
print('\n'.join(lines))
