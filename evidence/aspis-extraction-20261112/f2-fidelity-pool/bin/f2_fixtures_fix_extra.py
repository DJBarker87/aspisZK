#!/usr/bin/env python3
"""F2 (tool record, not a proof): cases Stream C named in its review of the round 2f fix (sc-r2ffixreview-20261115)
that lane R2F's r2f_fixtures_fix.py does not already build, derived by a stated change from the specs F2's generator
(f2_fixtures_r2f.py) wrote from the recorded Aspis devnet transactions. Rent as in f2_pool_replay (devnet).
R2 for initialize (the Pool's payer, instruction account 12, replaced by a separate System-owned signer holding
40,000 bytes of data and 10 SOL; the fee payer unchanged):
  f2-fix-init-payer-data-all-prefunded     master, the eight lanes and the vault prefunded with their full rent,
                                           System-owned and empty (every creation is Allocate and Assign)
  f2-fix-init-payer-data-master-prefunded  only the master prefunded; the lanes are then created from the payer
VerifierEntryInactive (the registry entry, instruction account 8, with its status byte, offset 5 in both entry
formats, changed from Active = 1):
  f2-fix-transfer-entry-paused   transfer-settle, status 2 (Paused)
  f2-fix-transfer-entry-pending  transfer-settle, status 0 (Pending)
  f2-fix-withdrawal-entry-paused withdrawal-settle, status 2
usage: f2_fixtures_fix_extra.py <generated spec dir> <out dir>"""
import copy, json, os, sys
src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
SYSTEM = '11111111111111111111111111111111'
P2 = '8gn3wGpZJMRk3fCEtMgfH8gDu8Ns7qzfD6H5fQfVzVDq'  # lane R2F's data-carrying payer key, reused
def rent(n): return (128 + n) * 2540 * 2
def load(name): return json.load(open(os.path.join(src, name + '.spec.json')))
def account(spec, key): return next((a for a in spec['accounts'] if a['key'] == key), None)
def put(spec, key, lamports, owner, data_hex):
    spec['accounts'] = [a for a in spec['accounts'] if a['key'] != key] + [
        {'key': key, 'lamports': lamports, 'owner': owner, 'executable': False, 'data_hex': data_hex}]
lines = []
def write(spec, name, change):
    spec = copy.deepcopy(spec); spec['name'] = name; spec['source']['constructed'] = change
    json.dump(spec, open(os.path.join(out, name + '.spec.json'), 'w'), indent=1, sort_keys=True)
    lines.append(f'{name}: {change}')
# R2, initialize
b = load('pool-initialize')
metas = b['instruction']['accounts']
assert metas[12]['is_signer'] and metas[12]['is_writable']
sizes = [(0, 384)] + [(i, 768) for i in range(1, 9)] + [(10, 165)]
for name, prefunded in (('f2-fix-init-payer-data-all-prefunded', sizes), ('f2-fix-init-payer-data-master-prefunded', sizes[:1])):
    s = copy.deepcopy(b)
    s['instruction']['accounts'][12] = {'key': P2, 'is_signer': True, 'is_writable': True}
    put(s, P2, 10_000_000_000, SYSTEM, '00' * 40000)
    for i, n in prefunded:
        k = metas[i]['key']
        assert account(b, k) is None, (name, k)
        put(s, k, rent(n), SYSTEM, '')
    write(s, name, 'pool-initialize with the Pool payer (account 12) replaced by %s (System-owned, 40,000 bytes of data, '
          '10 SOL; the fee payer %s unchanged) and accounts %s prefunded with their full rent, System-owned and empty'
          % (P2, b['payer'], [i for i, _ in prefunded]))
# VerifierEntryInactive
for base, tag, status in (('transfer-settle', 'transfer', 2), ('transfer-settle', 'transfer', 0), ('withdrawal-settle', 'withdrawal', 2)):
    b = load(base)
    key = b['instruction']['accounts'][8]['key']
    a = account(b, key)
    d = bytearray(bytes.fromhex(a['data_hex']))
    assert d[5] == 1, (base, d[5])
    d[5] = status
    s = copy.deepcopy(b)
    put(s, key, a['lamports'], a['owner'], d.hex())
    write(s, 'f2-fix-%s-entry-%s' % (tag, {2: 'paused', 0: 'pending'}[status]),
          '%s with the registry entry (account 8, %s) status byte (offset 5) set to %d' % (base, key, status))
print('\n'.join(lines))
