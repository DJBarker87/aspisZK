#!/usr/bin/env python3
"""F2 (tool record, not a proof): fixture specs for the Pool fidelity run, generated from the recorded devnet
transactions (PIN2_TRANSACTIONS.json, the file the round gate's replays read) and, for the constructed cases,
from a recorded transaction by a stated change. A spec is the input of f2_pool_replay (which then writes the
Lean fixture from the runtime's own view of the accounts).
usage: f2_fixtures.py <PIN2_TRANSACTIONS.json> <out dir>
Recorded (one Pool instruction each): pool-initialize, deposit-0, deposit-1, forest-checkpoint.
Constructed from pool-initialize:
  pool-initialize-short-data      instruction data cut to 3 bytes (rejected before dispatch)
  pool-initialize-precreated      master and the eight lanes already Pool-owned, zeroed, exact length, holding the
                                  recorded post-state lamports; the vault already the recorded initialized vault
                                  (no account is created, so the handler makes no cross-program call)
  pool-initialize-precreated-master-short   as precreated, master data 383 bytes (malformed account length)
  pool-initialize-precreated-lane3-short    as precreated, lane 3 data 767 bytes (malformed account length)
"""
import base64, json, os, sys
src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
d = json.load(open(src))
POOL = d['programs']['pool']
tx = {t['name']: t for t in d['transactions']}
def base_spec(name, t):
    ix = t['instructions'][0]
    assert ix['program'] == POOL and len(t['instructions']) == 1, name
    accts = []
    for a in t['pre']['accounts']:
        if not a.get('exists') or a.get('executable'):
            continue
        accts.append({'key': a['key'], 'lamports': a['lamports'], 'owner': a['owner'], 'executable': False,
                      'data_hex': base64.b64decode(a['data_base64']).hex()})
    return {'name': name, 'source': {'recorded': t['name'], 'signature': t['signature'], 'slot': t['clock']['slot']},
            'pool_program': POOL, 'payer': t['keys'][0], 'slot': t['clock']['slot'],
            'instruction': {'accounts': ix['accounts'], 'data_hex': ix['data_hex']}, 'accounts': accts}
def post_of(t, key):
    for a in t['post']['accounts']:
        if a['key'] == key: return a
    raise KeyError(key)
def put(spec, key, lamports, owner, data_hex):
    spec['accounts'] = [a for a in spec['accounts'] if a['key'] != key] + [
        {'key': key, 'lamports': lamports, 'owner': owner, 'executable': False, 'data_hex': data_hex}]
specs = []
for n in ['pool-initialize', 'deposit-0', 'deposit-1', 'forest-checkpoint']:
    specs.append(base_spec(n, tx[n]))
t = tx['pool-initialize']
s = base_spec('pool-initialize-short-data', t)
s['instruction']['data_hex'] = s['instruction']['data_hex'][:6]
s['change'] = 'instruction data cut to its first 3 bytes'
specs.append(s)
ixa = [m['key'] for m in t['instructions'][0]['accounts']]
master, lanes, vault = ixa[0], ixa[1:9], ixa[10]
def precreated(name, short=None):
    s = base_spec(name, t)
    for k in [master] + lanes:
        p = post_of(t, k)
        n = len(base64.b64decode(p['data_base64']))
        if k == short: n -= 1
        put(s, k, p['lamports'], POOL, '00' * n)
    p = post_of(t, vault)
    put(s, vault, p['lamports'], p['owner'], base64.b64decode(p['data_base64']).hex())
    s['change'] = ('master and lanes Pool-owned, zeroed, recorded post lamports; vault = recorded post-state vault'
                   + (f'; account {short} one byte short' if short else ''))
    return s
specs.append(precreated('pool-initialize-precreated'))
specs.append(precreated('pool-initialize-precreated-master-short', master))
specs.append(precreated('pool-initialize-precreated-lane3-short', lanes[3]))
for s in specs:
    with open(os.path.join(out, s['name'] + '.spec.json'), 'w') as f:
        json.dump(s, f, indent=1, sort_keys=True)
    print(s['name'], len(s['accounts']), 'accounts', len(s['instruction']['data_hex']) // 2, 'data bytes')
