"""Check the signed harness outputs and retain public test data for Lean."""
from pathlib import Path
from hashlib import sha256
import json
import sys

work, elf, log = map(Path, sys.argv[1:])
base = Path(__file__).resolve().parents[1]
if not __debug__:
    sys.exit('Run with Python assertions enabled')
hashes = {}
for line in (base / 'pin5/pin5-elf.tsv').read_text().splitlines()[1:]:
    name, size, digest, *_ = line.split()
    blob = (elf / name).read_bytes()
    assert len(blob) == int(size) and sha256(blob).hexdigest() == digest
    hashes[name] = digest


def read(name):
    data = (work / name).read_bytes()
    hashes[name] = sha256(data).hexdigest()
    return data


def le(data):
    return int.from_bytes(data, 'little')


stem = 'step3_withdrawal_C1_to_C2.'
report = json.loads(read(stem + 'json'))
assert report['replay_rejected'] and report['replay_state_unchanged']
cu = report['transaction_cu']
assert 0 < cu <= report['signed_cu_limit'] == 1299999
lines = log.read_text().splitlines()
assert lines.count(f'ASQ2 calls=1 successes=1 bytes=433 cu={cu}') == 1
assert lines[-1].startswith('exit=0 ')
ix = read('withdrawal.ix')
assert len(ix) == 433 and ix[:8] == b'ASQ24V01'
assert ix[113:429] == read(stem + 'payment.bin') and ix[113:121] == b'ASP24WD1'
marker = read('step3_marker.bin')
assert marker == b'ASNF24V1' + ix[237:277]
assert ix[104] == le(marker[8:12]) % 8 == report['output_lane']
assert le(ix[105:113]) == le(ix[185:193]) == 1
assert le(ix[277:281]) == 250 and le(ix[357:361]) == 37
proof = read(stem + 'proof.bin')
after = read(stem + 'afterstate.bin')
ret = read(stem + 'return_data.bin')
assert len(proof) == 65372 and len(after) == 848 and ret[40:] == after
assert read('before-buf.bin') == after + proof == read('after-buf.bin')
assert read('step3_out_lane.bin')[80:] == after
roots = []
for i in range(3):
    ck = read(f'step{i+1}_ckpt{i}.bin')
    assert len(ck) == 200 and le(ck[72:80]) == i and ck[:8] == b'ASPF24C3'
    roots.append(ck[80:120].hex())
assert len(set(roots)) == 3 and roots[1] == ix[197:237].hex()
assert roots[2] == report['settled_state']['checkpoint_2']['global_root']['bytes_le_hex']
raw = {}
for phase, count in [('before', 2), ('after', 3)]:
    page = read(phase + '-page.bin')
    assert len(page) == 5184 and le(page[56:58]) == count
    for account in ('vault', 'dest', 'payout'):
        key = phase + '-' + account
        data = read(key + '.bin')
        assert len(data) == 165 and data[108] == 1 and data[:32] == bytes([66])*32
        raw[key] = data.hex()
assert page[144:184] == after[8:48]
assert [le(bytes.fromhex(a)[64:72]) for a in raw.values()] == [
    970000, 23000, 54000, 683000, 273000, 91000]
def pubkey(s):
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    n = 0
    for c in s:
        n = n * 58 + alphabet.index(c)
    return n.to_bytes(32, 'big').hex()


summary = json.loads(read('chain_summary.json'))
assert summary['preseeded_pool_state'] is False
assert summary['cu_summary']['ASQ2_withdrawal'] == cu
keys = {k: pubkey(summary['accounts'][k]) for k in ('master','mint','vault','dest','payout')}
keys['authority'] = raw['before-vault'][64:128]
keys['token'] = pubkey('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
assert keys['authority'] == raw['after-vault'][64:128]
assert ix[431] == 254 and keys['mint'] == raw['before-vault'][:64]
assert keys['payout'] == ix[361:393].hex() and keys['dest'] == ix[281:313].hex()
assert keys['master'] == ix[121:153].hex()
print(json.dumps(dict(sha256=hashes, keys=keys, cu=summary['cu_summary'], instruction=ix.hex(), return_data=ret.hex(),
                      spl=raw, roots=roots, signed_run=lines), indent=2))
