"""Check the two byte substitutions against the complete earlier trace and regenerate Snapshot."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / 'compose5'
if not __debug__:
    raise SystemExit('Assertions required')


def read(folder):
    root = folder / 'evidence'
    for row in (root / 'SHA256SUMS').read_text().splitlines():
        h, name = row.split()
        assert sha256((root / name).read_bytes()).hexdigest() == h
    trace = json.loads((root / 'trace.json').read_bytes())
    for call in trace.values():
        for record in call.values():
            for h in [record['instruction'], record['return_sha256'],
                      *(a['sha256'] for a in record['accounts'])]:
                assert sha256((root / 'bytes' / h).read_bytes()).hexdigest() == h
    return trace


expected = read(prior)
actual = read(here)
pins = {f: bytes.fromhex(h) for f, size, h, *_ in
        (line.split() for line in (here.parent / 'pin5/pin5-elf.tsv').read_text().splitlines()[1:])}
for i, offset, fill, name in [(7, 216, 0xa5, 'aspis_pool.so'),
                              (8, 200, 0x5a, 'aspis_r1_cost_probe_program.so')]:
    before = expected['pool']['pre']['accounts'][i]
    b = (prior / 'evidence/bytes' / before['sha256']).read_bytes()
    assert b[offset:offset + 32] == bytes([fill])*32
    new = sha256(b[:offset] + pins[name] + b[offset+32:]).hexdigest()
    for call, slot in [('pool', i), ('verifier', i-3)]:
        for phase in ('pre', 'post'):
            expected[call][phase]['accounts'][slot]['sha256'] = new
assert expected == actual
print('All six pairs of instruction contexts agree after the two digest substitutions.')
if len(sys.argv) == 2:
    subprocess.run([sys.executable, '-B', prior / 'generate.py', sys.argv[1],
                    here / 'evidence'], check=True)
