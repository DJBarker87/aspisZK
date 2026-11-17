#!/usr/bin/env python3
"""Status: target not yet established. Private-pattern scan on the retained device."""
import hashlib, json, pathlib, sys
from solders.pubkey import Pubkey

w = pathlib.Path.home() / 'project-offloads/future-version-20261111/wallet-3'
assert w.name == 'wallet-3' and pathlib.Path(sys.argv[1]).name == sys.argv[1]
public = w / sys.argv[1] / 'public'
assert public.resolve().is_relative_to(w.resolve())
private = w / sys.argv[1] / 'private'
selected = set()
for path in public.glob('recovery-*.json'):
    selected.add(bytes(Pubkey.from_string(json.loads(path.read_text())[0]['accounts'][1][0])))
patterns = set()
for path in private.glob('keeper-*.json'):
    patterns.add(json.loads(path.read_text())['key'].encode())
for path in private.glob('candidates-*.json'):
    record = json.loads(path.read_text())
    for key_hex, seed_hex in zip(record['keys'], record['seeds']):
        key, seed = bytes.fromhex(key_hex), bytes.fromhex(seed_hex)
        if key in selected:
            continue
        patterns.update((key_hex.encode(), str(Pubkey.from_bytes(key)).encode(), seed, seed_hex.encode()))
notes = json.loads((private / 'notes.json').read_text())['notes']
for i, note in enumerate(notes):
    patterns.add(note['key'].encode())
    if i:
        patterns.add(note['salt'].encode())
for path in private.glob('*.key'):
    raw = path.read_bytes()
    patterns.add(raw.hex().encode())
    # Keypair's first 32 bytes are the private seed, final 32 its public key.
    if len(raw) == 64:
        patterns.add(raw[:32].hex().encode())
paths = set(public.glob('*'))
for directory in (w / 'receipts').glob('WALLET3-*'):
    paths.update(directory.glob('*'))
for directory in (w.parent / 'receipts').glob('WALLET3-*'):
    paths.update(directory.glob('*'))
for directory in w.glob('plants-*'):
    paths.update(directory.glob('*.json'))
    paths.update(directory.glob('*.log'))
manifest = []
for path in sorted(paths):
    if not path.is_file() or path.name == 'export-audit.json':
        continue
    data = path.read_bytes()
    assert not any(pattern in data for pattern in patterns), 'private pattern found; retain on device'
    assert b'http://127.' not in data and b'http://localhost' not in data, 'RPC URL found'
    manifest.append(dict(path=str(path.relative_to(w.parent)), sha256=hashlib.sha256(data).hexdigest()))
report = dict(status='target not yet established', files=len(manifest), patterns=len(patterns),
              private_patterns_absent=True, loopback_rpc_urls_absent=True,
              manifest=manifest, scope='selected WALLET-3 retained device notes/base keys/candidates; public records, own receipts and plant logs')
(public / 'export-audit.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'manifest'}))
