"""Reconstruct both V2-PIN-5R4 client overlays and check recorded signed measurements."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
pin8 = here.parent / 'pin8'
probe = Path('crates/aspis-r1-cost-probe/src/f5w24_prover.rs')
client = Path('v2-browser-wallet')
base = (repo / probe).read_bytes()
prefix = base.split(b'/// Production browser/wallet V2 prover')[0]
driver = prefix[prefix.index(b'fn prove_f5w24_with_master_seed('):prefix.index(b'\n/// Production native/wasm32')]

FORBIDDEN_RECEIPT_KEYS = {
    'change_salt', 'salt', 'nullifier_key', 'xwing_seed', 'change_key',
    'refund_destination', 'session', 'verify_sig', 'nullifier', 'request',
    'attempt', 'proof_seconds', 'step_seconds', 'phase_ms',
    'c1_ms', 'c2_ms', 'folded_ms',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest(bench):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for line in (here.parent / 'pin7/pin7-sources.sha256').read_text().splitlines():
            _, name = line.split()
            if name.startswith('v2-browser-wallet/') or name == str(probe):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(repo / name, root / name)
        subprocess.run(
            [sys.executable, '-B', here / 'overlay.py', root] + (['--bench'] if bench else []),
            check=True,
        )
        source = (root / probe).read_bytes()
        assert source.startswith(prefix) and source.count(driver) == 2
        assert source.count(b'getrandom::fill(') == prefix.count(b'getrandom::fill(') + 1
        assert (b'check_fixed_master' in source) == bench

        # Confirm prover source is byte-identical to V2-PIN-5R3.
        r3_manifest = dict(
            (name, h) for h, name in (
                line.split() for line in (pin8 / ('bench.sha256' if bench else 'client.sha256')).read_text().splitlines()
            )
        )
        assert sha(root / probe) == r3_manifest[str(probe)], 'prover source diverged from V2-PIN-5R3'

        # Confirm builder canonicality wrappers are wired up.
        lp = (root / client / 'src/local_payment_v2.rs').read_text()
        assert 'build_transfer_trace_24_canonical(' in lp
        assert 'build_withdrawal_trace_24_canonical(' in lp
        assert 'check_trace_canonical(&trace)?;' in lp
        assert 'validate_deposit_amount_u64' in (root / client / 'src/browser_flow_v2.rs').read_text()

        # Confirm flow-receipt omits attempt index and durations.
        fw = (root / client / 'web/flow-worker.js').read_text()
        assert b'begin_attempt' not in fw.encode()
        start = fw.index('const receiptOutcome={')
        block = fw[start:fw.index('};', start) + 2]
        for key in ('attempt', 'proof_seconds', 'step_seconds', 'phase_ms'):
            assert key not in block, f'receiptOutcome leaks {key}'

        return ''.join(f'{sha(p)}  {p.relative_to(root)}\n' for p in sorted(root.rglob('*')) if p.is_file())

for bench in [False, True]:
    path = here / ('bench.sha256' if bench else 'client.sha256')
    data = manifest(bench)
    if sys.argv[1:] == ['--record']:
        path.write_text(data)
    elif path.read_text() != data:
        sys.exit(f'{path.name} mismatch')
    print(f'PASS  {path.name} ({len(data.splitlines())} files)')
if sys.argv[1:] == ['--record']:
    sys.exit(0)

def load(name):
    return json.loads((here / (name + '.json')).read_text())

elf = {
    line.split()[0]: line.split()[2]
    for line in (here.parent / 'pin7/pin7-elf.tsv').read_text().splitlines()[1:]
}
for mode in ('single', 'parallel', 'cli'):
    report = load(mode)
    assert report['status'] == 'PASS'
    assert report['pool_elf_sha256'] == elf['aspis_pool.so']
    assert report['verifier_elf_sha256'] == elf['aspis_r1_cost_probe_program.so']
    if mode == 'cli':
        assert all(report['negative_checks'].values())
        cu = [report[a][op + '_fee37_cu'] for a in ('sol', 'spl') for op in ('transfer', 'withdraw')]
    else:
        assert all(report['guards'].values())
        audit = report['audits']
        assert audit['receipt_secret_leaks'] == audit['user_pubkey_leaks'] == 0
        assert (audit['sol_outstanding_units'], audit['spl_outstanding_units']) == (4084, 634)
        ops = report['sol']['operations'] + report['spl']['operations']
        cu = [row['verify_cu'] for row in ops if 'verify_cu' in row]
        assert len(cu) == 8 and len(ops) == 11
        assert audit['receipts_audited'] == 40 and audit['relayer_txs_audited'] == 176
        assert audit['relayer_tx_breakdown']['verify'] == 8
        sizes = [row['proof_bytes'] for row in ops if 'proof_bytes' in row]
        assert sizes and set(sizes) == {65372}
    assert all(0 < cost <= 1299999 for cost in cu)
    print(f'PASS  {mode} signed LiteSVM peak {max(cu)} CU')
p = load('parity')
r3_p = json.loads((pin8 / 'parity.json').read_text())
assert p['proof_bytes'] == 65372 and set(p['chromium_ms']) == {'1', '2', '4', '8'}
assert p['sha256'] == r3_p['sha256'], 'parity proof bytes diverged from V2-PIN-5R3'
print('PASS  recorded CLI and browser parity', p['sha256'])
