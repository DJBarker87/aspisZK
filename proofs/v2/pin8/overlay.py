"""Apply the wallet to a disposable copy of the unified PIN-5R2 workspace."""
import hashlib
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
source = here.parent / 'wallet'
root = Path(sys.argv[1]).resolve()
if root == here.parents[2]:
    sys.exit("Supply a separate PIN-5R2 build tree")
bench = sys.argv[2:] == ['--bench']
if sys.argv[2:] and not bench:
    sys.exit("Usage: overlay.py COPY [--bench]")

def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)

def section(text, first, last):
    start = text.index(first)
    return text[start:text.index(last, start)]

def write(path, content):
    if path.is_symlink() or root not in path.resolve().parents:
        raise ValueError(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content)

probe = root / 'crates/aspis-r1-cost-probe/src/f5w24_prover.rs'
wallet = root / 'v2-browser-wallet'
manifest = (here.parent / 'pin7/pin7-sources.sha256').read_text().splitlines()
for line in manifest:
    digest, name = line.split()
    if name.startswith('v2-browser-wallet/') or root / name == probe:
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(name)

# Drop only the non-translated R2 wrapper at EOF. Neither the driver nor
# any translated helper in the source prefix is edited.
prefix, old = probe.read_text().split('/// Production browser/wallet V2 prover')
driver = section(prefix, 'fn prove_f5w24_with_master_seed(', '\n/// Production native/wasm32')
session = (source / 'prover_session_patch.rs').read_text().split('/// Deterministic single-threaded')[0]
client = replace((here / 'client.rs').read_text(), '__PINNED_DRIVER__', driver)
if bench:
    client += (here / 'test_driver.rs').read_text()
write(probe, prefix + session + client)
cli = (source / 'src/bin/wallet_v2.rs').read_text()
cli = replace(cli, '|stmt_hash, seed| reserve_nonce_durable(&nonce_path, stmt_hash, seed).unwrap_or(false),',
              'move |stmt_hash, seed| reserve_nonce_durable(&nonce_path, stmt_hash, seed).unwrap_or(false),\n        None,')
if bench:
    cli = replace(cli, 'fn main() {', '''fn main() {
    if std::env::args().nth(1).as_deref() == Some("parity") {
        use std::io::Write;
        std::io::stdout().write_all(&v2_browser_wallet::parity(None)).unwrap();
        return;
    }''')
    write(wallet / 'src/lib.rs', (source / 'src/lib.rs').read_text() + (here / 'fixture.rs').read_text())
write(wallet / 'src/bin/wallet_v2.rs', cli)

payment = (source / 'src/browser_payment_v2.rs').read_text()
payment = payment[:payment.index('#[wasm_bindgen]\npub struct PackedJob')] + payment[payment.index('/// Binary framing magic'):]
payment = replace(payment, 'ProverSessionC1, ProverSessionC2, ProverSessionFolded,', '')
payment = replace(payment, 'pub fn new(config: &str)', 'pub fn new(config: &str, parallel: bool)')
payment = replace(payment, '|stmt_hash, seed| reserve_nonce(stmt_hash, seed),', '''reserve_nonce,
            if parallel { Some(sweep) } else { None },''')
payment += '''
#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(catch, js_name = aspisSweep)]
    fn run_sweep(phase: u8, packed: &[u8], salt: &[u8]) -> Result<Vec<u8>, JsValue>;
}
fn sweep(phase: u8, packed: &[u8], salt: &[u8])
    -> Result<Vec<u8>, aspis_r1_cost_probe::verifier::Error> {
    run_sweep(phase, packed, salt).map_err(|_| aspis_r1_cost_probe::verifier::Error::Semantic)
}
'''
if bench:
    payment += '''
#[wasm_bindgen]
pub fn parity_proof(parallel: bool) -> Vec<u8> {
    crate::parity(if parallel { Some(sweep) } else { None })
}
'''
write(wallet / 'src/browser_payment_v2.rs', payment)

worker = (source / 'web/flow-worker.js').read_text()
worker = replace(worker, 'BrowserPaymentSession,', '')
worker = replace(worker, 'async function createSabPool', 'export async function createSabPool')
worker = replace(worker, 'async function proveWithSabPool(session,pool)', 'export function withSabPool(pool,prove)')
worker = replace(worker, section(worker, '  let c1_ms=', ' }finally{'), '''
  const times = {c1_ms:0,c2_ms:0,folded_ms:0};
  self.aspisSweep = (phase, packed, salt) => {
   const start = performance.now();
   // Copy both views before a reentrant wasm allocation can grow memory.
   const roots = runPhase(phase, packed.slice(), salt.slice(),
                          phase === 3 ? 8192 : 2048, [0,16,32,64][phase]);
   times[['','c1_ms','c2_ms','folded_ms'][phase]] += performance.now()-start;
   return roots;
  };
  return {payment:prove(), times};
''')
worker = replace(worker, '  Atomics.store(ctrl,CTRL_PHASE,99);\n  Atomics.add(ctrl,CTRL_GEN,1);\n  Atomics.notify(ctrl,CTRL_GEN,numHelpers);\n  for(const w of subworkers){try{w.terminate();}catch{}}\n }\n}', '''  delete self.aspisSweep;
  for(const w of subworkers)w.terminate();
 }
}''')
worker = replace(worker, '''payment=new BrowserPaymentSession(cfgJson);
        phase_ms=await proveWithSabPool(payment,pool);''', '''({payment,times:phase_ms}=withSabPool(pool,()=>new BrowserPayment(cfgJson,true)));''')
worker = worker.replace('new BrowserPayment(cfgJson)', 'new BrowserPayment(cfgJson,false)')
write(wallet / 'web/flow-worker.js', worker)
helper = (source / 'web/prove-subworker.js').read_text()
write(wallet / 'web/prove-subworker.js', replace(helper, 'let seenGen = Atomics.load(ctrl, CTRL_GEN);', 'let seenGen = 0;'))
for name in ('test_cli_wallet_v2.py', 'v2_wallet_e2e.py'):
    script = (source / name).read_text()
    script = replace(script, 'shutil.rmtree(GATE_DIR)', 'raise FileExistsError(GATE_DIR)')
    script = script.replace('"rpc_url": RPC_URL,', '"rpc_url": RPC_URL, "allow_loopback_http": True,')
    if name == 'v2_wallet_e2e.py':
        script = replace(script, '&run={run_tag}', '&run={run_tag}&threads=8')
        for action in ('private send', 'withdraw'):
            line = 'assert not res.get("error"), f"' + action + ' failed: {res}"'
            script = replace(script, line, line + """
        assert res['prover_threads']==8 and res['prover_mode']=='sab-mt'
        assert res['proof_bytes']==65372 and res['verify_cu']<=1299999""")
    write(wallet / name, script)

rpc = (source / 'web/rpc_bridge.js').read_text()
rpc = replace(rpc, '// - Fixed-size `nonces.bin` (`65,536 x 80` B) reserves every prover seed durably before proving.',
              '// - Scan legacy records and append new reservations under the same Web Lock.')
rpc = replace(rpc, 'const NONCE_RECORD=80, NONCE_CAPACITY=65536;', "import {openNonces} from './nonce.js';")
rpc = replace(rpc, 'nonceFile, nonceNext=0', 'dir, nonces')
rpc = replace(rpc, 'const dir=await root.', 'dir=await root.')
rpc = replace(rpc, section(rpc, '    nonceFile=await', '  }\n  const read='), '')
rpc = replace(rpc, section(rpc, '  if(nonceFile){', '  function durable('), '''
  if (dir) {
    try { nonces = await openNonces(dir, crypto, reservations); }
    catch (error) { journal.close(); throw error; }
  }
''')
rpc = replace(rpc, section(rpc, '        const key=v.statement', "      }\n      case 'wait'"), '''        if (!nonces) throw Error('durable nonce store unavailable');
        return nonces.reserve(unhex(v.statement),unhex(v.nonce));
''')
rpc = replace(rpc, 'nonceFile?.close()', 'nonces?.close()')
write(wallet / 'web/rpc_bridge.js', rpc)
write(wallet / 'web/nonce.js', (here / 'nonce.js').read_text())
for rel in ('demo_server_v2.py', 'web/page.js'):
    write(wallet / rel, (source / rel).read_text())
