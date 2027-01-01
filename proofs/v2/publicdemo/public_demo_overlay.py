#!/usr/bin/env python3
"""Public V2 demo web overlay (Devnet + Edgenet ML-DSA-44).

Applies minimal, reproducible static-site patches to a built `v2-browser-wallet/web`
directory so visitors can run Aspis V2 directly in a browser with no setup:
  - Devnet: Wallet-Standard + Solflare discovery, Automatic relayer mode, amount caps.
  - Edgenet: in-page ML-DSA-44 key generation (FIPS 204 / Solana v2), rate-limited faucet UI,
    Automatic relayer mode, amount caps.
  - Both: always-on keeper checkpoint wait stage (no on-demand checkpointing), cluster
    switcher, fixed Solana Explorer links, removal of test-provider hooks.

Usage:
  public_demo_overlay.py WEB_DIR --cluster {devnet|edgenet} [--wasm-integrity sha256-...]
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise RuntimeError(f"anchor {label!r}: expected 1 occurrence, found {n}")
    return text.replace(old, new, 1)


WALLET_ADAPTER_DEVNET_JS = r"""// Devnet wallet discovery: Solana Wallet-Standard (Solflare, Phantom, Backpack, etc.)
// with direct window.solflare / window.solana fallback.
import {publicKey} from './ordinary.js';

function parseSignedV0(wire) {
  const bytes = Uint8Array.from(wire);
  const n = bytes[0];
  if (n < 1 || n > 16 || bytes.length < 1 + n * 64 + 4) throw Error('invalid signed transaction');
  const signatures = [];
  for (let i = 0; i < n; i++) signatures.push(bytes.slice(1 + i * 64, 1 + (i + 1) * 64));
  const msg = bytes.slice(1 + n * 64);
  return {
    version: 0,
    message: {version: 0, serialize: () => msg.slice()},
    signatures,
    serialize: () => bytes.slice(),
  };
}

function wrapStandardWallet(w) {
  let account = null;
  const pickAccount = (list) => {
    const arr = Array.from(list || []);
    return arr.find(a => Array.isArray(a.chains) && a.chains.includes('solana:devnet')) || arr[0] || null;
  };
  return {
    name: w.name || 'Solana wallet',
    kind: 'wallet-standard',
    get publicKey() {
      return account ? publicKey(account.address) : null;
    },
    supportedTransactionVersions: new Set([0]),
    async connect() {
      const f = w.features?.['standard:connect'];
      if (!f || typeof f.connect !== 'function') throw Error(`${w.name || 'Wallet'} does not support connect`);
      const res = await f.connect();
      account = pickAccount(res?.accounts || w.accounts);
      if (!account?.address) throw Error('wallet account unavailable');
      return {publicKey: publicKey(account.address)};
    },
    async signTransaction(tx) {
      if (!account) account = pickAccount(w.accounts);
      if (!account) throw Error('wallet not connected');
      const f = w.features?.['solana:signTransaction'];
      if (!f || typeof f.signTransaction !== 'function') throw Error(`${w.name || 'Wallet'} does not support signTransaction`);
      const out = await f.signTransaction({account, transaction: tx.serialize(), chain: 'solana:devnet'});
      const first = Array.isArray(out) ? out[0] : out;
      if (!first?.signedTransaction) throw Error('wallet returned no signed transaction');
      return parseSignedV0(first.signedTransaction);
    },
    async signMessage(message) {
      if (!account) account = pickAccount(w.accounts);
      if (!account) throw Error('wallet not connected');
      const f = w.features?.['solana:signMessage'];
      if (!f || typeof f.signMessage !== 'function') throw Error(`${w.name || 'Wallet'} does not support signMessage; use recovery phrase mode`);
      const out = await f.signMessage({account, message: Uint8Array.from(message)});
      const first = Array.isArray(out) ? out[0] : out;
      if (!first?.signature) throw Error('wallet returned no signature');
      return {signature: Uint8Array.from(first.signature)};
    },
  };
}

function wrapInjectedWallet(name, raw) {
  return {
    name,
    kind: 'injected',
    get publicKey() {
      return raw.publicKey || null;
    },
    supportedTransactionVersions: raw.supportedTransactionVersions || new Set([0]),
    async connect() {
      const res = await raw.connect();
      const pk = res?.publicKey || raw.publicKey;
      if (!pk) throw Error('wallet account unavailable');
      return {publicKey: pk};
    },
    async signTransaction(tx) {
      return await raw.signTransaction(tx);
    },
    async signMessage(message, enc) {
      if (typeof raw.signMessage !== 'function') throw Error(`${name} does not support signMessage; use recovery phrase mode`);
      return await raw.signMessage(message, enc);
    },
  };
}

export function createWalletRegistry(onChange) {
  const byName = new Map();
  const addStandard = (...wallets) => {
    let changed = false;
    for (const w of wallets) {
      if (!w || !w.features) continue;
      if (!w.features['standard:connect'] || !w.features['solana:signTransaction']) continue;
      const key = `std:${w.name || 'Solana wallet'}`;
      if (!byName.has(key)) {
        byName.set(key, wrapStandardWallet(w));
        changed = true;
      }
    }
    if (changed && onChange) onChange();
  };
  const api = Object.freeze({register: addStandard});
  if (typeof window !== 'undefined') {
    window.addEventListener('wallet-standard:register-wallet', (ev) => {
      try {
        if (typeof ev?.detail === 'function') ev.detail(api);
      } catch {}
    });
    try {
      window.dispatchEvent(new CustomEvent('wallet-standard:app-ready', {detail: api}));
    } catch {}
    try {
      const nav = window.navigator?.wallets;
      if (Array.isArray(nav)) {
        for (const item of nav) {
          if (typeof item === 'function') item(api);
          else if (item?.method === 'register' && item?.callback) item.callback(api);
        }
      }
    } catch {}
  }

  function list() {
    const out = Array.from(byName.values());
    const names = new Set(out.map(w => w.name.toLowerCase()));
    if (typeof window !== 'undefined') {
      if (window.solflare && !names.has('solflare')) {
        out.push(wrapInjectedWallet('Solflare', window.solflare));
        names.add('solflare');
      }
      if (window.solana && typeof window.solana.signTransaction === 'function') {
        const nm = window.solana.isPhantom ? 'Phantom' : window.solana.isBackpack ? 'Backpack' : 'Browser wallet';
        if (!names.has(nm.toLowerCase())) {
          out.push(wrapInjectedWallet(nm, window.solana));
        }
      }
    }
    out.sort((a, b) => {
      const as = a.name.toLowerCase().includes('solflare') ? 0 : 1;
      const bs = b.name.toLowerCase().includes('solflare') ? 0 : 1;
      return as - bs || a.name.localeCompare(b.name);
    });
    return out;
  }

  return {list};
}
"""


WALLET_ADAPTER_EDGENET_JS = r"""// In-page ML-DSA-44 wallet provider for Edgenet (Solana v2 / SIMD-0759 scheme 0x01).
// Generates and stores a 32-byte seed in localStorage; keys never leave the browser.
import init, {bridge_public, bridge_sign} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
import {hex, unhex, publicKey} from './ordinary.js';

const SEED_KEY = 'aspis-v2-edgenet-mldsa44-seed';

function loadOrCreateSeed() {
  try {
    const saved = localStorage.getItem(SEED_KEY);
    if (saved && /^[0-9a-f]{64}$/i.test(saved)) return unhex(saved);
  } catch {}
  const seed = new Uint8Array(32);
  crypto.getRandomValues(seed);
  try {
    localStorage.setItem(SEED_KEY, hex(seed));
  } catch {}
  return seed;
}

export function resetEdgenetSeed() {
  const seed = new Uint8Array(32);
  crypto.getRandomValues(seed);
  try {
    localStorage.setItem(SEED_KEY, hex(seed));
  } catch {}
  return seed;
}

export async function createEdgenetProvider() {
  await init({module_or_path: await getWasmModule()});
  let seed = loadOrCreateSeed();
  let addr = bridge_public(seed);
  return {
    name: 'In-page ML-DSA-44 key',
    kind: 'edgenet-mldsa44',
    get publicKey() {
      return publicKey(addr);
    },
    supportedTransactionVersions: new Set([0, 2]),
    async connect() {
      return {publicKey: publicKey(addr)};
    },
    rotate() {
      seed = resetEdgenetSeed();
      addr = bridge_public(seed);
      return addr;
    },
    async signTransaction(tx) {
      const message = tx.message.serialize();
      const index = tx.signatures.length === 2 ? 1 : 0;
      tx.signatures[index] = bridge_sign(seed, message);
      return tx;
    },
    async signMessage() {
      throw Error('Use recovery phrase mode on Edgenet');
    },
  };
}
"""


def apply(web_dir: Path, cluster: str, wasm_integrity: str | None = None) -> None:
    if cluster not in ("devnet", "edgenet"):
        raise ValueError(f"unsupported cluster: {cluster}")

    # Remove harness-only test provider if present.
    pt = web_dir / "provider-test.js"
    if pt.exists():
        pt.unlink()

    # Write cluster-specific wallet adapter module.
    (web_dir / "wallet-adapter.js").write_text(
        WALLET_ADAPTER_DEVNET_JS if cluster == "devnet" else WALLET_ADAPTER_EDGENET_JS
    )

    # 1. index.html: header cluster switcher, plain visitor connect view, Edgenet faucet panel
    idx = web_dir / "index.html"
    h = idx.read_text()
    title = "Aspis V2 · Devnet" if cluster == "devnet" else "Aspis V2 · Edgenet (ML-DSA-44)"
    nav_html = (
        '<nav class="nav-switch" aria-label="Network">'
        '<span class="nav-cur">Devnet</span>'
        '<a href="./edgenet/">Edgenet (ML-DSA-44)</a>'
        '<a href="./relay-status.json" target="_blank" rel="noopener">Status</a>'
        "</nav>"
        if cluster == "devnet"
        else '<nav class="nav-switch" aria-label="Network">'
        '<a href="../">Devnet</a>'
        '<span class="nav-cur">Edgenet (ML-DSA-44)</span>'
        '<a href="../relay-status.json" target="_blank" rel="noopener">Status</a>'
        "</nav>"
    )
    h = once(h, "<title>Aspis V2</title>", f"<title>{title}</title>", "index title")
    h = once(
        h,
        '<span class="pill">V2</span></header>',
        f'{nav_html}<span class="pill">V2</span></header>',
        "index nav",
    )

    if cluster == "devnet":
        connect_html = (
            '<section id="v-connect" class="view">'
            "<h1>Aspis V2 · Devnet</h1>"
            '<p class="line">Connect a Solana browser wallet (Solflare, Phantom, or any Wallet-Standard wallet) set to Devnet.</p>'
            '<p class="line">Shielded transfers and withdrawals use the public Devnet relayer automatically. Need test SOL? Use <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a>.</p>'
            '<select id="wallet-select" class="wallet-select" aria-label="Wallet" hidden></select>'
            '<button id="connect">Connect wallet</button>'
            '<p id="wallet-detect-note" class="line"></p>'
            "</section>"
        )
    else:
        connect_html = (
            '<section id="v-connect" class="view">'
            "<h1>Aspis V2 · Edgenet</h1>"
            '<p class="line">Generates a post-quantum ML-DSA-44 key in your browser for Solana v2 transactions. No browser extension required.</p>'
            '<p class="line">Every deposit, checkpoint, transfer and withdrawal on this page uses ML-DSA-44 signatures through the public Edgenet relayer.</p>'
            '<button id="connect">Open Edgenet wallet</button>'
            "</section>"
        )
    h = once(
        h,
        '<section id="v-connect" class="view"><h1>Aspis V2</h1><button id="connect">Connect wallet</button></section>',
        connect_html,
        "index connect view",
    )

    if cluster == "edgenet":
        faucet_html = (
            '<div id="edgenet-faucet-box" class="card faucet-box">'
            '<p class="line"><strong>ML-DSA-44 public address</strong> (stored in this browser)</p>'
            '<div class="addr-row"><code id="edgenet-addr"></code>'
            '<button type="button" id="copy-edgenet-addr" class="secondary">Copy</button></div>'
            '<div class="btn-row">'
            '<button type="button" id="faucet-btn" class="secondary">Get 0.100 Edgenet SOL</button>'
            "</div>"
            '<p id="faucet-status" class="line" role="status" aria-live="polite">One request per visitor every 24 hours.</p>'
            "</div>"
        )
        h = once(
            h,
            ' <p id="public-balance" class="public"></p>\n',
            ' <p id="public-balance" class="public"></p>\n ' + faucet_html + "\n",
            "index edgenet faucet box",
        )
    idx.write_text(h)

    # 2. ui.css: minimal styles for cluster switcher, wallet selector, faucet card
    css = web_dir / "ui.css"
    css.write_text(
        css.read_text()
        + """
/* Public V2 demo additions */
.nav-switch{display:flex;align-items:center;gap:10px;margin-left:auto;font-size:var(--t-1)}
.nav-switch a{color:var(--dim);text-decoration:none;padding:4px 8px;border:1px solid var(--line);border-radius:8px}
.nav-switch a:hover{color:var(--text);border-color:var(--line2)}
.nav-switch .nav-cur{color:var(--accent);font-weight:650;padding:4px 8px;border:1px solid var(--accent-lo);border-radius:8px}
.wallet-select{width:100%;min-height:46px;margin:8px 0 12px;padding:0 12px;border-radius:12px;border:1px solid var(--line2);background:var(--card2);color:var(--text);font:var(--t0)/1.2 var(--sans)}
.faucet-box{padding:14px 16px;margin:10px 0 16px}
.addr-row{display:flex;align-items:center;gap:8px;margin:6px 0 10px}
.addr-row code{flex:1;font:var(--t-1)/1.3 var(--mono);color:var(--text);background:var(--bg);padding:8px 10px;border-radius:8px;border:1px solid var(--line);overflow-wrap:anywhere}
.addr-row button{width:auto;min-height:36px;padding:0 12px;font-size:var(--t-1)}
"""
    )

    # 3. progress.js: add checkpoint wait stage + fix Solana Explorer links for devnet/edgenet
    prg = web_dir / "progress.js"
    ptxt = prg.read_text()
    ptxt = once(
        ptxt,
        "const S = {\n",
        "const S = {\n  checkpoint: {id:'checkpoint', label:'Waiting for checkpoint', done:'Checkpoint ready', hint:'Always-on keeper publishes checkpoints every few seconds'},\n",
        "progress.js checkpoint stage",
    )
    ptxt = once(
        ptxt,
        "  payment:    {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool',\n               stages:[S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},\n"
        "  withdrawal: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet',\n               stages:[S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},",
        "  payment:    {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool',\n               stages:[S.checkpoint, S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},\n"
        "  withdrawal: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet',\n               stages:[S.checkpoint, S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},",
        "progress.js self flows checkpoint",
    )
    ptxt = once(
        ptxt,
        "paymentRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool', relayed:true,\n               stages:[S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},\n"
        "  withdrawalRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet', relayed:true,\n               stages:[S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},",
        "paymentRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool', relayed:true,\n               stages:[S.checkpoint, S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},\n"
        "  withdrawalRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet', relayed:true,\n               stages:[S.checkpoint, S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},",
        "progress.js relayed flows checkpoint",
    )
    ptxt = once(
        ptxt,
        "  proof: [{label:'Securing on your device', stages:['prove']}, {label:'Sending', stages:['request','approve','upload']}, {label:'Confirmed by Solana', stages:['verify','settle']}],",
        "  proof: [{label:'Waiting for checkpoint', stages:['checkpoint']}, {label:'Securing on your device', stages:['prove']}, {label:'Sending', stages:['request','approve','upload']}, {label:'Confirmed by Solana', stages:['verify','settle']}],",
        "progress.js proof group checkpoint",
    )
    ptxt = once(
        ptxt,
        "const sub = st === 'active' && act ? (act.id === 'upload' && act.total ? `${act.fin}/${act.total}` : act.id === 'approve' || act.id === 'sign' ? (act.note || 'Approve in wallet') : '') : '';",
        "const sub = st === 'active' && act ? (act.id === 'upload' && act.total ? `${act.fin}/${act.total}` : act.id === 'checkpoint' ? (act.note || act.def.hint || 'Always-on keeper') : act.id === 'approve' || act.id === 'sign' ? (act.note || 'Approve in wallet') : '') : '';",
        "progress.js checkpoint group note",
    )
    ptxt = once(
        ptxt,
        """export function explorerUrl(sig, cluster) {
  const host = (() => {try {return new URL(cluster.endpoint).hostname;} catch {return '';}})();
  const local = ['localhost','127.0.0.1','::1','[::1]'].includes(host);
  return local
    ? `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encodeURIComponent(cluster.endpoint)}`
    : `https://explorer.solana.com/tx/${sig}?cluster=${cluster.name || 'devnet'}`;
}""",
        """export function explorerUrl(sig, cluster) {
  const name = String(cluster?.name || '').toLowerCase();
  if (name === 'edgenet') {
    return `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encodeURIComponent('https://edgenet.solana.com')}`;
  }
  if (name === 'devnet') {
    return `https://explorer.solana.com/tx/${sig}?cluster=devnet`;
  }
  if (name === 'mainnet' || name === 'mainnet-beta') {
    return `https://explorer.solana.com/tx/${sig}`;
  }
  return `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encodeURIComponent(cluster?.endpoint || '')}`;
}""",
        "progress.js explorerUrl",
    )
    prg.write_text(ptxt)

    # 4. modes.js: remove test-provider shortcut and hide Ed25519 signature modes on Edgenet
    md = web_dir / "modes.js"
    mtxt = md.read_text()
    if cluster == "edgenet":
        mtxt = once(
            mtxt,
            """      menu.append(
        btn('New wallet with a recovery phrase',()=>pick(createPhraseFlow(panel,{}))),
        btn('Restore from recovery phrase',()=>pick(restoreFlow(panel)),'secondary'),
        btn('Solflare + password',()=>pick(passwordFlow(panel,provider,connected,signIn,verify,pubkeyBytes,false)),'secondary'),
        btn('Watch-only (viewing key)',()=>pick(watchFlow(panel)),'secondary'),
        btn('Existing wallet (signature only)',()=>pick(signIn(provider,{check:false,verify,connected}).then(sig=>({mode:'signature',sig}))),'link'));""",
            """      menu.append(
        btn('New wallet with a recovery phrase',()=>pick(createPhraseFlow(panel,{}))),
        btn('Restore from recovery phrase',()=>pick(restoreFlow(panel)),'secondary'),
        btn('Watch-only (viewing key)',()=>pick(watchFlow(panel)),'secondary'));""",
            "modes.js edgenet menu",
        )
    mtxt = once(
        mtxt,
        "  const test=params.get('provider')==='test',km=test?params.get('keymode'):null;",
        "  const km=null;",
        "modes.js disable test keymode",
    )
    md.write_text(mtxt)

    # 5. flow-worker.js: remove warm-checkpoint call, enforce demo amount caps, update WASM_INTEGRITY
    fw = web_dir / "flow-worker.js"
    ftxt = fw.read_text()
    ftxt = once(
        ftxt,
        "      try{fetch('warm-checkpoint',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(()=>{});}catch{}\n",
        "",
        "flow-worker.js remove warm-checkpoint",
    )
    ftxt = once(
        ftxt,
        "      if(!amountOk(data.amount))throw Error('invalid deposit amount');",
        "      const depCap=Number(data.config?.caps?.max_deposit_units||0);\n"
        "      if(!amountOk(data.amount)||(depCap>0&&data.amount>depCap))throw Error(depCap>0?`Max demo deposit is ${depCap} units`:'invalid deposit amount');",
        "flow-worker.js deposit cap",
    )
    ftxt = once(
        ftxt,
        "       if(!amountOk(data.amount)||data.amount+fee.amount>own.value)throw Error(`Max ${Math.max(0,own.value-fee.amount)}`);",
        "       const payCap=Number(data.config?.caps?.max_payment_units||0);\n"
        "       if(!amountOk(data.amount)||(payCap>0&&data.amount>payCap)||data.amount+fee.amount>own.value)throw Error(`Max ${Math.max(0,Math.min(own.value-fee.amount,payCap>0?payCap:own.value))}`);",
        "flow-worker.js payment cap",
    )
    ftxt = once(
        ftxt,
        "       if(!amountOk(data.amount)||data.amount+fee.amount>note.value)throw Error(`Max ${Math.max(0,note.value-fee.amount)}`);",
        "       const wdCap=Number(data.config?.caps?.max_withdrawal_units||0);\n"
        "       if(!amountOk(data.amount)||(wdCap>0&&data.amount>wdCap)||data.amount+fee.amount>note.value)throw Error(`Max ${Math.max(0,Math.min(note.value-fee.amount,wdCap>0?wdCap:note.value))}`);",
        "flow-worker.js withdrawal cap",
    )
    if wasm_integrity:
        m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/=]+'", ftxt)
        if not m:
            raise RuntimeError("missing WASM_INTEGRITY in flow-worker.js")
        ftxt = ftxt[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + ftxt[m.end() :]
    fw.write_text(ftxt)

    # 6. page.js: wallet-adapter, amount caps, checkpoint wait loop, Edgenet faucet, remove test-provider
    pg = web_dir / "page.js"
    ptxt = pg.read_text()

    adapter_import = (
        "import {createWalletRegistry} from './wallet-adapter.js';\n"
        if cluster == "devnet"
        else "import {createEdgenetProvider} from './wallet-adapter.js';\n"
    )
    ptxt = once(
        ptxt,
        "import {chooseKeyMode} from './modes.js';\n",
        "import {chooseKeyMode} from './modes.js';\n" + adapter_import,
        "page.js wallet-adapter import",
    )

    # Enforce config.caps in validate()
    ptxt = once(
        ptxt,
        " const a=AMT[name],raw=$(a.input).value.replace(/[,\\s]/g,''),n=amountOf(name),max=limits[name]===null?MAXV:Math.min(limits[name],MAXV),empty=raw==='';",
        " const capField=name==='deposit'?'max_deposit_units':name==='withdrawal'?'max_withdrawal_units':'max_payment_units';\n"
        " const cfgCap=Number(config?.caps?.[capField]||0);\n"
        " const capBound=cfgCap>0?Math.min(cfgCap,MAXV):MAXV;\n"
        " const a=AMT[name],raw=$(a.input).value.replace(/[,\\s]/g,''),n=amountOf(name),max=limits[name]===null?capBound:Math.min(limits[name],capBound),empty=raw==='';",
        "page.js validate caps",
    )

    # Replace flow-config fetch in step() with always-on keeper checkpoint wait loop.
    # A payment waits only when its own input note is not yet covered by checkpoint_lane_sequences
    # (parity with Rust aspis-pay R18); newer unrelated leaves in the pool do not block it.
    ptxt = once(
        ptxt,
        """  let settings={};if(!['identity','balance'].includes(name)){
   const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=${name}${dest?'&own=1':''}`,{cache:'no-store'});if(!r.ok)throw Error('flow configuration unavailable; retain profile');settings=await r.json();
  }
  const flowUi=['deposit','payment','withdrawal'].includes(name);if(flowUi){ui.begin(relayedMode&&(name==='payment'||name==='withdrawal')?name+'Relayed':name);view('progress');}""",
        """  const flowUi=['deposit','payment','withdrawal'].includes(name);if(flowUi){ui.begin(relayedMode&&(name==='payment'||name==='withdrawal')?name+'Relayed':name);view('progress');}
  let settings={};
  const fetchFlowSettings=async()=>{
   const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=${name}${dest?'&own=1':''}`,{cache:'no-store'});
   if(!r.ok)throw Error(r.status===429?'Too many requests; wait a moment and try again':'flow configuration unavailable');
   return r.json();
  };
  const needsCkpt=name==='payment'||name==='withdrawal';
  const ckptStart=performance.now();
  let ckptPolls=0,ckptWaited=false;
  if(!['identity','balance'].includes(name)){
   if(needsCkpt)ui.dispatch({t:'stage',id:'checkpoint',state:'active',note:'Checking always-on keeper checkpoint…'});
   while(true){
    ckptPolls++;
    settings=await fetchFlowSettings();
    const hasPrefix=settings.checkpoint!==undefined&&Array.isArray(settings.checkpoint_lane_sequences)&&Array.isArray(settings.events);
    if(!needsCkpt||!settings.waiting_for_checkpoint||hasPrefix)break;
    ckptWaited=true;
    const elapsed=(performance.now()-ckptStart)/1000;
    const uncov=Number(settings.uncheckpointed_leaves||0);
    ui.dispatch({t:'stage',id:'checkpoint',state:'active',note:`Waiting for always-on keeper (${uncov>0?uncov+' new leaf'+(uncov===1?'':'s')+' pending':'syncing'}, ${elapsed.toFixed(0)} s)…`});
    if(elapsed>60){const e=Error('Timed out waiting for a checkpoint covering this note; try again shortly');e.code='CHECKPOINT_PENDING';throw e;}
    await new Promise(res=>setTimeout(res,500));
   }
   if(needsCkpt){
    const ckptSeconds=(performance.now()-ckptStart)/1000;
    window.v2CheckpointWait={waited:ckptWaited,polls:ckptPolls,seconds:ckptSeconds,checkpoint:settings.checkpoint??null};
    ui.dispatch({t:'stage',id:'checkpoint',state:'done',seconds:ckptSeconds});
   }
  }""",
        "page.js checkpoint wait loop",
    )

    # Retry loop inside step() when the worker reports CHECKPOINT_PENDING for the chosen note
    ptxt = once(
        ptxt,
        """  const worker=new Worker('./worker.js?flow',{type:'module'});
  await new Promise((resolve,reject)=>{""",
        """  const runWorkerOnce=()=>new Promise((resolve,reject)=>{
   const worker=new Worker('./worker.js?flow',{type:'module'});""",
        "page.js wrap worker in retry helper",
    )
    ptxt = once(
        ptxt,
        """   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,funding_payer:stepFundingPayer,destination_pays:stepDestPays,run,role,amount,identity,destination:dest,self_submit:stepSelfSubmit,relayer:stepRelay?.base||null,relay_protocol:stepRelay?.protocol||null,kora_signer:stepRelay?.kora_signer||null,relay_paid_gateway:!!stepRelay?.paid_gateway,fees:stepRelay&&{payout:stepRelay.payout,transfer:stepRelay.transfer,withdrawal:stepRelay.withdrawal,deposit_sponsor:stepRelay.deposit_sponsor},recipient:rcp&&{owner:rcp.owner,view_public:rcp.view_public,xwing_public:rcp.xwing_public,address:rcp.address},rpc_destination_fallback:name==='withdrawal'&&(()=>{const e=$('#rpc-dest-optin');return !!e&&e.checked;})(),threads:params.get('threads')?Number(params.get('threads')):undefined,force_single:params.get('no_sab')==='1',config:{...settings,deployment:config.deployment},split:opts.split,test_fail_part:params.get('provider')==='test'&&params.get('split_fail_part')?Number(params.get('split_fail_part')):undefined});
  });""",
        """   worker.postMessage({op:'flow',coin:null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,funding_payer:stepFundingPayer,destination_pays:stepDestPays,run,role,amount,identity,destination:dest,self_submit:stepSelfSubmit,relayer:stepRelay?.base||null,relay_protocol:stepRelay?.protocol||null,kora_signer:stepRelay?.kora_signer||null,relay_paid_gateway:!!stepRelay?.paid_gateway,fees:stepRelay&&{payout:stepRelay.payout,transfer:stepRelay.transfer,withdrawal:stepRelay.withdrawal,deposit_sponsor:stepRelay.deposit_sponsor},recipient:rcp&&{owner:rcp.owner,view_public:rcp.view_public,xwing_public:rcp.xwing_public,address:rcp.address},rpc_destination_fallback:name==='withdrawal'&&(()=>{const e=$('#rpc-dest-optin');return !!e&&e.checked;})(),threads:params.get('threads')?Number(params.get('threads')):undefined,force_single:params.get('no_sab')==='1',config:{...settings,deployment:config.deployment,caps:config.caps||null},split:opts.split});
  });
  while(true){
   try{await runWorkerOnce();break;}
   catch(wErr){
    if(!needsCkpt||!/CHECKPOINT_PENDING/.test(String(wErr?.message||wErr)))throw wErr;
    ckptWaited=true;
    const elapsed=(performance.now()-ckptStart)/1000;
    if(elapsed>60){const e=Error('Timed out waiting for a checkpoint covering this note; try again shortly');e.code='CHECKPOINT_PENDING';throw e;}
    ui.dispatch({t:'stage',id:'checkpoint',state:'active',note:`Waiting for checkpoint covering this note (${elapsed.toFixed(0)} s)…`});
    await new Promise(res=>setTimeout(res,500));
    ckptPolls++;
    settings=await fetchFlowSettings();
    window.v2CheckpointWait={waited:ckptWaited,polls:ckptPolls,seconds:(performance.now()-ckptStart)/1000,checkpoint:settings.checkpoint??null};
   }
  }""",
        "page.js worker postMessage caps and own-note checkpoint retry",
    )

    # Replace connect handler for Devnet (Wallet-Standard) or Edgenet (in-page ML-DSA-44 + faucet)
    old_connect = """$('#connect').addEventListener('click',async()=>{
 if(preview){display=display||PREVIEW_DISPLAY;fakeAccounts();fillProfiles();return previewStep('identity');}
 const connectStart=performance.now();
 try{
  const response=await fetch('config.json',{cache:'no-store'});if(!response.ok)throw Error('runtime config unavailable');config=await response.json();validateEndpoint(config.endpoint);ui.setCluster({endpoint:config.endpoint,name:config.cluster||'localnet'});
  if(params.get('provider')==='test'){if(config.provider!=='test')throw Error('test provider not enabled');provider=await(await import('./provider-test.js')).testProvider({maxSignatures:role==='sender'?20:2});}else{provider=window.solflare;if(!provider)throw Error('Open this page with Solflare installed');}
  const connection=await provider.connect();connected=(connection?.publicKey||provider.publicKey)?.toBase58();if(!connected)throw Error('wallet account unavailable');"""

    if cluster == "devnet":
        new_connect = """const walletRegistry=createWalletRegistry(refreshDetectedWallets);
function refreshDetectedWallets(){
 const ws=walletRegistry.list();
 const sel=$('#wallet-select'),note=$('#wallet-detect-note');
 if(!sel||!note)return;
 if(ws.length>1){
  const cur=sel.value;
  sel.replaceChildren(...ws.map((w,i)=>opt(w.name,String(i))));
  if(cur&&Number(cur)<ws.length)sel.value=cur;
  sel.hidden=false;
  note.textContent=`${ws.length} wallets detected.`;
 }else if(ws.length===1){
  sel.hidden=true;
  note.textContent=`Detected: ${ws[0].name}.`;
 }else{
  sel.hidden=true;
  note.textContent='No Solana browser wallet detected yet. Install Solflare, Phantom, or any Wallet-Standard wallet set to Devnet.';
 }
}
refreshDetectedWallets();
setTimeout(refreshDetectedWallets,400);
$('#connect').addEventListener('click',async()=>{
 if(preview){display=display||PREVIEW_DISPLAY;fakeAccounts();fillProfiles();return previewStep('identity');}
 const connectStart=performance.now();
 try{
  const response=await fetch('config.json',{cache:'no-store'});if(!response.ok)throw Error('runtime config unavailable');config=await response.json();validateEndpoint(config.endpoint);ui.setCluster({endpoint:config.endpoint,name:config.cluster||'devnet'});
  const ws=walletRegistry.list();
  if(!ws.length)throw Error('No Solana browser wallet detected. Install Solflare, Phantom, or any Wallet-Standard wallet set to Devnet.');
  const sel=$('#wallet-select');
  const idx=sel&&!sel.hidden?Number(sel.value)||0:0;
  provider=ws[idx]||ws[0];
  const connection=await provider.connect();connected=(connection?.publicKey||provider.publicKey)?.toBase58();if(!connected)throw Error('wallet account unavailable');"""
    else:
        new_connect = """function setupEdgenetFaucet(){
 const addrEl=$('#edgenet-addr'),copyBtn=$('#copy-edgenet-addr'),faucetBtn=$('#faucet-btn'),fstatus=$('#faucet-status');
 if(addrEl)addrEl.textContent=connected;
 if(copyBtn)copyBtn.onclick=async()=>{
  try{await navigator.clipboard.writeText(connected);fstatus.textContent='Address copied.';}
  catch{fstatus.textContent=connected;}
 };
 if(faucetBtn)faucetBtn.onclick=async()=>{
  faucetBtn.disabled=true;fstatus.textContent='Requesting 0.100 Edgenet SOL (ML-DSA-44 transfer)…';
  try{
   const r=await fetch('./faucet',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({address:connected})});
   const j=await r.json().catch(()=>({error:`HTTP ${r.status}`}));
   if(!r.ok)throw Error(j.error||`Faucet returned ${r.status}`);
   window.v2FaucetResult=j;
   const a=document.createElement('a');
   a.href=explorerUrl(j.signature,{endpoint:config.endpoint,name:'edgenet'});
   a.target='_blank';a.rel='noopener';a.textContent=`View tx (${short(j.signature)})`;
   fstatus.replaceChildren(`Sent ${(Number(j.lamports)/1e9).toFixed(3)} Edgenet SOL · `,a);
   await depositLimit();
  }catch(err){
   fstatus.textContent=`Faucet: ${err.message}`;
  }finally{
   faucetBtn.disabled=false;
  }
 };
}
$('#connect').addEventListener('click',async()=>{
 if(preview){display=display||PREVIEW_DISPLAY;fakeAccounts();fillProfiles();return previewStep('identity');}
 const connectStart=performance.now();
 try{
  const response=await fetch('config.json',{cache:'no-store'});if(!response.ok)throw Error('runtime config unavailable');config=await response.json();validateEndpoint(config.endpoint);ui.setCluster({endpoint:config.endpoint,name:config.cluster||'edgenet'});
  provider=await createEdgenetProvider();
  const connection=await provider.connect();connected=(connection?.publicKey||provider.publicKey)?.toBase58();if(!connected)throw Error('wallet account unavailable');
  setupEdgenetFaucet();"""

    ptxt = once(ptxt, old_connect, new_connect, "page.js connect handler")

    # Remove params.get('provider')==='test' check in migrateToNewWallet
    ptxt = once(
        ptxt,
        " if(params.get('provider')!=='test'&&!confirm('Write down the 24 words shown in the box, then press OK. The wallet is only saved after you confirm.'))return;",
        " if(!confirm('Write down the 24 words shown in the box, then press OK. The wallet is only saved after you confirm.'))return;",
        "page.js migrate confirm",
    )

    pg.write_text(ptxt)
    print(f"public_demo_overlay.py: applied cleanly for {cluster} in {web_dir}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("web_dir", type=Path)
    ap.add_argument("--cluster", choices=("devnet", "edgenet"), required=True)
    ap.add_argument("--wasm-integrity", default=None)
    args = ap.parse_args()
    apply(args.web_dir, args.cluster, wasm_integrity=args.wasm_integrity)


if __name__ == "__main__":
    main()
