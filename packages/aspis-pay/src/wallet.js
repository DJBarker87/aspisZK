// AspisWallet: the public API. Every network step (sync, deposit, pay, withdraw) runs the browser
// wallet's flow worker (wallet/flow-worker.js on devnet, wallet-edgenet/flow-worker.js on Edgenet)
// in a fresh worker, as the browser wallet page does, with the SDK supplying what the page and its
// demo server supply there: keys, the payment anchor (checkpoint + pool events), the chosen relayer
// and fees, and signatures from an external signer.
import {loadWasm, isNode, nodeBuiltin} from './wasm.js';
import {runStep} from './engine.js';
import {openKv} from './kv.js';
import {makeRpc} from './rpc.js';
import {PoolAnchor} from './anchor.js';
import {chooseRelayer, defaultRelayers, checkMaxRelayerFee, DEFAULT_MAX_RELAYER_FEE, parseRelayerList} from './relayers.js';
import {normalizeSigner, signedView} from './signers.js';
import {verifyDestinationPays} from './checks.js';
import {devnet, workerDeployment, isEdgenetDeployment, NATIVE_SOL_MINT} from './deployments.js';
import {AspisError, CheckpointPendingError, DepositLimitError, NoRelayerError, RelayerFeeTooHighError} from './errors.js';
import {checkedDeposit, checkedSigned, hex, unhex, un58} from '../wallet/ordinary.js';

/** Fixed message of the "Solana wallet + password" seed mode (wallet/keys.js in the browser wallet). */
export const PASSWORD_MODE_MESSAGE = 'Aspis key derivation\nSite: aspis.djbmaths.uk\nVersion: 2\nOnly sign this on aspis.djbmaths.uk.';
const MAX_FUND_LAMPORTS = 600_000_000;

const toUnits = (v, what = 'amount') => {
  const n = typeof v === 'bigint' ? Number(v) : v;
  if (!Number.isSafeInteger(n) || n < 1 || n >= 2 ** 30) throw new AspisError(`${what} must be a whole number of pool units from 1 to 2^30-1`, 'AMOUNT');
  return n;
};

function progressMapper(onProgress, op) {
  if (!onProgress) return () => {};
  let total = 0, uploaded = 0;
  const emit = e => { try { onProgress({op, ...e}); } catch {} };
  return msg => {
    if (msg.phase) return emit({stage: msg.phase});
    if (msg.balance_progress) return emit({stage: 'scan', message: msg.balance_progress});
    const u = msg.ui;
    if (!u) return;
    if (u.t === 'stage') emit({stage: {prove: 'proving', request: 'submit', balance: 'scan', settle: 'settle', sign: 'sign'}[u.id] || u.id, state: u.state, seconds: u.seconds});
    else if (u.t === 'plan' && u.id === 'upload') { total += u.add || 0; emit({stage: 'upload', uploaded, total}); }
    else if (u.t === 'tx') {
      if (u.id === 'upload' && u.state === 'confirmed') { uploaded++; emit({stage: 'upload', uploaded, total, signature: u.sig}); }
      else emit({stage: u.id === 'verify' ? 'settle' : u.id, state: u.state, signature: u.sig});
    }
  };
}

async function ordinaryFor(variant) {
  if (variant === 'edgenet') return import('../wallet-edgenet/ordinary.js');
  return {checkedDeposit, checkedSigned};
}

export class AspisWallet {
  #master; #identity; #watchKey;
  constructor(o) {
    this.deployment = o.deployment;
    this._isEdgenet = isEdgenetDeployment(o.deployment);
    this._variant = this._isEdgenet ? 'edgenet' : 'devnet';
    this.storage = o.storage;
    this.#master = o.master ?? null;
    this.#watchKey = o.watchKey ?? null;
    this.#identity = o.identity;
    this.rpc = makeRpc(o.rpcUrl);
    this._rpcUrl = o.rpcUrl;
    this.kv = o.kv;
    this.maxRelayerFee = o.maxRelayerFee;
    this.depositLimitsMode = o.depositLimits || 'auto';
    this.readDestinationFromRpc = !!o.readDestinationFromRpc;
    this.checkpointWaitMs = o.checkpointWaitMs;
    this.onProgress = o.onProgress || null;
    this.anchor = new PoolAnchor({rpc: this.rpc, deployment: this.deployment, cache: this.kv});
    this.run = 'sdk-' + this.#identity.owner.slice(0, 16);
    this._lastSync = null;
    this._recovered = false;
  }

  /**
   * Create or restore a wallet.
   * seed: {mode:'random'} | {mode:'phrase', phrase} | {mode:'password', signer, password} | {mode:'viewingKey', key}
   * Returns {wallet, backupPhrase} (backupPhrase only for mode 'random'; show it once).
   */
  static async create({deployment = devnet.sol, rpcUrl, storage, seed = {mode: 'random'}, maxRelayerFee = DEFAULT_MAX_RELAYER_FEE, depositLimits = 'auto', relayers, readDestinationFromRpc = false, checkpointWaitMs = 60_000, onProgress} = {}) {
    if (!['auto', 'on', 'off'].includes(depositLimits)) throw new AspisError(`invalid depositLimits ${depositLimits}: expected 'auto', 'on', or 'off'`, 'CONFIG');
    if (!rpcUrl) throw new AspisError('rpcUrl is required', 'CONFIG');
    const u = new URL(rpcUrl);
    if (u.username || u.password || !(u.protocol === 'https:' || (u.protocol === 'http:' && ['127.0.0.1', 'localhost', '[::1]'].includes(u.hostname)))) throw new AspisError('rpcUrl must be HTTPS (or loopback HTTP)', 'CONFIG');
    const isEdgenet = isEdgenetDeployment(deployment);
    const variant = isEdgenet ? 'edgenet' : 'devnet';
    if (isNode && !storage) throw new AspisError('storage (a directory path) is required in Node.js', 'CONFIG');
    checkMaxRelayerFee(maxRelayerFee);
    const w = await loadWasm(variant);
    const d = deployment;
    let master = null, watchKey = null, identity, backupPhrase;
    switch (seed.mode) {
      case 'random': master = w.keys_new_master(); backupPhrase = w.keys_phrase_from_master(master); break;
      case 'phrase': master = w.keys_master_from_phrase(String(seed.phrase || '').trim()); break;
      case 'password': {
        if (isEdgenet) throw new AspisError('password seed mode needs deterministic Ed25519 signatures and is not available on Edgenet; use random, phrase or viewingKey', 'CONFIG');
        const s = normalizeSigner(seed.signer);
        if (!s.signMessage) throw new AspisError('password mode needs a signer with signMessage', 'SIGNER_INVALID');
        if (!w.keys_passphrase_ok(seed.password || '')) throw new AspisError('password must be at least five different words from the BIP-39 list (AspisWallet.generatePassword())', 'PASSWORD');
        const msg = new TextEncoder().encode(PASSWORD_MODE_MESSAGE);
        const sig1 = Uint8Array.from(await s.signMessage(msg)), sig2 = Uint8Array.from(await s.signMessage(msg));
        if (sig1.length !== 64 || !w.bridge_verify(s.address, msg, sig1)) throw new AspisError('signature invalid', 'SIGNER_INVALID');
        if (hex(sig1) !== hex(sig2)) throw new AspisError('signer is not deterministic; password mode needs deterministic Ed25519 signatures', 'SIGNER_INVALID');
        master = w.keys_master_password(hex(sig1), seed.password, hex(Uint8Array.from(un58(s.address))));
        break;
      }
      case 'viewingKey': watchKey = String(seed.key || '').trim(); break;
      default: throw new AspisError(`unknown seed mode ${seed.mode}`, 'CONFIG');
    }
    if (master) identity = JSON.parse(w.keys_identity_split(w.keys_account_master(master, 0), d.pool_account, d.domain, 0));
    else {
      identity = JSON.parse(w.keys_identity_watch_split(watchKey, d.pool_account, d.domain, 0));
      if (!identity.vk && !identity.ivk) identity.vk = watchKey;
    }
    const kv = await openKv(storage, d.pool_account + ':' + identity.owner.slice(0, 16));
    if (relayers) await kv.set('relayers', parseRelayerList(relayers).urls);
    const wallet = new AspisWallet({deployment: d, storage, master: master ? w.keys_account_master(master, 0) : null, watchKey, identity, rpcUrl, kv, maxRelayerFee, depositLimits, readDestinationFromRpc, checkpointWaitMs, onProgress});
    return {wallet, backupPhrase};
  }

  /** Same as create() with an existing seed (phrase, password or viewing key). */
  static async restore(opts) { return (await AspisWallet.create(opts)).wallet; }

  /** A random password of `words` BIP-39 words for the password seed mode. */
  static async generatePassword(words = 6) { return (await loadWasm('devnet')).keys_generate_passphrase(words); }

  get watchOnly() { return !!this.#watchKey; }
  get cluster() { return this.deployment.cluster; }

  // ----- addresses and keys -----
  address() { return this.#identity.address; }
  async newAddress() {
    if (this.#watchKey) {
      const w = await loadWasm(this._variant);
      const k = (await this.kv.get('issue-next')) || 0;
      const r = JSON.parse(w.keys_issue_address_split(this.#watchKey, this.deployment.pool_account, this.deployment.domain, k));
      await this.kv.set('issue-next', k + 1);
      return {index: k, address: r.address, fingerprint: r.fingerprint};
    }
    return await this.#step('new-address', {});
  }
  async exportFullViewingKey() { this.#spending(); return (await loadWasm(this._variant)).keys_export_fvk_split(this.#master, this.deployment.pool_account, this.deployment.domain); }
  async exportIncomingViewingKey({owners = 64, issue = 64} = {}) { this.#spending(); return (await loadWasm(this._variant)).keys_export_ivk_split(this.#master, this.deployment.pool_account, this.deployment.domain, owners, issue); }

  // ----- relayers -----
  async relayers() { return (await this.kv.get('relayers')) || defaultRelayers(this.deployment.cluster); }
  async setRelayers(urls) { const r = parseRelayerList(urls); if (r.invalid.length) throw new AspisError(`invalid relayer URL(s): ${r.invalid.join(', ')}`, 'CONFIG'); await this.kv.set('relayers', r.urls); return r.urls; }
  async resetDefaultRelayers() { await this.kv.set('relayers', null); return this.relayers(); }

  // ----- sync, balance, history -----
  async sync({onProgress} = {}) {
    const r = await this.#step('balance', {}, {onEvent: progressMapper(onProgress || this.onProgress, 'sync')});
    this._lastSync = r;
    return this.#balanceFrom(r);
  }
  async balance() { if (!this._lastSync) await this.sync(); return this.#balanceFrom(this._lastSync); }
  async history() { if (!this._lastSync) await this.sync(); return this._lastSync.history || {incoming: [], outgoing: []}; }
  #balanceFrom(r) {
    const disp = r.balance || {};
    const t = (disp.totals || []).find(x => Number(x.asset) === Number(this.deployment.asset_id));
    const notes = (disp.notes || []).map(n => ({value: n.value, status: n.status, commitment: n.commitment ?? null}));
    const spendable = notes.filter(n => n.status === 'unspent');
    return {units: BigInt(t?.value ?? 0), unit: this.deployment.unit, notes: spendable, allNotes: notes, warnings: disp.warnings || [], throughSlot: disp.through_slot ?? null};
  }

  // ----- deposit -----
  /** Inspect the deployed Pool's deposit-limits capability, active caps, and vault balance. */
  async depositLimits({mode} = {}) {
    const m = mode ?? this.depositLimitsMode;
    if (!['auto', 'on', 'off'].includes(m)) throw new AspisError(`invalid depositLimits ${m}: expected 'auto', 'on', or 'off'`, 'CONFIG');
    return this.#step('deposit-limits', {deposit_limits_mode: m});
  }

  /** Deposit `amount` units from the signer's account (SOL) or its token account (SPL). */
  async deposit({amount, signer, feePayer, cosigner, sourceTokenAccount, laneId, depositLimits, onProgress} = {}) {
    this.#spending();
    const limitsMode = depositLimits ?? this.depositLimitsMode;
    if (!['auto', 'on', 'off'].includes(limitsMode)) throw new AspisError(`invalid depositLimits ${limitsMode}: expected 'auto', 'on', or 'off'`, 'CONFIG');
    const s = normalizeSigner(signer);
    const units = toUnits(amount);
    const native = this.deployment.mint === NATIVE_SOL_MINT;
    let source = s.address, config = {source: s.address};
    let extraStep = {}, closeCosigner = null;
    if (!native) {
      source = sourceTokenAccount || await this.#tokenAccountOf(s.address);
      config.source_token_account = source;
      if (cosigner) {
        const base = String(cosigner).replace(/\/+$/, '');
        const r = await fetch(base + '/fees');
        if (!r.ok) throw new AspisError(`cosigner /fees returned HTTP ${r.status}`, 'SPL');
        const info = await r.json();
        if (!info.deposit_sponsor) throw new AspisError('cosigner /fees did not advertise deposit_sponsor', 'SPL');
        if (info.deposit_sponsor === s.address) throw new AspisError('deposit sponsor must differ from the SPL token owner (source_authority must be readonly)', 'SPL');
        extraStep = {relayer: base, fees: {deposit_sponsor: info.deposit_sponsor}};
      } else if (feePayer) {
        const fp = normalizeSigner(feePayer);
        if (fp.address === s.address) throw new AspisError('SPL deposit feePayer must differ from signer (aspis-pool requires source_authority to be readonly)', 'SPL');
        if (!isNode) throw new AspisError('browser SPL deposits require a cosigner URL (cosigner_v2)', 'SPL');
        const http = await nodeBuiltin('http');
        const srv = http.createServer(async (req, res) => {
          if (req.method !== 'POST' || req.url !== '/cosign-deposit') { res.writeHead(404); return res.end(); }
          try {
            const chunks = [];
            for await (const c of req) chunks.push(c);
            const body = JSON.parse(Buffer.concat(chunks).toString('utf8'));
            const msg = unhex(body.message);
            const out = await fp.sign(msg);
            const sig = out.signatures[0];
            if (!sig) throw new Error('feePayer returned no signature');
            res.writeHead(200, {'Content-Type': 'application/json'});
            res.end(JSON.stringify({signature: hex(sig)}));
          } catch (e) {
            res.writeHead(400, {'Content-Type': 'application/json'});
            res.end(JSON.stringify({error: String(e?.message || e)}));
          }
        });
        await new Promise(r => srv.listen(0, '127.0.0.1', r));
        closeCosigner = () => new Promise(r => srv.close(r));
        extraStep = {relayer: `http://127.0.0.1:${srv.address().port}`, fees: {deposit_sponsor: fp.address}};
      } else {
        throw new AspisError('SPL deposits require a separate feePayer signer (Node.js) or cosigner URL because aspis-pool requires the token owner to be readonly', 'SPL');
      }
    }
    const w = await loadWasm(this._variant);
    const ord = await ordinaryFor(this._variant);
    const wantFormat = this._isEdgenet ? 'v2' : 'v0';
    const onApproval = this.#approver(s, a => {
      if (a.kind !== 'deposit' || a.value !== units || a.source !== source || a.format !== wantFormat || a.connected !== s.address) throw new AspisError('deposit terms changed', 'APPROVAL');
    }, (view, expected) => this._isEdgenet
      ? ord.checkedDeposit(view, expected, s.address, w.bridge_verify, w.bridge_txid)
      : ord.checkedDeposit(view, expected, s.address, w.bridge_verify));
    try {
      const r = await this.#step('deposit', {amount: units, connected: s.address, config, deposit_limits_mode: limitsMode, ...extraStep, ...(laneId !== undefined ? {lane_id: laneId} : {})}, {onEvent: progressMapper(onProgress || this.onProgress, 'deposit'), onApproval});
      return {signature: r.signature, units, lane: r.lane, computeUnits: r.compute_units ?? null, commitment: r.commitment, ...(r.format ? {format: r.format} : {}), ...(r.wire_bytes ? {wireBytes: r.wire_bytes} : {})};
    } catch (err) {
      const msg = String(err?.message || err);
      if (/deposit not sent:|deposit refused:|deposits to this pool are paused|maximum single deposit|above its total cap|above its cap|deposit-limits account|4153204[0-3]|109596678[4-7]/i.test(msg)) {
        throw new DepositLimitError(msg);
      }
      throw err;
    } finally {
      if (closeCosigner) await closeCosigner();
    }
  }

  // ----- pay -----
  /**
   * Private transfer to an Aspis address. submission: 'automatic' (default: cheapest relayer under
   * maxRelayerFee; self-submission from `fallbackSigner` only if given and no relayer qualifies) or
   * 'self' (signer pays; its address becomes visible on chain).
   */
  async pay({to, amount, submission = 'automatic', signer, fallbackSigner, relayers, maxRelayerFee, allowSplit = true, onProgress} = {}) {
    this.#spending();
    const units = toUnits(amount);
    const w = await loadWasm(this._variant);
    const p = JSON.parse(w.pq_address_inspect(String(to || '')));
    if (!p.ok) throw new AspisError(`not an Aspis address (${p.code})`, 'ADDRESS');
    const recipient = {owner: p.owner, xwing_public: p.xwing_public, address: p.canonical};
    let sub;
    if (submission === 'self') sub = {self: normalizeSigner(signer)};
    else if (submission === 'automatic') {
      const c = await this.#relayerFor('payment', relayers, maxRelayerFee);
      if (c.relay) sub = {relay: c.relay};
      else if (fallbackSigner) sub = {self: normalizeSigner(fallbackSigner), fallback: c.error.code};
      else throw c.error;
    } else throw new AspisError(`unknown submission ${submission}`, 'CONFIG');
    return this.#spend('payment', {
      units, recipient, to: recipient.address, sub, allowSplit, onProgress,
      onBgCleanup: bg => {
        if (bg?.kind === 'self-recover') {
          const t = setTimeout(() => { this.recoverSessions().catch(() => {}); }, 20);
          t.unref?.();
        }
      },
    });
  }

  // ----- withdraw -----
  /**
   * Withdraw `amount` units to a Solana address. mode: 'automatic' (default; relayer only, never
   * self-submits), 'destinationPays' (signer must be the destination; it funds its own fees and
   * temporary rent), 'payFromWallet' (signer pays; requires acknowledgeLinkage: true because the
   * payer becomes publicly linked to the destination).
   */
  async withdraw({to, amount, mode = 'automatic', signer, acknowledgeLinkage = false, relayers, maxRelayerFee, allowSplit = true, onProgress} = {}) {
    this.#spending();
    const units = toUnits(amount);
    let sub;
    if (mode === 'automatic') {
      const c = await this.#relayerFor('withdrawal', relayers, maxRelayerFee);
      if (!c.relay) { c.error.message += "; withdrawals never fall back to self-submission: retry later or choose mode 'destinationPays' or 'payFromWallet'"; throw c.error; }
      sub = {relay: c.relay};
    } else if (mode === 'destinationPays') {
      const s = normalizeSigner(signer);
      if (s.address !== to) throw new AspisError('destinationPays needs the destination account as signer', 'SIGNER_INVALID');
      sub = {self: s, destinationPays: true};
    } else if (mode === 'payFromWallet') {
      if (acknowledgeLinkage !== true) throw new AspisError("payFromWallet links the paying account to the destination on chain; pass acknowledgeLinkage: true to proceed", 'LINKAGE_NOT_ACKNOWLEDGED');
      const s = normalizeSigner(signer);
      sub = {self: s, destinationPays: s.address === to};
    } else throw new AspisError(`unknown withdraw mode ${mode}`, 'CONFIG');
    const native = this.deployment.mint === NATIVE_SOL_MINT;
    const before = sub.destinationPays && native ? (await this.rpc('getBalance', [to, {commitment: 'confirmed'}])).value : null;
    let deferredSelfRecover = false;
    const r = await this.#spend('withdrawal', {units, destination: {owner: to}, to, sub, allowSplit, onProgress, onBgCleanup: bg => { if (bg?.kind === 'self-recover') deferredSelfRecover = true; }});
    if (sub.destinationPays && native) {
      const after = (await this.rpc('getBalance', [to, {commitment: 'confirmed'}])).value;
      const last = r.parts.at(-1);
      if (r.parts.length === 1) r.destinationCheck = await verifyDestinationPays({destination: to, amountLamports: units * this.deployment.unit, before, after, outcome: last.raw, getTx: sig => this.#tx(sig)});
    }
    for (const p of r.parts) delete p.raw;
    if (deferredSelfRecover) {
      const t = setTimeout(() => { this.recoverSessions().catch(() => {}); }, 20);
      t.unref?.();
    }
    return r;
  }

  /** Close and sweep a self-submission session left funded by an interrupted payment (runs automatically before spends). */
  async recoverSessions() { this.#spending(); const r = await this.#step('recover-session', {}); this._recovered = true; return r; }

  // ----- internals -----
  #spending() { if (!this.#master) throw new AspisError('this watch-only wallet cannot spend, deposit or export keys', 'WATCH_ONLY'); }

  async #relayerFor(kind, relayers, maxRelayerFee) {
    const list = relayers ? parseRelayerList(relayers).urls : await this.relayers();
    const cap = checkMaxRelayerFee(maxRelayerFee ?? this.maxRelayerFee);
    return chooseRelayer({relayers: list, kind, assetId: this.deployment.asset_id, maxRelayerFee: cap});
  }

  async #tokenAccountOf(owner) {
    const r = await this.rpc('getTokenAccountsByOwner', [owner, {mint: this.deployment.mint}, {encoding: 'jsonParsed', commitment: 'confirmed'}]);
    const best = (r.value || []).sort((a, b) => Number(b.account.data.parsed.info.tokenAmount.amount) - Number(a.account.data.parsed.info.tokenAmount.amount))[0];
    if (!best) throw new AspisError('no token account of the pool mint for this signer; pass sourceTokenAccount', 'SPL');
    return best.pubkey;
  }

  async #tx(sig) {
    const maxVer = this._isEdgenet ? 2 : 1;
    for (let i = 0; i < 40; i++) {
      const t = await this.rpc('getTransaction', [sig, {encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: maxVer}]);
      if (t) return t;
      await new Promise(r => setTimeout(r, 200));
    }
    return null;
  }

  #approver(signer, checkTerms, check) {
    let used = 0;
    return async a => {
      if (++used !== 1) throw new AspisError('second signature request refused', 'APPROVAL');
      checkTerms(a);
      const expected = unhex(a.message);
      const out = await signer.sign(expected);
      return {...check(signedView(out.message, out.signatures), expected), provider_signatures: 1};
    };
  }

  #fundApprover(s) {
    return (async () => {
      const w = await loadWasm(this._variant);
      const ord = await ordinaryFor(this._variant);
      const wantFormat = this._isEdgenet ? 'v2' : 'v0';
      return this.#approver(s, a => {
        if (a.kind !== 'self-submit-fund' || a.format !== wantFormat || a.funding_payer !== s.address || !(a.lamports > 0 && a.lamports <= MAX_FUND_LAMPORTS)) throw new AspisError('self-submission funding terms invalid', 'APPROVAL');
      }, (view, expected) => ({
        ...(this._isEdgenet
          ? ord.checkedSigned(view, expected, s.address, w.bridge_verify, w.bridge_txid)
          : ord.checkedSigned(view, expected, s.address, w.bridge_verify)),
        funding_payer: s.address, message: hex(expected),
      }));
    })();
  }

  async #spend(kind, {units, recipient, destination, to, sub, allowSplit, onProgress, onBgCleanup}) {
    if (sub.self && !this._recovered) { try { await this.recoverSessions(); } catch { /* reported on the next call */ } }
    const relay = sub.relay;
    const fees = relay ? {payout: relay.payout, transfer: relay.transfer, withdrawal: relay.withdrawal, deposit_sponsor: relay.deposit_sponsor} : {payout: null, transfer: 0, withdrawal: 0};
    const common = {
      ...(relay ? {relayer: relay.base, relay_protocol: relay.protocol, kora_signer: relay.kora_signer, relay_paid_gateway: !!relay.paid_gateway} : {relayer: null, self_submit: true, funding_payer: sub.self.address, destination_pays: !!sub.destinationPays}),
      connected: sub.self ? sub.self.address : '11111111111111111111111111111111',
      fees,
      rpc_destination_fallback: kind === 'withdrawal' && this.readDestinationFromRpc,
      ...(recipient ? {recipient} : {}),
      ...(destination ? {destination} : {}),
    };
    const emit = progressMapper(onProgress || this.onProgress, kind === 'payment' ? 'pay' : 'withdraw');
    let parts = [{amount: units, split: null}];
    if (allowSplit) {
      const plan = await this.#step('plan', {...common, kind, amount: units, to: String(to).slice(0, 64)}, {onEvent: emit});
      if (plan.split) parts = plan.split.parts.filter(p => p.state !== 'settled').map(p => ({amount: p.amount, split: {plan_id: plan.split.id, index: p.part - 1}}));
    }
    const w = await loadWasm(this._variant);
    const feeUnits = relay ? (kind === 'payment' ? relay.transfer : relay.withdrawal) : 0;
    if (!this._lastSync) { try { await this.sync(); } catch {} }
    const results = [];
    for (const part of parts) {
      const t0 = Date.now();
      const deadline = t0 + this.checkpointWaitMs;
      let cp, r;
      for (;;) {
        const stNow = await this.anchor.state();
        const needCount = stNow.coveredLive ?? stNow.covered;
        let events = stNow.has ? await this.anchor.events(needCount) : [];
        let notePosition = null;
        if (stNow.has && events.length >= needCount && this._lastSync) {
          const spendable = this.#balanceFrom(this._lastSync).notes;
          const feasible = spendable.filter(n => n.value >= part.amount + feeUnits && n.commitment);
          if (feasible.length > 0) {
            const evJson = JSON.stringify(events);
            const positions = [];
            for (const n of feasible) {
              try { positions.push(JSON.parse(w.flow_note_position(evJson, this.deployment.asset_id, n.commitment))); } catch {}
            }
            if (positions.length === feasible.length) {
              // Wait until every feasible note (or the single note being spent) is covered, so the
              // worker's random note pick is guaranteed to be covered without waiting on other users.
              const uncovered = positions.find(pos => !(stNow.last[pos.lane] > pos.index));
              notePosition = uncovered || positions[0];
            }
          }
        }
        const remMs = Math.max(0, deadline - Date.now());
        cp = await this.anchor.waitForCheckpoint({waitMs: remMs, notePosition, onWait: e => emit({stage: 'checkpoint-wait', waitedMs: e.waitedMs})});
        const liveTotal = cp.coveredLive ?? cp.covered;
        events = await this.anchor.events(liveTotal);
        const anchorEvents = cp.ready
          ? events
          : JSON.parse(w.flow_anchor_events(JSON.stringify(events), JSON.stringify(cp.last)));
        const config = {source: common.connected, checkpoint: cp.checkpoint, checkpoint_lane_sequences: cp.last, events, anchor_events: anchorEvents, current_slot: cp.slot};
        const onApproval = sub.self ? await this.#fundApprover(sub.self) : async () => { throw new AspisError('unexpected signature request', 'APPROVAL'); };
        try {
          r = await this.#step(kind, {...common, amount: part.amount, config, ...(part.split ? {split: part.split} : {})}, {onEvent: emit, onApproval, onBgCleanup});
          break;
        } catch (err) {
          if (/CHECKPOINT_PENDING/.test(String(err?.message || err))) {
            const waited = Date.now() - t0;
            if (waited >= this.checkpointWaitMs) throw new CheckpointPendingError(waited);
            emit({stage: 'checkpoint-wait', waitedMs: waited});
            await new Promise(res => setTimeout(res, Math.min(500, Math.max(10, this.checkpointWaitMs - waited))));
            continue;
          }
          throw err;
        }
      }
      results.push({
        amount: part.amount,
        fee: relay ? (kind === 'payment' ? relay.transfer : relay.withdrawal) : 0,
        signature: r.verify_sig, computeUnits: r.verify_cu,
        proofBytes: r.proof_bytes, proofSeconds: r.proof_seconds, proverThreads: r.prover_threads,
        checkpointWaitMs: cp.waitedMs, seconds: (Date.now() - t0) / 1000,
        submittedBy: relay ? {relayer: relay.base, protocol: relay.protocol} : {selfSubmitted: true, payer: sub.self.address, destinationPays: !!sub.destinationPays},
        settlement: r.settlement, split: r.split || null, raw: r,
      });
    }
    return {kind, amount: units, to, parts: results, ...(sub.fallback ? {fallbackReason: sub.fallback} : {})};
  }

  async #step(step, extra, {onEvent, onApproval, onBgCleanup} = {}) {
    const data = {
      step, run: this.run, role: 'sender', endpoint: this._rpcUrl,
      identity: this.#identity,
      config: {deployment: workerDeployment(this.deployment)},
      ...extra,
    };
    data.config = {...(extra.config || {}), deployment: workerDeployment(this.deployment)};
    return runStep(data, {storageDir: this.storage, variant: this._variant, onEvent, onBgCleanup, onApproval: onApproval || (async () => { throw new AspisError('unexpected signature request', 'APPROVAL'); })});
  }
}

export {NoRelayerError, RelayerFeeTooHighError};
