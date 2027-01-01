// Payment anchor: the checkpoint sequence and the pool's ordered event list that the browser wallet
// receives from its demo server (`/demo/flow-config`). The SDK reads both from the chain itself, with
// the same rules as the demo server and the CLI wallet:
//   - checkpoint: master ASM8 v5 (384 B), next sequence at 40, has-checkpoint flag at 49, eight
//     checkpointed lane sequences at 320; each ASPF24L1 v3 lane (928 B) has its live sequence at 80.
//     A payment needs has-checkpoint and live == checkpointed for all eight lanes; otherwise a keeper
//     has not yet checkpointed and the SDK waits (it does not publish checkpoints itself).
//   - events: the data of every top-level Pool instruction on the master that is an AS2D deposit or
//     a 433-byte ASQ24V01 settlement, oldest first; their number must equal the covered leaf count.
import {base58, un58, hex} from '../wallet/ordinary.js';
import {CheckpointPendingError, AspisError} from './errors.js';
import {isEdgenetDeployment} from './deployments.js';

const b64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const u64 = (b, at) => Number(new DataView(b.buffer, b.byteOffset + at, 8).getBigUint64(0, true));
const AS2D = [0x41, 0x53, 0x32, 0x44];
const ASQ = new TextEncoder().encode('ASQ24V01');
const startsWith = (b, p) => p.every((x, i) => b[i] === x);

export function parseMaster(raw) {
  if (raw.length !== 384 || raw[0] !== 0x41 || raw[1] !== 0x53 || raw[2] !== 0x4d || raw[3] !== 0x38 || raw[4] !== 5 || (raw[49] !== 0 && raw[49] !== 1)) throw new AspisError('master account layout', 'POOL');
  return {next: u64(raw, 40), has: raw[49] === 1, last: Array.from({length: 8}, (_, i) => u64(raw, 320 + 8 * i))};
}

export function parseLane(raw, i, masterBytes) {
  const magic = new TextDecoder().decode(raw.slice(0, 8));
  if (raw.length !== 928 || magic !== 'ASPF24L1' || raw[8] !== 3 || raw[9] !== i || hex(raw.slice(40, 72)) !== hex(masterBytes)) throw new AspisError(`lane ${i} layout`, 'POOL');
  return u64(raw, 80);
}

/** {ready, has, checkpoint, covered, coveredLive, live, last, covers} from raw master and lane bytes (pure; unit-tested). */
export function checkpointState(masterRaw, laneRaws, masterAddress) {
  const m = parseMaster(masterRaw);
  const mb = un58(masterAddress);
  const live = laneRaws.map((r, i) => parseLane(r, i, mb));
  const ready = m.has && live.every((s, i) => s === m.last[i]);
  const covered = m.last.reduce((a, b) => a + b, 0);
  const coveredLive = live.reduce((a, b) => a + b, 0);
  const covers = (lane, index) => m.has && Number.isInteger(lane) && lane >= 0 && lane < 8 && m.last[lane] > index;
  return {ready, has: m.has, checkpoint: m.next - 1, covered, coveredLive, live, last: m.last, covers};
}

/** Event payloads (hex) of one transaction, in instruction order (pure; unit-tested). */
export function txEvents(tx, pool, master) {
  if (!tx || tx.meta?.err !== null) return [];
  const m = tx.transaction.message;
  const keys = [...m.accountKeys, ...(tx.meta?.loadedAddresses?.writable || []), ...(tx.meta?.loadedAddresses?.readonly || [])];
  const out = [];
  for (const ix of m.instructions) {
    if (keys[ix.programIdIndex] !== pool || keys[ix.accounts[0]] !== master) continue;
    const d = un58(ix.data);
    if (startsWith(d, AS2D) || (d.length === 433 && startsWith(d, ASQ))) out.push(hex(d));
  }
  return out;
}

export class PoolAnchor {
  constructor({rpc, deployment, cache}) {
    this.rpc = rpc; this.d = deployment; this.cache = cache;
    this.lanes = null;
  }
  async laneAddresses() {
    if (this.lanes) return this.lanes;
    if (Array.isArray(this.d.lanes) && this.d.lanes.length === 8) return (this.lanes = [...this.d.lanes]);
    const rows = await this.rpc('getProgramAccounts', [this.d.pool, {encoding: 'base64', commitment: 'confirmed', filters: [{dataSize: 928}, {memcmp: {offset: 40, bytes: this.d.pool_account}}]}]);
    const byIndex = new Map(rows.map(r => [b64(r.account.data[0])[9], r.pubkey]));
    const lanes = Array.from({length: 8}, (_, i) => byIndex.get(i));
    if (lanes.some(x => !x)) throw new AspisError('pool lanes not found', 'POOL');
    return (this.lanes = lanes);
  }
  async state() {
    const lanes = await this.laneAddresses();
    const res = await this.rpc('getMultipleAccounts', [[this.d.pool_account, ...lanes], {encoding: 'base64', commitment: 'confirmed'}]);
    const v = res.value;
    if (v.length !== 9 || v.some(a => !a || a.owner !== this.d.pool)) throw new AspisError('pool accounts missing', 'POOL');
    return {...checkpointState(b64(v[0].data[0]), v.slice(1).map(a => b64(a.data[0])), this.d.pool_account), slot: res.context?.slot ?? 0};
  }
  /**
   * Wait until the latest checkpoint covers `notePosition` (`{lane, index}`), or every lane when
   * `notePosition` is omitted. Newer unrelated pool notes do not block a payment whose own note is
   * already covered. Throws `CheckpointPendingError` after `waitMs`.
   */
  async waitForCheckpoint({waitMs = 60_000, intervalMs = 1_000, notePosition = null, onWait} = {}) {
    const t0 = Date.now();
    for (;;) {
      const s = await this.state();
      const met = notePosition
        ? (typeof s.covers === 'function' ? s.covers(notePosition.lane, notePosition.index) : (s.has !== false && Array.isArray(s.last) && s.last[notePosition.lane] > notePosition.index))
        : s.ready;
      if (met) return {...s, waitedMs: Date.now() - t0};
      const waited = Date.now() - t0;
      if (waited >= waitMs) throw new CheckpointPendingError(waited);
      try { onWait?.({waitedMs: waited, live: s.live, checkpointed: s.last}); } catch {}
      await new Promise(r => setTimeout(r, Math.min(intervalMs, Math.max(10, waitMs - waited))));
    }
  }
  /** All events, oldest first, until their number reaches `covered`. Cached between calls. */
  async events(covered) {
    const ck = `events:${this.d.pool}:${this.d.pool_account}`;
    let c = (await this.cache.get(ck)) || {events: [], newest: null};
    if (c.events.length >= covered) return c.events.slice(0, covered);
    for (let attempt = 0; attempt < 6; attempt++) {
      const rows = [];
      let before = null;
      for (;;) {
        const opts = {limit: 1000, commitment: 'confirmed', ...(c.newest ? {until: c.newest} : {}), ...(before ? {before} : {})};
        const page = await this.rpc('getSignaturesForAddress', [this.d.pool_account, opts]);
        rows.push(...page);
        if (page.length < 1000) break;
        before = page.at(-1).signature;
      }
      const maxVer = isEdgenetDeployment(this.d) ? 2 : 1;
      for (const row of rows.reverse()) {
        if (row.err !== null) continue;
        const tx = await this.rpc('getTransaction', [row.signature, {encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: maxVer}]);
        if (!tx) break;
        c.events.push(...txEvents(tx, this.d.pool, this.d.pool_account));
        c.newest = row.signature;
      }
      await this.cache.set(ck, c);
      if (c.events.length >= covered) return c.events.slice(0, covered);
      await new Promise(r => setTimeout(r, 1000));
    }
    throw new AspisError(`pool history incomplete: ${c.events.length} of ${covered} events`, 'POOL');
  }
  /** Oldest successful master transaction (the pool creation). */
  async creationSignature() {
    let before = null, oldest = null;
    for (;;) {
      const page = await this.rpc('getSignaturesForAddress', [this.d.pool_account, {limit: 1000, commitment: 'finalized', ...(before ? {before} : {})}]);
      for (const r of page) if (r.err === null) oldest = r.signature;
      if (page.length < 1000) return oldest;
      before = page.at(-1).signature;
    }
  }
}

export {base58};
