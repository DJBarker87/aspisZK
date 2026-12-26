// Exercise the wallet's own reservation and recovery code. Only the file
// handles and SHA host are supplied here. All storage lives in this process.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRpcBridge} from '../wallet/web/rpc_bridge.js';
import {hex, le} from '../wallet/web/ordinary.js';

class MemoryFile {
  data = new Uint8Array();
  writes = 0;
  flushes = 0;
  getSize() { return this.data.length; }
  truncate(n) {
    const next = new Uint8Array(n);
    next.set(this.data.subarray(0, n));
    this.data = next;
  }
  read(buf, {at}) {
    const src = this.data.subarray(at, at + buf.length);
    buf.set(src);
    return src.length;
  }
  write(buf, {at}) {
    if (at + buf.length > this.getSize()) this.truncate(at + buf.length);
    this.data.set(buf, at);
    this.writes++;
    return buf.length;
  }
  flush() { this.flushes++; }
  close() {}
}

const nonces = new MemoryFile();
const files = new Map([['nonces.bin', nonces], ['ledger.jsonl', new MemoryFile()]]);
const directory = {
  getFileHandle(name) {
    assert(files.has(name));
    return {createSyncAccessHandle: () => files.get(name)};
  },
};
Object.defineProperty(globalThis, 'navigator', {value: {
  storage: {getDirectory: () => ({getDirectoryHandle: () => directory})},
}});
const hash = b => createHash('sha256').update(b).digest();
const open = () => createRpcBridge('https://offline.invalid', {hash}, '', 'capacity');
function statement(name) {
  const b = readFileSync(new URL('../b3replay/chain-fixtures/' + name + '.statement.bin', import.meta.url));
  assert.equal(b.length, 2037);
  return hex(hash(b));
}
const transfer = statement('step2_transfer_A_to_R_C1');
const withdrawal = statement('step3_withdrawal_C1_to_C2');
const reserve = (bridge, statement, i) => JSON.parse(bridge(JSON.stringify({
  op: 'reserve_nonce', statement, nonce: hex(le(i, 32)),
})));
function finish(bridge) {
  const {metrics} = bridge.finish();
  assert.equal(metrics.transactions_sent, 0);
  assert(metrics.calls.every(x => x.op === 'reserve_nonce'));
}

const capacity = 65536;
let bridge = await open();
for (let i = 1; i <= capacity; i++) {
  assert.deepEqual(reserve(bridge, transfer, i), {ok: true});
}
assert.equal(nonces.getSize(), capacity * 80);
assert.equal(nonces.writes, capacity);
assert.equal(nonces.flushes, capacity + 1);
const before = hash(nonces.data);
function full() {
  assert.deepEqual(reserve(bridge, transfer, 1), {ok: false});
  for (const s of [withdrawal, transfer]) {
    assert.deepEqual(reserve(bridge, s, capacity + 1), {error: 'Error: nonce capacity used up'});
  }
  assert.equal(nonces.writes, capacity);
  assert.equal(nonces.flushes, capacity + 1);
  assert.deepEqual(hash(nonces.data), before);
  finish(bridge);
}
full();
bridge = await open();
full();
console.log(JSON.stringify({transfer, withdrawal, records: nonces.writes,
  bytes: nonces.getSize(), sha256: hex(before), beforeAndAfterReopen: 'fresh refused, duplicate refused, unchanged'}));
