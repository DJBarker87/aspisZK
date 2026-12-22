// Run from a directory containing the pinned nonce.js and ordinary.js.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import test from 'node:test';

const hash = data => createHash('sha256').update(data).digest();
const manifest = readFileSync(new URL('../pin8/client.sha256', import.meta.url), 'utf8');
for (const file of ['nonce.js', 'ordinary.js']) {
  const digest = hash(readFileSync(file)).toString('hex');
  assert.ok(manifest.split('\n').includes(digest + '  v2-browser-wallet/web/' + file));
}
const {openNonces} = await import(pathToFileURL('nonce.js'));
const statement = name => hash(readFileSync(
  new URL('../b3replay/chain-fixtures/' + name + '.statement.bin', import.meta.url)));
const d = statement('step2_transfer_A_to_R_C1');
const other = statement('step3_withdrawal_C1_to_C2');
const s = Buffer.alloc(32, 42);
const t = hash(Buffer.concat([Buffer.from('UNPROVED:V2:F5W24:RETRY'), s, Buffer.of(1)]));

class File {
  bytes = Buffer.alloc(0);
  getSize() { return this.bytes.length; }
  truncate(n) { this.bytes = this.bytes.subarray(0,n); }
  read(dest,{at}) { return this.bytes.copy(dest,0,at,at+dest.length); }
  write(src,{at}) {
    assert.equal(at,this.getSize());
    this.bytes = Buffer.concat([this.bytes,src]);
    return src.length;
  }
  flush() {}
  close() {}
}
function store() {
  const files = new Map();
  const dir = {getFileHandle(name) {
    if (!files.has(name)) files.set(name,new File());
    return {createSyncAccessHandle:()=>files.get(name)};
  }};
  return {open:()=>openNonces(dir,{hash},new Set()),
          log:()=>Buffer.from(files.get('nonces.v2.bin').bytes)};
}

test('one request after reopening a single record', async () => {
  const f = store();
  const prior = await f.open();
  assert.equal(prior.reserve(d,s),true);
  prior.close();
  const before = f.log();
  assert.equal(before.length,80);
  const current = await f.open();
  assert.equal(current.reserve(d,s),false);
  assert.deepEqual(f.log(),before);
  assert.equal(current.reserve(d,t),true);
  current.close();
});

test('a previous retry and a new master share a reservation key', async () => {
  assert.notDeepEqual(s,t);
  const f = store();
  const first = await f.open();
  assert.equal(first.reserve(d,s),true);
  // Supply the reservation sequence conditional on a first rejection.
  assert.equal(first.reserve(d,t),true);
  first.close();
  const before = f.log();
  assert.equal(before.length,160);
  const second = await f.open();
  assert.equal(second.reserve(d,t),false);
  assert.deepEqual(f.log(),before);
  assert.equal(second.reserve(other,t),true);
  second.close();
});
