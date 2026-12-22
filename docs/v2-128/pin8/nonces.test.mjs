// Run with node --test against the generated browser wallet.
import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
const web = pathToFileURL(resolve(process.env.WEB || 'v2-browser-wallet/web')+'/');
const {createRpcBridge} = await import(new URL('rpc_bridge.js',web));
const {le,hex} = await import(new URL('ordinary.js',web));
const hash = b => createHash('sha256').update(b).digest();
const first = 'ab'.repeat(32);
const second = 'bc'.repeat(32);

class File {
  bytes = new Uint8Array(80);
  size = 0;
  getSize() { return this.size; }
  truncate(n) {
    if (n > this.bytes.length) {
      const data = new Uint8Array(Math.max(2*this.bytes.length,n));
      data.set(this.bytes);
      this.bytes = data;
    }
    this.size = n;
  }
  read(dest,{at}) {
    const data=this.bytes.subarray(at,Math.min(this.size,at+dest.length));
    dest.set(data);
    return data.length;
  }
  write(src,{at}) {
    if (this.short) src = src.slice(0,this.short);
    this.truncate(Math.max(this.size,at+src.length));
    this.bytes.set(src,at);
    return src.length;
  }
  flush() { if (this.fail?.()) throw Error('interrupted flush'); }
  close() {}
}

const files = new Map();
const directory = {getFileHandle(name) {
  if (!files.has(name)) files.set(name,new File());
  return {createSyncAccessHandle:()=>files.get(name)};
}};
Object.defineProperty(globalThis,'navigator',{value:{
  storage:{getDirectory:()=>({getDirectoryHandle:()=>directory})}
}});
const open = () => createRpcBridge('https://offline.invalid',{hash},'','nonce');
function reserve(bridge,n,statement=first) {
  return JSON.parse(bridge(JSON.stringify({op:'reserve_nonce',statement,nonce:hex(le(n,32))})));
}
const accept = (b,n,s) => assert.deepEqual(reserve(b,n,s),{ok:true});
const reject = (b,n,s) => assert.deepEqual(reserve(b,n,s),{ok:false});
const log = () => files.get('nonces.v2.bin');
const pending = () => files.get('nonces.pending');

test('full legacy file, append 65,537, replay and duplicate checks after restart',async()=>{
  files.clear();
  let b=await open();
  for(let n=1;n<=65536;n++) accept(b,n);
  assert.equal(log().size,65536*80);
  accept(b,65537);
  reject(b,1,first.toUpperCase());
  reject(b,65536);
  b.finish();
  b=await open();
  reject(b,65537);
  accept(b,65538);
  b.finish();
  // Both files use the R2 record format. Simulate upgrading a full file.
  const legacy=files.get('nonces.bin');
  legacy.write(log().bytes.slice(0,65536*80),{at:0});
  const digest=hash(legacy.bytes);
  files.set('nonces.v2.bin',new File());
  b=await open();
  reject(b,1);
  reject(b,65536);
  log().short=39;
  assert.match(reserve(b,65537).error,/write/);
  assert.match(reserve(b,65538).error,/reopen/);
  log().short=0;
  b=await open();
  reject(b,65537);
  accept(b,65537,second);
  b.finish();
  b=await open();
  reject(b,1);
  reject(b,65536);
  reject(b,65537);
  reject(b,65537,second);
  accept(b,65538);
  assert.deepEqual(hash(legacy.bytes),digest);
  assert.equal(log().size,240);
  b.finish();
});

test('interrupted intent, data and cleanup flushes',async()=>{
  for(const step of ['intent','append','clear','short']){
    files.clear();
    let b=await open();
    accept(b,1);
    pending().fail=()=>step==='intent'||(step==='clear'&&pending().size===0);
    log().fail=()=>step==='append';
    if(step==='short') pending().short=15;
    assert.ok(reserve(b,2).error);
    pending().fail=log().fail=null;
    pending().short=0;
    b=await open();
    reject(b,1);
    if(step==='short') accept(b,2);
    else reject(b,2);
    accept(b,3);
    assert.equal(log().size,240);
    assert.equal(pending().size,0);
    b.finish();
  }
});

test('corrupt completed reservation and missing durability fail closed',async()=>{
  files.clear();
  const b=await open();
  accept(b,1);
  b.finish();
  log().bytes[17]^=1;
  await assert.rejects(open(),/damaged nonce/);
  delete navigator.storage;
  assert.match(reserve(await open(),2).error,/unavailable/);
});
