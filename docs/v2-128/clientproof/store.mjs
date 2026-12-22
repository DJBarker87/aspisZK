// Exercise the R5 reservation code with byte arrays in place of OPFS handles.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { openNonces } from '../../../v2-browser-wallet/web/nonce.js'

const log = 'nonces.v2.bin', pending = 'nonces.pending'
const sha = x => createHash('sha256').update(x).digest()
const block = n => {
  const b = Buffer.alloc(32)
  b.writeUInt32LE(n)
  return b
}
function frame(a, b, i) {
  const index = Buffer.alloc(8)
  index.writeBigUInt64LE(BigInt(i))
  const payload = Buffer.concat([a,b,index])
  return Buffer.concat([payload,sha(payload).subarray(0,8)])
}
function memory() {
  const data = new Map(), events = [], reads = []
  const dir = {
    async getFileHandle(name) {
      if (!data.has(name)) data.set(name, Buffer.alloc(0))
      const file = {
        getSize: () => data.get(name).length,
        read(dst,{at}) { return data.get(name).copy(dst,0,at,at+dst.length) },
        write(src,{at}) {
          const old = data.get(name)
          assert(at <= old.length)
          data.set(name, Buffer.concat([old.subarray(0,at),src,old.subarray(at+src.length)]))
          events.push(['write',name,at,Buffer.from(src)])
          return src.length
        },
        truncate(n) {
          events.push(['truncate',name,n])
          data.set(name,data.get(name).subarray(0,n))
        },
        flush() { events.push(['flush',name]) },
        close() {}
      }
      return {createSyncAccessHandle: async () => file}
    }
  }
  const crypto = {hash(x) { reads.push(Buffer.from(x)); return sha(x) }}
  return {data, events, reads, open: () => openNonces(dir,crypto,new Set())}
}
const fs = memory()
let handle = await fs.open()
const expected = []
for (let i=0; i<257; i++) {
  // Include equal first halves and equal second halves on different keys.
  const a = block(i >> 4), b = block(i & 15), f = frame(a,b,i)
  expected.push(f)
  assert.equal(handle.reserve(a,b),true)
  assert.deepEqual(fs.reads.splice(0),[f.subarray(0,72)])
  assert.deepEqual(fs.events.splice(0),[
    ['write',pending,0,f],['flush',pending],['write',log,80*i,f],['flush',log],
    ['truncate',pending,0],['flush',pending]
  ])
  assert.deepEqual(fs.data.get(log),Buffer.concat(expected))
  assert.equal(handle.reserve(a,b),false)
  assert.deepEqual(fs.reads,[])
  assert.deepEqual(fs.events,[])
}
handle.close()
handle = await fs.open()
assert.deepEqual(fs.reads.splice(0),expected.map(f=>f.subarray(0,72)))
for (let i=0; i<257; i++) assert.equal(handle.reserve(block(i>>4),block(i&15)),false)
assert.deepEqual(fs.reads,[])
assert.deepEqual(fs.events,[])
handle.close()

// Reopen every partial log length with a complete flushed intent.
for (let cut=0; cut<=80; cut++) {
  const test = memory()
  const f = expected[1]
  test.data.set(log,Buffer.concat([expected[0],f.subarray(0,cut)]))
  test.data.set(pending,f)
  const session = await test.open()
  assert.deepEqual(test.data.get(log),Buffer.concat(expected.slice(0,2)))
  assert.equal(test.data.get(pending).length,0)
  assert.equal(session.reserve(block(0),block(1)),false)
  session.close()
}
console.log('257 fresh, 257 immediate duplicates, 257 reopened duplicates, 81 intent recovery cases passed')
