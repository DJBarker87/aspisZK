import {hex,le} from "./ordinary.js";
// Exclusive OPFS handles, held under the wallet Web Lock. A complete intent
// survives an interrupted append. A returned reservation has reached flush.
const SIZE = 80, LEGACY = 65536;
function readAt(file, at, length) {
  const data = new Uint8Array(length);
  if (file.read(data, {at}) !== length) throw Error('nonce read failed');
  return data;
}
function store(file, record, at) {
  if (file.write(record, {at}) !== SIZE) throw Error('nonce write failed');
  file.flush();
}
function clear(file) {
  file.truncate(0);
  file.flush();
}

export async function openNonces(dir, crypto, reservations) {
  const handles = [];
  const close = () => { for (const handle of handles.splice(0)) handle.close(); };
  async function acquire(name) {
    const file = await dir.getFileHandle(name, {create:true});
    const handle = await file.createSyncAccessHandle();
    handles.push(handle);
    return handle;
  }
  const checksum = r => crypto.hash(r.subarray(0,72)).slice(0,8);
  function valid(r, index) {
    return hex(r.subarray(64,72)) === hex(le(index,8)) &&
           hex(r.subarray(72)) === hex(checksum(r));
  }
  function scan(file, legacy) {
    const bytes = file.getSize();
    if (legacy ? bytes !== 0 && bytes !== LEGACY*SIZE : bytes % SIZE !== 0)
      throw Error('damaged nonce length');
    for (let at=0; at<bytes; at+=4096*SIZE) {
      const page = readAt(file,at,Math.min(bytes-at,4096*SIZE));
      for (let offset=0; offset<page.length; offset+=SIZE) {
        const r = page.subarray(offset,offset+SIZE);
        if (legacy && r.every(x=>x===0)) continue;
        if (!valid(r,(at+offset)/SIZE)) throw Error('damaged nonce record');
        const key = hex(r.subarray(0,32))+':'+hex(r.subarray(32,64));
        if (reservations.has(key)) throw Error('duplicate nonce record');
        reservations.add(key);
      }
    }
  }
  try {
    scan(await acquire('nonces.bin'), true);
    const log = await acquire('nonces.v2.bin');
    const intent = await acquire('nonces.pending');
    const size = intent.getSize();
    if (size > SIZE) throw Error('damaged nonce intent');
    if (size === SIZE) {
      const r = readAt(intent,0,SIZE);
      const at = Number(new DataView(r.buffer).getBigUint64(64,true))*SIZE;
      const tail = log.getSize()-at;
      if (!Number.isSafeInteger(at) || tail<0 || tail>SIZE || !valid(r,at/SIZE))
        throw Error('damaged nonce intent');
      if (tail === SIZE) {
        const end = readAt(log,at,SIZE);
        if (valid(end,at/SIZE) && hex(end)!==hex(r)) throw Error('conflicting nonce intent');
        if (hex(end)!==hex(r)) store(log,r,at);
        else log.flush();
      } else store(log,r,at);
    }
    // A short intent could not have authorised a write to the log.
    scan(log,false);
    if (size) clear(intent);
    let failed = false;
    function reserve(statement, nonce) {
      if (failed) throw Error('reopen nonce store');
      const key = hex(statement)+':'+hex(nonce);
      if (reservations.has(key)) return false;
      failed = true;
      const at = log.getSize();
      const record = new Uint8Array(SIZE);
      record.set(statement);
      record.set(nonce,32);
      record.set(le(at/SIZE,8),64);
      record.set(checksum(record),72);
      store(intent,record,0);
      store(log,record,at);
      clear(intent);
      reservations.add(key);
      failed = false;
      return true;
    }
    return {reserve,close};
  } catch (error) {
    close();
    throw error;
  }
}
