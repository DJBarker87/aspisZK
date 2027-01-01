// Helper thread for the Node.js engine: performs one HTTP request per message with fetch and wakes
// the blocked engine thread through a shared Int32 flag. The engine reads the reply synchronously
// with receiveMessageOnPort (the same pattern as a synchronous XMLHttpRequest in a Web Worker).
import {workerData} from 'node:worker_threads';

const {port, flag} = workerData;
const f = new Int32Array(flag);
port.on('message', async req => {
  let reply;
  try {
    const ac = new AbortController();
    const t = setTimeout(() => ac.abort(), req.timeoutMs || 120_000);
    try {
      const r = await fetch(req.url, {method: req.method, headers: req.headers, body: req.body ?? undefined, signal: ac.signal});
      reply = {status: r.status, text: await r.text()};
    } finally { clearTimeout(t); }
  } catch (e) {
    reply = {status: 0, text: '', error: String(e?.message || e)};
  }
  port.postMessage(reply);
  Atomics.store(f, 0, 1);
  Atomics.notify(f, 0);
});
