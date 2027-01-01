// Bootstrap for browser-style module subworkers (wallet/prove-subworker.js) inside Node.js
// worker_threads. Sets up `self`, `postMessage` and `onmessage`, buffers any messages that arrive
// before the target module finishes loading, then imports the target module unmodified.
import {parentPort, workerData} from 'node:worker_threads';

const g = globalThis;
g.self = g;
g.postMessage = (m, transfer) => parentPort.postMessage(m, transfer);

const queued = [];
let loaded = false;
const dispatch = data => {
  try { g.onmessage?.({data}); }
  catch (e) { parentPort.postMessage({error: String(e?.message || e)}); }
};
parentPort.on('message', data => {
  if (loaded) dispatch(data);
  else queued.push(data);
});

await import(workerData.entryUrl);
loaded = true;
while (queued.length) dispatch(queued.shift());
