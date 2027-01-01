// Node.js environment for the unmodified browser-wallet worker modules (flow-worker.js, rpc_bridge.js,
// nonce.js, balance.js). Installed inside a worker_threads Worker only. It supplies:
//   - a synchronous XMLHttpRequest (helper thread + Atomics.wait + receiveMessageOnPort),
//   - navigator.storage.getDirectory(): the Origin Private File System surface the wallet uses
//     (directory and file handles, createSyncAccessHandle with read/write/flush/truncate/getSize),
//     backed by files under the wallet's storage directory (0700 directories, 0600 files),
//   - navigator.locks.request(name, {ifAvailable}, cb): an exclusive lock file per storage directory,
//   - fetch hooks: the WebAssembly bundle is read from the package (integrity checked); the demo
//     server's relative endpoints (flow-receipt, warm-checkpoint) answer 404, which the worker accepts.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {Worker, MessageChannel, receiveMessageOnPort} from 'node:worker_threads';

export function makeSyncHttp() {
  const {port1, port2} = new MessageChannel();
  const flag = new SharedArrayBuffer(4);
  const f = new Int32Array(flag);
  const helper = new Worker(new URL('./sync-http-worker.js', import.meta.url), {workerData: {port: port2, flag}, transferList: [port2]});
  helper.unref();
  port1.unref?.();
  function request({method = 'GET', url, headers = {}, body = null, timeoutMs = 120_000}) {
    Atomics.store(f, 0, 0);
    port1.postMessage({method, url, headers, body: body == null ? null : String(body), timeoutMs});
    const r = Atomics.wait(f, 0, 0, timeoutMs + 5_000);
    if (r === 'timed-out') throw Error('HTTP request timed out');
    const msg = receiveMessageOnPort(port1);
    if (!msg) throw Error('HTTP helper gave no reply');
    return msg.message;
  }
  return {request, close: () => helper.terminate()};
}

export function makeXhrClass(http, baseHref) {
  return class SyncXMLHttpRequest {
    constructor() { this.status = 0; this.responseText = ''; this._h = {}; }
    open(method, url, async) {
      if (async !== false) throw Error('only synchronous requests are supported');
      this._m = method; this._u = new URL(String(url), baseHref).href;
    }
    setRequestHeader(k, v) { this._h[k] = v; }
    send(body) {
      const r = http.request({method: this._m, url: this._u, headers: this._h, body: body ?? null});
      if (r.error) throw Error(`network error: ${r.error}`);
      this.status = r.status; this.responseText = r.text;
    }
  };
}

const safeName = n => {
  if (typeof n !== 'string' || !/^[A-Za-z0-9._-]{1,128}$/.test(n) || n === '.' || n === '..') throw Error('invalid OPFS name');
  return n;
};

class SyncAccessHandle {
  constructor(p) { this.fd = fs.openSync(p, fs.existsSync(p) ? 'r+' : 'w+', 0o600); }
  getSize() { return fs.fstatSync(this.fd).size; }
  read(buf, {at = 0} = {}) { const u = new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength); return fs.readSync(this.fd, u, 0, u.length, at); }
  write(buf, {at} = {}) {
    const u = new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
    const pos = at === undefined ? this.getSize() : at;
    let done = 0;
    while (done < u.length) done += fs.writeSync(this.fd, u, done, u.length - done, pos + done);
    return done;
  }
  truncate(n) { fs.ftruncateSync(this.fd, n); }
  flush() { fs.fsyncSync(this.fd); }
  close() { if (this.fd !== null) { fs.closeSync(this.fd); this.fd = null; } }
}

class FileHandle {
  constructor(p) { this.p = p; this.kind = 'file'; }
  async createSyncAccessHandle() { return new SyncAccessHandle(this.p); }
}

export class DirectoryHandle {
  constructor(p) { this.p = p; this.kind = 'directory'; fs.mkdirSync(p, {recursive: true, mode: 0o700}); }
  async getDirectoryHandle(name, {create = false} = {}) {
    const p = path.join(this.p, safeName(name));
    if (!fs.existsSync(p) && !create) throw Object.assign(Error('NotFoundError'), {name: 'NotFoundError'});
    return new DirectoryHandle(p);
  }
  async getFileHandle(name, {create = false} = {}) {
    const p = path.join(this.p, safeName(name));
    if (!fs.existsSync(p)) {
      if (!create) throw Object.assign(Error('NotFoundError'), {name: 'NotFoundError'});
      fs.closeSync(fs.openSync(p, 'w', 0o600));
    }
    return new FileHandle(p);
  }
}

export function makeLocks(root) {
  const alive = pid => { try { process.kill(pid, 0); return true; } catch (e) { return e.code === 'EPERM'; } };
  return {
    async request(name, opts, cb) {
      if (typeof opts === 'function') { cb = opts; opts = {}; }
      const file = path.join(root, safeName(name.replace(/[^A-Za-z0-9._-]/g, '_')) + '.lock');
      let fd = null;
      for (let i = 0; i < 2 && fd === null; i++) {
        try { fd = fs.openSync(file, 'wx', 0o600); }
        catch (e) {
          if (e.code !== 'EEXIST') throw e;
          const pid = Number(fs.readFileSync(file, 'utf8').trim());
          if (Number.isInteger(pid) && pid > 0 && alive(pid) && pid !== process.pid) {
            if (opts?.ifAvailable) return await cb(null);
            throw Error('storage directory is in use by another process');
          }
          fs.rmSync(file, {force: true});
        }
      }
      if (fd === null) { if (opts?.ifAvailable) return await cb(null); throw Error('lock unavailable'); }
      fs.writeSync(fd, String(process.pid)); fs.closeSync(fd);
      try { return await cb({name, mode: 'exclusive'}); }
      finally { fs.rmSync(file, {force: true}); }
    },
  };
}

export function makeWebWorkerClass(walletDir) {
  const base = pathToFileURL(path.join(walletDir, 'flow-worker.js'));
  const boot = new URL('./subworker-bootstrap.js', import.meta.url);
  return class NodeWebWorker {
    constructor(specifier) {
      const entryUrl = specifier instanceof URL ? specifier.href : new URL(String(specifier), base).href;
      this._w = new Worker(boot, {workerData: {entryUrl}});
      this.onmessage = null;
      this.onerror = null;
      this._w.on('message', data => { try { this.onmessage?.({data}); } catch (e) { this.onerror?.({message: String(e?.message || e)}); } });
      this._w.on('error', err => { this.onerror?.({message: String(err?.message || err), error: err}); });
    }
    postMessage(msg, transfer) { this._w.postMessage(msg, transfer); }
    terminate() { return this._w.terminate(); }
  };
}

export function installNodeShims({storageDir, walletDir, parentPort}) {
  if (!storageDir) throw Error('storage directory required');
  const root = path.resolve(storageDir);
  fs.mkdirSync(root, {recursive: true, mode: 0o700});
  const http = makeSyncHttp();
  const href = pathToFileURL(path.join(walletDir, 'engine-worker.js')).href;
  const g = globalThis;
  g.self = g;
  g.crossOriginIsolated = true;
  g.Worker = makeWebWorkerClass(walletDir);
  Object.defineProperty(g, 'location', {value: {href}, configurable: true, writable: true});
  const hw = typeof os.availableParallelism === 'function' ? os.availableParallelism() : (os.cpus()?.length || 1);
  const nav = {
    storage: {getDirectory: async () => new DirectoryHandle(root)},
    locks: makeLocks(root),
    hardwareConcurrency: Math.max(1, hw),
    userAgent: 'aspis-pay-node',
  };
  Object.defineProperty(g, 'navigator', {value: nav, configurable: true, writable: true});
  g.XMLHttpRequest = makeXhrClass(http, 'http://localhost/');
  const realFetch = g.fetch.bind(g);
  g.fetch = async (input, init = {}) => {
    const u = typeof input === 'string' ? input : input?.url ?? String(input);
    if (!/^[a-z][a-z0-9+.-]*:/i.test(u)) {
      const name = u.replace(/^\.\//, '').split('?')[0];
      if (name === 'pkg/v2_browser_wallet_bg.wasm') {
        const bytes = fs.readFileSync(path.join(walletDir, 'pkg/v2_browser_wallet_bg.wasm'));
        if (init.integrity) {
          const got = 'sha256-' + createHash('sha256').update(bytes).digest('base64');
          if (got !== init.integrity) throw TypeError('WebAssembly integrity mismatch');
        }
        return new Response(bytes, {status: 200, headers: {'content-type': 'application/wasm'}});
      }
      return new Response('', {status: 404});
    }
    return realFetch(input, init);
  };
  g.postMessage = m => parentPort.postMessage(m);
  parentPort.on('message', data => { try { g.onmessage?.({data}); } catch (e) { parentPort.postMessage({error: String(e)}); } });
  return {close: () => http.close()};
}
