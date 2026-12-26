"""Compare a --bench CLI and isolated Chromium workers on a synthetic transfer."""
import base64
import functools
import hashlib
import http.server
import json
from pathlib import Path
import subprocess
import sys
import threading
import time

web, cli, chrome, profile = [Path(x).resolve() for x in sys.argv[1:]]
sys.path.insert(0, str(web.parent))
# Import the signed harness's CDP client without invoking its test entry point.
sys.argv = ['parity'] + ['.'] * 8
from v2_wallet_e2e import launch_chrome, cleanup

worker = b"""
import init,{parity_proof} from './pkg/v2_browser_wallet.js';
import {createSabPool,withSabPool} from './flow-worker.js';
onmessage=async({data:n})=>{
 try {
  await init();
  if (!crossOriginIsolated) throw Error('isolation unavailable');
  const start=performance.now();
  const bytes=n===1 ? parity_proof(false) :
    withSabPool(await createSabPool(n),()=>parity_proof(true)).payment;
  const ms=performance.now()-start;
  postMessage({ms,proof:btoa(Array.from(bytes,b=>String.fromCharCode(b)).join(''))});
 } catch(e) { postMessage({error:String(e)}); }
};
"""
class Server(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        super().end_headers()

    def do_GET(self):
        if self.path not in ('/', '/parity.js'):
            return super().do_GET()
        self.send_response(200)
        self.send_header('Content-Type','text/html' if self.path=='/' else 'text/javascript')
        self.end_headers()
        self.wfile.write(b'<title>Parity</title>' if self.path=='/' else worker)

profile.mkdir(mode=0o700)
start = time.monotonic()
reference = subprocess.check_output([cli, 'parity'])
elapsed = time.monotonic() - start
assert len(reference) == 65372
results = dict(cli_and_reference_s=round(elapsed,3), proof_bytes=len(reference),
               sha256=hashlib.sha256(reference).hexdigest(), chromium_ms={})
with http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(Server,directory=web)) as srv:
    threading.Thread(target=srv.serve_forever,daemon=True).start()
    try:
        proc, tab = launch_chrome(chrome,profile,29733,profile/'chrome.log')
        tab.call('Page.navigate',{'url':f'http://127.0.0.1:{srv.server_port}/'})
        tab.wait_for("document.title==='Parity'")
        for n in (1,2,4,8):
            r = tab.eval("""new Promise((resolve,reject)=>{
              const w=new Worker('/parity.js',{type:'module'});
              w.onmessage=e=>{w.terminate();resolve(e.data)};
              w.onerror=e=>reject(Error(e.message));
              w.postMessage(%d);
            })""" % n)
            if 'error' in r:
                raise RuntimeError(r['error'])
            assert base64.b64decode(r['proof'],validate=True)==reference
            results['chromium_ms'][n] = round(r['ms'],2)
        tab.close()
    finally:
        cleanup()
        srv.shutdown()
print(json.dumps(results,indent=2))
