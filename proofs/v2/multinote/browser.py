"""Build a disposable cdylib and run it offline in headless Chromium."""
from pathlib import Path
import base64
import os
import re
import subprocess

root = Path('src')
here = Path('multinote')
bench = root/'multinote-browser'
bench.mkdir(exist_ok=True)
(bench/'Cargo.toml').write_text('''[package]
name = "mn_browser"
version = "0.1.0"
edition = "2021"
[workspace]
[lib]
crate-type = ["cdylib"]
path = "lib.rs"
[dependencies]
aspis-core = { path = "../crates/aspis-core", features=["r0"] }
aspis-statement = { path = "../crates/aspis-statement", features=["r0","pool-v1-kernel","pool-v1-pair-forest-packed-range-audit","pool-v1-pair-forest-semantic-factor-audit"] }
sha2 = "=0.10.9"
''')
host = (root/'crates/aspis-statement/examples/near.rs').read_text()
fixture = host[host.index('let salts = if same'):host.index('let run = |pair|')]
body = host[:host.index('fn main()')] + (here/'browser.rs').read_text().replace('// FIXTURE',fixture)
(bench/'lib.rs').write_text(body)
for name in ('near.links','pay.links'):
    (bench/name).write_text((root/name).read_text())
subprocess.run(['rustc','+stable','-V'],check=True)
subprocess.run(['cargo','+stable','build','--release','--offline','-j2','--manifest-path',
                str(bench/'Cargo.toml'),'--target','wasm32-unknown-unknown'],check=True)
wasm = Path(os.environ['CARGO_TARGET_DIR'])/'wasm32-unknown-unknown/release/mn_browser.wasm'
subprocess.run(['sha256sum',str(wasm.relative_to(Path.cwd()))],check=True)
page = Path('timing.html')
page.write_text('''<body><script>
const mod = new WebAssembly.Module(Uint8Array.from(atob("''' + base64.b64encode(wasm.read_bytes()).decode() + '''"),x=>x.charCodeAt(0)));
const {witness,parents} = new WebAssembly.Instance(mod).exports;
let report = [];
for (let w of [0,1]) {
  let v=0;
  for(let i=0;i<16;i++) witness(w,i+1);
  const t = performance.now();
  for(let i=0;i<128;i++) v ^= witness(w,i+1);
  report.push(["witness",w,(performance.now()-t)/128,v]);
}
for (let i=0;i<7;i++){
  const t=performance.now(), sum=parents(i,17);
  report.push(["parents",i,performance.now()-t,sum]);
}
document.body.textContent = JSON.stringify(report);
</script></body>''')
chrome = os.environ['CHROME']
subprocess.run([chrome,'--version'],check=True)
out = subprocess.check_output([chrome,'--no-sandbox','--disable-background-networking','--disable-gpu',
       '--host-resolver-rules=MAP * ~NOTFOUND','--disable-dev-shm-usage','--dump-dom',
       page.resolve().as_uri()],text=True)
print(re.search(r'<body>(\[\[.*?\]\])',out)[1])
