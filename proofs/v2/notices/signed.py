"""Run from the PIN-6 build tree. See NOTICES.md for the eight harness arguments."""
import os
from pathlib import Path
import sys
from textwrap import indent

os.environ["V2_KEYMODE"] = "random"
base = Path("v2-browser-wallet/v2_wallet_e2e.py").read_text()
base = base.replace("V2-PIN-5 ELFs (48502802 / 72256713 / c0327271 / aea11f3e)",
                    "V2-PIN-6 ELFs (74863c57 / e164995b / 0ff3ed91 / cd59a36c)")
base = base.replace("&threads=8", "&threads=2").replace("['prover_threads']==8", "['prover_threads']==2")
start = base.index('    # Shield 1.000 SOL twice')
# Only the test proxy can suppress, tamper with or replay a GET response.
# On the third payment the proxy also refuses the sender’s POST.
proxy = Path(sys.argv[7]).read_text()
proxy = proxy.replace("                return self.relay(path, body)", """
                if path == '/notices/v1' and open(__file__ + '.mode').read().strip() == 'refuse':
                    return self.send(503, b'', 'application/octet-stream')
                return self.relay(path, body)""")
anchor = "        self.send(r.status, b, r.getheader('Content-Type', 'application/octet-stream'))"
assert proxy.count(anchor) == 1
faults = """
if path == '/submit/async':
    assert len(body) == 68271 and body[8:16] == b'ASQ24V01'
    with open(__file__ + '.requests','ab') as f:
        f.write(body[8:437])
if self.command == 'GET' and path == '/notices/v1':
    assert len(b) == 37656 and not body
    assert not self.headers.get('Cookie') and not self.headers.get('Referer')
    mode = open(__file__ + '.mode').read().strip()
    n = int.from_bytes(b[16:24], 'little')
    assert 1 <= n <= 32
    pos = 24 + (n-1)*1176
    if mode == 'drop':
        b = b[:16] + bytes(len(b)-16)
    if mode == 'forge':
        b = b[:pos+1175] + bytes([b[pos+1175]^1]) + b[pos+1176:]
    if mode == 'unowned':
        p = open(__file__ + '.packet','rb').read()
        assert len(p)==1176
        b = b[:pos] + p + b[pos+1176:]
    if mode == 'suppress':
        b = b[:24] + bytes(len(b)-24)
    if mode == 'replay':
        b = b[:16] + (n+1).to_bytes(8,'little') + b[24:pos] + b[pos:pos+1176]*2 + b[pos+2352:]
    if mode == 'overflow':
        b = b[:16] + (n+100).to_bytes(8,'little') + bytes(len(b)-24)
"""
scratch = Path(sys.argv[1]).resolve()
server = Path(str(scratch) + ".py")
with server.open("x") as out:
    out.write(proxy.replace(anchor, indent(faults, "        ") + anchor))
sys.argv[7] = str(server)

scenario = '''
mode = pathlib.Path(str(SERVER_PY) + ".mode")
def fault(name):
    mode.write_text(name)

def click(name):
    tab1.eval(f"window.demoResult=null;document.querySelector('#{name}').click()")
    result = tab1.wait_for("window.demoResult", 45, name)
    assert not result.get("error"), result.get("error")
    return result

def total(summary):
    return sum(int(t["value"]) for t in summary["totals"])

# Generate a simulator-only mnemonic in memory and retain the encrypted CLI stores.
words = pathlib.Path("v2-browser-wallet/src/bip39_english.txt").read_text().split()
entropy = os.urandom(32)
bits = int.from_bytes(entropy + hashlib.sha256(entropy).digest()[:1], "big")
phrase = " ".join(words[(bits >> (11*i)) & 2047] for i in reversed(range(24)))
auth = base64.b64encode(os.urandom(32)).decode()
write_secret(priv_dir / "cli-unlock", auth.encode())
write_secret(priv_dir / "cli-backup", phrase.encode())
write_secret(priv_dir / "browser-backup", wallets_made["sol"].encode())
def cli(command, *args, restore=False):
    argv = [BIN_DIR/"cli_wallet_v2", command, "--store", GATE_DIR/("restored" if restore else "cli"),
            "--passphrase-env", "NOTICE_UNLOCK", "--rpc", f"http://127.0.0.1:{RPC_PORT}",
            "--relayer", url_sol37+"/relay", *args]
    if command == "recover":
        argv += ["--expected-genesis",genesis,"--pool",POOL_ID,"--mint",sol_demo["mint"],
                 "--registry",REGISTRY_ID,"--verifier",VERIFIER_ID,"--upload",UPLOAD_ID]
    result = subprocess.run(argv, input=phrase if command == "recover" else "", text=True,
        capture_output=True, timeout=180, env={**os.environ,"NOTICE_UNLOCK":auth})
    if result.returncode:
        raise RuntimeError("CLI command failed " + command + " " + result.stderr[:180])
    return json.loads(result.stdout)

def exercise(poll, before, after, token, address):
    # Anyone holding the invoice can encrypt a well-formed but irrelevant hint.
    # For the CLI select a change output. For the browser select the real transfer to the CLI.
    request = bytearray(pathlib.Path(str(SERVER_PY)+".requests").read_bytes()[:429])
    assert request[113:121] == b"ASP24PT1"
    if not before:
        request[277:317] = request[317:357]
    args = ",".join(map(json.dumps,[token,address,request.hex()]))
    fake = tab1.eval("import('./pkg/v2_browser_wallet.js').then(m=>Array.from(m.notice_packet("+args+")))")
    pathlib.Path(str(SERVER_PY)+".packet").write_bytes(bytes(fake))
    checks = {}
    for m, expected, targets in [("drop",before,0),("forge",before,0),("unowned",before,1),
                                  ("late",after,2),("suppress",after,2),
                                  ("replay",after,2),("overflow",after,None)]:
        fault(m)
        response = poll()
        assert total(response)==expected, (m,total(response),expected)
        assert response["targets"]==targets and response["provisional"]==(targets is not None), m
        checks[m] = total(response)
    return checks

assert total(cli("recover")["scan"]) == 0
invoice = cli("invoice")
assert invoice["notice"].startswith("an1.")
fault("drop")
do_shield(tab1,"1")
tab1.eval("document.querySelector('#notice-code').value="+json.dumps(invoice["notice"]))
first = do_private_send(tab1,"0.500",pq_addr=invoice["address"])
assert first["notice_posted"]
print("Browser paid CLI",first["verify_cu"],flush=True)
fault("drop")
assert total(cli("recover",restore=True)["scan"]) == 500
checks_cli = exercise(lambda: cli("poll"),0,500,invoice["notice"],invoice["address"])
assert total(cli("scan"))==500
print("CLI scans",checks_cli,flush=True)
recipient = click("invoice")["invoice"]
keeper = next(p for p in (sol_run/"private").glob("keeper-*.json") if "journal" not in p.name)
second = cli("transfer","--to",recipient["address"],"--notice",recipient["notice"],
             "--amount","200","--expect-fee","37","--keeper",f"{BIN_DIR / 'keeper_v2'}:{keeper}")
assert second["notice_posted"] and second["proof_bytes"]==65372 and second["verify_cu"]<=1299999
print("CLI paid browser",second["verify_cu"],flush=True)
checks_browser = exercise(lambda: click("poll")["balance"],463,663,recipient["notice"],recipient["address"])
print("Browser scans",checks_browser,flush=True)
# A failed POST after settlement must not turn into a payment retry.
recipient = click("invoice")["invoice"]
fault("refuse")
third = cli("transfer","--to",recipient["address"],"--notice",recipient["notice"],
            "--amount","100","--expect-fee","37","--keeper",f"{BIN_DIR / 'keeper_v2'}:{keeper}")
assert third["notice_posted"] is False and third["verify_cu"]<=1299999
assert total(cli("scan"))==126
assert len(pathlib.Path(str(SERVER_PY)+".requests").read_bytes())==3*429
fault("drop")
_, fresh = launch_chrome(chrome_bin,GATE_DIR/"fresh",cdp_base+2,GATE_DIR/"fresh.log")
connect_tab(fresh,url_sol37,"freshdevice")
assert total(fresh.eval("window.hiddenBalance"))==763
assert not tab1.exceptions and not fresh.exceptions
raw = pathlib.Path(str(SERVER_PY)+".requests").read_bytes()
expiries = [int.from_bytes(raw[i+425:i+429],"little") for i in range(0,len(raw),429)]
assert all(expiries) and first["verify_cu"] <= 1299999
evidence = dict(expiry_slots=expiries,browser_to_cli_cu=first["verify_cu"],cli_to_browser_cu=second["verify_cu"],
    proof_bytes=65372,submission_bytes=68271,cli=checks_cli,browser=checks_browser,cli_restore=500,browser_restore=763,refused_post_cu=third["verify_cu"])
OUT_JSON.write_text(json.dumps(evidence,indent=2)+"\\n")
print("PASS",flush=True)
'''
exec(compile(base[:start] + indent(scenario, "    ") + "\nmain()\n", "signed-scenario", "exec"))
