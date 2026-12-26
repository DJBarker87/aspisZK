"""Loopback-only signed PIN-5 test. Each invocation needs a new private directory."""
import collections
import hashlib
import http.client
import http.server
import json
import os
from pathlib import Path
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time

from solders.keypair import Keypair


def port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


# Reuse only the PIN-5 constants, RPC helpers, CLI runner and process cleanup.
os.umask(0o077)
os.environ["CLI_RPC_PORT"] = str(port())
os.environ["NO_PROXY"] = os.environ["no_proxy"] = "127.0.0.1"
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cli-wallet"))
import test_cli_keys as h

assert sys.argv[7] in ("sol", "spl")
spl = sys.argv[7] == "spl"
work = h.GATE_DIR
bins = h.SERVICE_BIN_DIR
loop = "127.0.0.1"
counts = [collections.Counter(), collections.Counter()]
fault = None


class Provider(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        req = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        m = req["method"]
        i = self.server.index
        counts[i][m] += 1
        try:
            value = h.rpc(m, req["params"])
        except Exception:
            self.send_error(503)
            return
        if i and fault == "cursor" and m == "getSignaturesForAddress":
            value = [{"signature": "repeated", "slot": 1}] * 1000
        if i and m == fault:
            if m == "getAccountInfo":
                value["value"] = None
            elif m == "getMinimumBalanceForRentExemption":
                value += 1
            elif m == "getProgramAccounts" and req["params"][1]["filters"][0]["dataSize"] == 48:
                value["value"] = []
            elif m == "getTransaction":
                value = None
            elif m == "getSignaturesForAddress":
                value = []
        out = json.dumps(dict(jsonrpc="2.0", id=req["id"], result=value)).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        self.wfile.write(out)


def start(name, args, label):
    with (work / (label + ".log")).open("xb") as out:
        proc = subprocess.Popen([bins / name, *args], stdout=out, stderr=subprocess.STDOUT)
    h.PROCS.append(proc)
    return proc


def config(name, data):
    path = work / (name + ".json")
    with path.open("x") as f:
        json.dump(data, f)
    return path


def wait(proc, ready):
    for _ in range(100):
        assert proc.poll() is None, "service exited during startup"
        try:
            if ready():
                return
        except OSError:
            pass
        time.sleep(.1)
    raise AssertionError("service timeout")


def setup():
    work.mkdir(mode=0o700)
    priv = work / "private"
    priv.mkdir(mode=0o700)
    keys = {}
    if spl:
        for name in ("mint", "authority", "spl-payer-ta", "spl-user-ta", "spl-payout-ta",
                     "spl-dest1-ta", "spl-dest2-ta"):
            h.wpf(priv / name, os.urandom(32))
    for name in ("payer", "governance", "user", "payout", "funding", "sponsor"):
        seed = os.urandom(32)
        h.wpf(priv / (name + ".key"), seed)
        keys[name] = str(Keypair.from_seed(seed).pubkey())
    programs = [h.POOL_ID, h.VERIFIER_ID, h.REGISTRY_ID, h.UPLOAD_ID]
    args = ["--listen", f"{loop}:{h.RPC_PORT}", "--cu-limit", "1299999", "--heap-size", "262144"]
    for index, (name, digest) in enumerate(h.PIN.items()):
        path = (h.V2_ELF_DIR if index < 2 else h.AUX_ELF_DIR) / name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        args.extend(["--program", f"{programs[index]}:{path}"])
    proc = start("v2-litesvm-rpc", args + ["--program", f"{h.NOOP_ID}:{h.NOOP_SO}"], "sim")
    wait(proc, lambda: h.rpc("getHealth") == "ok")
    genesis = h.rpc("getGenesisHash")
    for name in ("payer", "funding", "user", "sponsor"):
        h.wait_finalized(h.rpc("requestAirdrop", [keys[name], 50 * 10**9]))
    common = ["--pool", h.POOL_ID, "--registry", h.REGISTRY_ID, "--verifier", h.VERIFIER_ID,
              "--upload", h.UPLOAD_ID, "--expected-genesis", genesis]
    setup_args = ["setup", "--rpc", h.RPC_URL, "--key-dir", str(priv), "--record-dir",
                  str(work / "public"), "--registry-hash", h.PIN["aspis_registry.so"],
                  "--verifier-hash", h.PIN["aspis_r1_cost_probe_program.so"], "--activation-delay", "12"]
    if spl:
        setup_args.append("--spl")
    assert start("fixture_setup" if spl else "setup_v2", setup_args + common, "setup").wait(60) == 0
    demo = json.loads((work / "public/demo.json").read_text())
    keeper = config("keeper", dict(rpc_url=h.RPC_URL, allow_loopback_http=True, pool=h.POOL_ID,
        mint=demo["mint"], payer_key_path=str(priv / "payer.key"), journal_path=str(priv / "journal"),
        expected_genesis=genesis, cu_limit=1299999, cu_price_micro_lamports=0, confirm_timeout_ms=60000))
    return keys, common + ["--mint", demo["mint"]], demo, f"{bins / 'keeper_v2'}:{keeper}"


def services(keys, demo):
    global fault
    urls = []
    for i in range(2):
        server = http.server.ThreadingHTTPServer((loop, 0), Provider)
        server.index = i
        threading.Thread(target=server.serve_forever, daemon=True).start()
        urls.append(f"http://{loop}:{server.server_port}")
    cert = str(work / "cert.pem")
    key = str(work / "tls.pem")
    subprocess.run(["openssl", "req", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256",
                    "-nodes", "-x509", "-days", "1", "-subj", "/CN=localhost",
                    "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", key, "-out", cert],
                   check=True, stderr=subprocess.DEVNULL)
    os.environ["CURL_CA_BUNDLE"] = cert
    context = ssl.create_default_context(cafile=cert)
    sock = Path(tempfile.mkdtemp(prefix="signer-")) / "fund.sock"
    scfg = config("signer", dict(key_path=str(work / "private/funding.key"), socket_path=str(sock),
                  allowed_programs=["11111111111111111111111111111111"],
                  max_transfer_lamports=2_000_000_000, max_lamports_per_hour=10_000_000_000))
    fake = work / "empty"
    fake.touch(mode=0o600)
    alias = work / "alias"
    alias.symlink_to(fake)
    other_dir = sock.parent / "open"
    other_dir.mkdir()
    other_dir.chmod(0o755)
    for name, file, path in [("link", alias, sock), ("directory", work / "private/funding.key", other_dir / "bad")]:
        invalid = config(name, dict(key_path=str(file), socket_path=str(path),
                              allowed_programs=["11111111111111111111111111111111"]))
        assert start("signer_v2", [invalid], name).wait(5) != 0 and not path.exists()
    signer = start("signer_v2", [scfg], "signer")
    wait(signer, sock.is_socket)
    assert sock.stat().st_mode & 0o777 == 0o600
    assert start("signer_v2", [scfg], "collision").wait(5) != 0
    address = port()
    cfg = dict(listen=f"{loop}:{address}", rpc_urls=urls, rpc_threshold=2, allow_loopback_http=True,
               funding_signer_socket=str(sock), funding_pubkey=keys["funding"],
               pool=h.POOL_ID, mint=demo["mint"], unit=demo["unit"], registry_program=h.REGISTRY_ID,
               verifier=h.VERIFIER_ID, upload_program=h.UPLOAD_ID, payout_account=demo.get("payout_token_account", keys["payout"]),
               fee_table=[[demo["asset_id"], 0, 0]],
               tls_terminator=dict(cert_path=cert, key_path=key, min_tls_version="1.3",
                                   max_body_bytes=74000, request_timeout_secs=3, trusted_proxy_peers=[]),
               rate_limit=dict(window_secs=86400, per_ip_post=3, per_ip_get=500))
    os.environ["ASPIS_V2_DEV_INSECURE"] = "1"  # Cannot relax the service requirements.
    for name, change in [
        ("plain", {"tls_terminator": None}), ("single", {"rpc_urls": urls[:1], "rpc_threshold": 1}),
        ("local", {"funding_key_path": "forbidden"}), ("rate", {"rate_limit": {"per_ip_post": 0}}),
        ("proxy", {"tls_terminator": dict(cfg["tls_terminator"], trusted_proxy_peers=[loop])}),
        ("badcert", {"tls_terminator": dict(cfg["tls_terminator"], cert_path=str(scfg))}),
    ]:
        assert start("relayer_v2", [config(name, cfg | change)], name).wait(10) != 0, name

    def request(body=None, ip=loop, ctx=context):
        conn = http.client.HTTPSConnection(loop, address, context=ctx, timeout=5, source_address=(ip, 0))
        try:
            conn.request("GET" if body is None else "POST", "/fees" if body is None else "/account-facts",
                         body, {"X-Forwarded-For": f"192.0.2.{port() % 250}"})
            res = conn.getresponse()
            res.read()
            return res.status
        finally:
            conn.close()

    path = config("relayer", cfg)
    proc = start("relayer_v2", [path], "relayer")
    wait(proc, lambda: request() == 200)
    old = ssl.create_default_context(cafile=cert)
    old.maximum_version = ssl.TLSVersion.TLSv1_2
    for ctx in (ssl.create_default_context(), old):
        try:
            request(ctx=ctx)
            raise AssertionError("untrusted certificate or obsolete TLS accepted")
        except ssl.SSLError:
            pass
    with socket.create_connection((loop, address), timeout=5) as stream:
        stream.sendall(b"GET /fees HTTP/1.1\r\nHost: localhost\r\n\r\n")
        try:
            assert b"HTTP/" not in stream.recv(512)
        except ConnectionResetError:
            pass
    with context.wrap_socket(socket.create_connection((loop, address), timeout=6), server_hostname=loop) as slow:
        slow.sendall(b"GET /fees HTTP/1.1\r\n")
        assert slow.recv(1) == b""
    with context.wrap_socket(socket.create_connection((loop, address), timeout=6), server_hostname=loop) as big:
        big.sendall(b"POST /submit HTTP/1.1\r\nContent-Length: 74001\r\n\r\n")
        assert big.recv(100).startswith(b"HTTP/1.1 400")
    body = json.dumps({"address": keys["payer"]})
    other = "127.0.0.2"
    assert request(body, other) == 200
    for fault in ("getAccountInfo", "getMinimumBalanceForRentExemption"):
        assert request(body, other) == 503, fault
    fault = None
    assert request(body, other) == 429
    assert request(body) == 200
    proc.terminate()
    proc.wait(5)
    proc = start("relayer_v2", [path], "restart")
    wait(proc, lambda: request() == 200)
    assert request(body, other) == 429
    print("TLS, signed-service configuration, split reads and persistent IP limits passed", flush=True)
    extra = []
    if spl:
        sponsor_socket = sock.parent / "sponsor.sock"
        sc = config("sponsor", dict(key_path=str(work / "private/sponsor.key"),
            socket_path=str(sponsor_socket), allowed_programs=[h.POOL_ID,
            "ComputeBudget111111111111111111111111111111"]))
        sponsor = start("signer_v2", [sc], "sponsor")
        wait(sponsor, sponsor_socket.is_socket)
        cp = port()
        cc = config("cosigner", dict(listen=f"{loop}:{cp}", rpc_urls=urls, allow_loopback_http=True,
            deposit_sponsor_signer_socket=str(sponsor_socket), deposit_sponsor_pubkey=keys["sponsor"],
            pool=h.POOL_ID, mint=demo["mint"], asset_id=demo["asset_id"], unit=demo["unit"],
            cosign_state_path=str(work / "private/cosign-state"), tls_terminator=cfg["tls_terminator"]))
        cosigner = start("cosigner_v2", [cc], "cosigner")
        def ready():
            conn = http.client.HTTPSConnection(loop, cp, context=context, timeout=5)
            conn.request("GET", "/fees")
            return json.load(conn.getresponse())["deposit_sponsor"] == keys["sponsor"]
        wait(cosigner, ready)
        extra = ["--cosigner", f"https://{loop}:{cp}", "--source-ata", demo["source_token_account"]]
    return f"https://{loop}:{address}", urls[1], extra


def wallets(common, keeper, relayer, provider, extra):
    global fault
    auth = ["--passphrase-env", "TEST_UNLOCK"]
    os.environ["TEST_UNLOCK"] = os.urandom(24).hex()

    def cli(cmd, label, args, phrase="", ok=True):
        r = h.cli([cmd, "--store", str(work / label)] + auth + args, ok=ok, stdin=phrase)
        return json.loads(r.stdout) if ok else r.stderr

    def total(scan):
        return sum(int(row["value"]) for row in scan["totals"])

    def initialise(label):
        # Test the actual random-mode confirmation dialogue. Keep the backup out of logs.
        p = subprocess.Popen([h.CLI_BIN, "init", "--store", str(work / label)] + common + auth,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        phrase = ""
        for line in p.stderr:
            if len(line.split()) == 24:
                phrase = line.strip()
            if line.startswith("Confirm backup: type word #"):
                p.stdin.write(phrase.split()[int(line.split("#")[1].rstrip(":\n")) - 1] + "\n")
                p.stdin.flush()
        assert p.wait(10) == 0 and phrase
        h.SECRETS[label] = phrase
        h.wpf(work / (label + ".backup"), phrase.encode())
        return phrase, json.load(p.stdout)

    seed, initial = initialise("source")
    received_seed, recipient = initialise("recipient")
    chain = ["--rpc", h.RPC_URL]
    recovery = common + ["--rpc", provider]
    for label, phrase, extras in [
        ("short", "wrong", []), ("long", "x"*513, []), ("missing", "", []),
        ("mixed", seed, ["--key-file", "forbidden"]), ("checksum", "abandon " * 24, []),
    ]:
        cli("recover", label, recovery + extras, phrase, False)
        assert not (work / label / "identity.enc").exists()
    assert "empty wallet" in cli("recover", "source", recovery, seed, False)
    assert "genesis" in cli("recover", "no-chain", ["--rpc", provider] + common[:8] + common[10:], seed, False)
    assert cli("address", "source", [])["address"] == initial["address"]
    for lane, index, amount in [(0, 1, 1000), (1, 2, 2000)]:
        cli("deposit", "source", chain + extra + ["--payer", str(work / "private/user.key"),
            "--amount", str(amount), "--lane", str(lane), "--address", str(index)])
    assert total(cli("scan", "source", chain)) == 3000
    def transfer(label, amount):
        tr = cli("transfer", label, chain + ["--relayer", relayer, "--keeper", keeper,
                 "--to", recipient["address"], "--amount", str(amount), "--expect-fee", "0"])
        assert tr["proof_bytes"] == 65372 and tr["verify_cu"] <= 1299999
        return tr["verify_cu"]
    cu = [transfer("source", 500)]
    assert total(cli("scan", "recipient", chain)) == 500
    cli("deposit", "source", chain + extra + ["--payer", str(work / "private/user.key"),
        "--amount", "3500", "--address", "43", "--lane", "2"])
    os.environ["TEST_UNLOCK"] = os.urandom(24).hex()
    for fault, expected in [("getTransaction", "incomplete"), ("getSignaturesForAddress", "disagree"),
                            ("getProgramAccounts", "disagree"), ("cursor", "cursor")]:
        assert expected in cli("recover", fault, recovery, seed, False), fault
        assert not (work / fault / "identity.enc").exists()
    fault = None
    bad = recovery.copy()
    bad[bad.index("--expected-genesis") + 1] = "wrong"
    assert "genesis" in cli("recover", "wrong-genesis", bad, seed, False)
    start_time = time.monotonic()
    result = cli("recover", "fresh", recovery, seed)
    elapsed = time.monotonic() - start_time
    assert result["address"] == initial["address"] and result["next_address"] == 44
    assert total(result["scan"]) == 6000
    assert total(cli("scan", "fresh", chain)) == 6000
    cu.append(transfer("fresh", 3000))
    assert total(cli("scan", "fresh", chain)) == 3000
    assert total(cli("restore", "second", recovery, seed)["scan"]) == 3000
    start_time = time.monotonic()
    received = cli("recover", "incoming", recovery, received_seed)
    assert total(received["scan"]) == 3500
    print(json.dumps(dict(verify_cu=cu, incoming_seconds=round(time.monotonic()-start_time, 3), recover_seconds=round(elapsed, 3), next_address=44,
                          recovered_units=6000, remaining=3000)), flush=True)


if __name__ == "__main__":
    keys, common, demo, keeper = setup()
    relayer, provider, extra = services(keys, demo)
    wallets(common, keeper, relayer, provider, extra)
    if spl:
        assert (work / "sponsor.log").read_text().count("signed request") == 3
    for method in ("getGenesisHash", "getSlot", "getAccountInfo", "getMinimumBalanceForRentExemption",
                   "getLatestBlockhash", "getMultipleAccounts", "simulateTransaction", "getBalance",
                   "getSignatureStatuses", "getTransaction", "sendTransaction"):
        assert min(c[method] for c in counts) > 0, method
    assert (work / "signer.log").read_text().count("signed request") == 2
    assert len(list((work / "recovery-relayer").glob("*.retained"))) == 2
    print("PASS two signer requests and two retained staging keys")
