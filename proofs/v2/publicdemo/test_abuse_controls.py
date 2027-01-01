#!/usr/bin/env python3
"""Verify public demo abuse controls against the staged loopback server.

Checks:
  - Strict site-origin CORS on /demo/* (rejects foreign Origin with 403; echoes allowed Origin)
  - Allowlisted RPC methods only; rejects batch arrays, wrong getProgramAccounts program,
    wrong getSignaturesForAddress address, and oversized bodies (413)
  - Per-IP RPC burst rate limit triggers 429 (using a synthetic test IP header)
  - Faucet per-IP 24h limit (429), already-funded check (409), invalid/forbidden addresses (400)
  - Disabled test-provider, warm-checkpoint, and flow-receipt routes return 404
  - Amount caps present in both Devnet and Edgenet config.json
  - COOP/COEP headers present on /demo/ and /demo/edgenet/

Usage:
  test_abuse_controls.py --base http://127.0.0.1:29730 --out-json REPORT.json
"""
from __future__ import annotations

import argparse
import http.client
import json
import pathlib
import sys
import urllib.parse


def req(base: str, method: str, path: str, body: bytes = b"", headers: dict[str, str] | None = None) -> tuple[int, dict[str, str], bytes]:
    u = urllib.parse.urlsplit(base)
    c = http.client.HTTPConnection(u.hostname, u.port or 80, timeout=30)
    hdrs = dict(headers or {})
    if body:
        hdrs.setdefault("Content-Type", "application/json")
        hdrs["Content-Length"] = str(len(body))
    else:
        hdrs["Content-Length"] = "0"
    try:
        c.request(method, path, body=body, headers=hdrs)
        r = c.getresponse()
        data = r.read()
        rh = {k.lower(): v for k, v in r.getheaders()}
        return r.status, rh, data
    finally:
        c.close()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="http://127.0.0.1:29730")
    ap.add_argument("--allowed-origin", default="https://aspis.djbmaths.uk")
    ap.add_argument("--funded-edgenet-addr", default="EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns")
    ap.add_argument("--out-json", required=True, type=pathlib.Path)
    args = ap.parse_args()

    checks: list[dict] = []

    def rec(name: str, ok: bool, detail: object) -> None:
        checks.append({"name": name, "ok": ok, "detail": detail})
        print(f"{'PASS' if ok else 'FAIL'} {name}: {detail}", flush=True)

    # 1. CORS & COOP/COEP
    st, hdrs, _ = req(args.base, "GET", "/demo/")
    rec("devnet_coop_coep", st == 200 and hdrs.get("cross-origin-opener-policy") == "same-origin" and hdrs.get("cross-origin-embedder-policy") == "require-corp",
        {"status": st, "coop": hdrs.get("cross-origin-opener-policy"), "coep": hdrs.get("cross-origin-embedder-policy")})

    st, hdrs, _ = req(args.base, "OPTIONS", "/demo/rpc", headers={"Origin": "https://evil.example"})
    rec("cors_foreign_options_rejected", st == 403 and "access-control-allow-origin" not in hdrs, {"status": st})

    st, hdrs, _ = req(args.base, "POST", "/demo/rpc", body=b'{"jsonrpc":"2.0","id":1,"method":"getHealth","params":[]}', headers={"Origin": "https://evil.example"})
    rec("cors_foreign_post_rejected", st == 403 and "access-control-allow-origin" not in hdrs, {"status": st})

    st, hdrs, _ = req(args.base, "POST", "/demo/edgenet/faucet", body=b'{"address":"11111111111111111111111111111111"}', headers={"Origin": "https://evil.example"})
    rec("cors_foreign_faucet_rejected", st == 403, {"status": st})

    st, hdrs, _ = req(args.base, "OPTIONS", "/demo/rpc", headers={"Origin": args.allowed_origin})
    rec("cors_allowed_options_exact_origin", st == 204 and hdrs.get("access-control-allow-origin") == args.allowed_origin,
        {"status": st, "acao": hdrs.get("access-control-allow-origin")})

    # 2. RPC method / batch / program / address / body size restrictions
    st, _, data = req(args.base, "POST", "/demo/rpc", body=b'{"jsonrpc":"2.0","id":1,"method":"getClusterNodes","params":[]}', headers={"Origin": args.allowed_origin})
    rec("rpc_disallowed_method", st == 400, {"status": st, "body": data.decode("utf-8", "replace")[:120]})

    st, _, data = req(args.base, "POST", "/demo/rpc", body=b'[{"jsonrpc":"2.0","id":1,"method":"getHealth","params":[]}]', headers={"Origin": args.allowed_origin})
    rec("rpc_batch_rejected", st == 400, {"status": st})

    st, _, data = req(args.base, "POST", "/demo/rpc", body=b'{"jsonrpc":"2.0","id":1,"method":"getProgramAccounts","params":["11111111111111111111111111111111"]}', headers={"Origin": args.allowed_origin})
    rec("rpc_wrong_program_rejected", st == 400, {"status": st})

    st, _, data = req(args.base, "POST", "/demo/rpc", body=b'{"jsonrpc":"2.0","id":1,"method":"getSignaturesForAddress","params":["11111111111111111111111111111111"]}', headers={"Origin": args.allowed_origin})
    rec("rpc_wrong_sig_address_rejected", st == 400, {"status": st})

    st, _, _ = req(args.base, "POST", "/demo/rpc", body=b"x" * 70000, headers={"Origin": args.allowed_origin})
    rec("rpc_oversized_body_413", st == 413, {"status": st})

    # 3. Per-IP RPC burst rate limit (180/min) on synthetic test IP
    import time
    burst_ip = f"198.51.100.{(int(time.time()) % 200) + 20}"
    rl_status = None
    rl_at = 0
    for i in range(1, 195):
        st, _, _ = req(
            args.base,
            "POST",
            "/demo/rpc",
            body=b'{"jsonrpc":"2.0","id":1,"method":"getHealth","params":[]}',
            headers={"Origin": args.allowed_origin, "CF-Connecting-IP": burst_ip},
        )
        if st == 429:
            rl_status = st
            rl_at = i
            break
    rec("rpc_per_ip_rate_limit_429", rl_status == 429 and rl_at == 181, {"triggered_at_request": rl_at, "status": rl_status})

    # 4. Faucet abuse controls (after Edgenet visitor test took 1 drip from 127.0.0.1)
    st, _, data = req(args.base, "POST", "/demo/edgenet/faucet", body=b'{"address":"not-a-valid-key"}', headers={"Origin": args.allowed_origin, "CF-Connecting-IP": "198.51.100.11"})
    rec("faucet_bad_address_400", st == 400, {"status": st, "body": data.decode("utf-8", "replace")})

    st, _, data = req(args.base, "POST", "/demo/edgenet/faucet", body=b'{"address":"2yBA9WwM5oz5stx6yTN2QXbu8T87fCnvxvfKgAYMBRzn"}', headers={"Origin": args.allowed_origin, "CF-Connecting-IP": "198.51.100.12"})
    rec("faucet_forbidden_vault_400", st == 400, {"status": st, "body": data.decode("utf-8", "replace")})

    st, _, data = req(args.base, "POST", "/demo/edgenet/faucet", body=json.dumps({"address": args.funded_edgenet_addr}).encode(), headers={"Origin": args.allowed_origin, "CF-Connecting-IP": "198.51.100.13"})
    rec("faucet_already_funded_409", st == 409, {"status": st, "body": data.decode("utf-8", "replace")})

    st, _, data = req(args.base, "POST", "/demo/edgenet/faucet", body=b'{"address":"BTeXRJdXRt2UtXmGVEfyEczBqDc33p56vgBC9NB6Mwt8"}', headers={"Origin": args.allowed_origin})
    rec("faucet_per_ip_24h_limit_429", st == 429, {"status": st, "body": data.decode("utf-8", "replace")})

    # 5. Disabled routes return 404
    for label, m, p in [
        ("no_devnet_test_provider_json", "GET", "/demo/test-provider.json"),
        ("no_devnet_provider_test_js", "GET", "/demo/provider-test.js"),
        ("no_edgenet_test_provider_json", "GET", "/demo/edgenet/test-provider.json"),
        ("no_edgenet_provider_test_js", "GET", "/demo/edgenet/provider-test.js"),
        ("no_warm_checkpoint", "POST", "/demo/warm-checkpoint"),
        ("no_flow_receipt", "POST", "/demo/flow-receipt"),
    ]:
        st, _, _ = req(args.base, m, p, headers={"Origin": args.allowed_origin})
        rec(label, st == 404, {"status": st})

    # 5b. Unconsumed POST body closes keep-alive socket cleanly (prevents 501 / missing-COEP behind reverse proxies)
    u = urllib.parse.urlsplit(args.base)
    ka = http.client.HTTPConnection(u.hostname, u.port or 80, timeout=30)
    try:
        ka_body = b'{"run":"1","step":"deposit","ok":true}'
        ka.request(
            "POST",
            "/demo/flow-receipt",
            body=ka_body,
            headers={"Origin": args.allowed_origin, "Content-Type": "application/json", "Content-Length": str(len(ka_body))},
        )
        r1 = ka.getresponse()
        r1.read()
        ka.request("GET", "/demo/worker.js?flow")
        r2 = ka.getresponse()
        r2.read()
        rec(
            "keepalive_unread_post_closes_cleanly",
            r1.status == 404
            and (r1.getheader("Connection") or "").lower() == "close"
            and r2.status == 200
            and r2.getheader("Cross-Origin-Embedder-Policy") == "require-corp",
            {
                "post_status": r1.status,
                "post_connection": r1.getheader("Connection"),
                "next_get_status": r2.status,
                "next_coep": r2.getheader("Cross-Origin-Embedder-Policy"),
            },
        )
    finally:
        ka.close()

    # 6. Amount caps in runtime config.json
    for label, path in [("devnet_caps", "/demo/config.json"), ("edgenet_caps", "/demo/edgenet/config.json")]:
        st, _, data = req(args.base, "GET", path)
        cfg = json.loads(data)
        caps = cfg.get("caps", {})
        rec(
            label,
            st == 200 and caps.get("max_deposit_units") == 500 and caps.get("max_payment_units") == 500 and caps.get("max_withdrawal_units") == 500,
            {"status": st, "caps": caps},
        )

    # 7. Relay status & public relayer proxy preserved
    st, _, data = req(args.base, "GET", "/demo/relay-status.json")
    rec("relay_status_json_served", st == 200 and json.loads(data).get("ok") is True, {"status": st})
    st, _, data = req(args.base, "GET", "/relay/devnet/fees")
    d_fees = json.loads(data)
    rec("relay_devnet_proxy_preserved", st == 200 and d_fees.get("protocol") == "kora" and bool(d_fees.get("fee_table")), {"status": st, "protocol": d_fees.get("protocol"), "scheme": d_fees.get("signature_scheme")})
    st, _, data = req(args.base, "GET", "/relay/edgenet/fees")
    e_fees = json.loads(data)
    rec("relay_edgenet_proxy_preserved", st == 200 and e_fees.get("protocol") == "kora" and e_fees.get("signature_scheme") == "ml-dsa-44" and bool(e_fees.get("fee_table")), {"status": st, "protocol": e_fees.get("protocol"), "scheme": e_fees.get("signature_scheme")})

    report = {"ok": all(c["ok"] for c in checks), "passed": sum(c["ok"] for c in checks), "total": len(checks), "checks": checks}
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(report, indent=2) + "\n")
    if not report["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
