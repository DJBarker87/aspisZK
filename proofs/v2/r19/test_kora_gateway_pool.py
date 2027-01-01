#!/usr/bin/env python3
"""Unit tests for KeepAliveHttpPool, concurrent RPC checks, and rent caching in kora_aspis_gateway.py."""
from __future__ import annotations

import http.server
import importlib.util
import json
import pathlib
import struct
import threading
import time
from solders.keypair import Keypair
from solders.pubkey import Pubkey

REPO = pathlib.Path(__file__).resolve().parents[3]
GW_PATH = REPO / "proofs/v2/r17/kora_aspis_gateway.py"
spec = importlib.util.spec_from_file_location("kora_aspis_gateway", GW_PATH)
gw = importlib.util.module_from_spec(spec)
assert spec and spec.loader
spec.loader.exec_module(gw)


class _KeepAliveServer(http.server.ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True


def _start_mock_server(handler_cls):
    srv = _KeepAliveServer(("127.0.0.1", 0), handler_cls)
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, f"http://127.0.0.1:{srv.server_address[1]}"


def main() -> None:
    pool_pk = Pubkey.from_string("HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4")
    mint_pk = Pubkey.from_string(gw.NATIVE_SOL_MINT)
    master_pk = Pubkey.find_program_address([b"aspis-pair-forest-master-v1", bytes(mint_pk)], pool_pk)[0]
    kora_signer = str(Keypair().pubkey())
    payout_account = str(Keypair().pubkey())

    rpc_state = {
        "calls": [],
        "delay_s": 0.12,
        "slot": 1000,
        "marker_exists": False,
        "close_next": False,
        "active": 0,
        "max_active": 0,
        "lock": threading.Lock(),
    }

    class MockRpcHandler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *a):
            pass

        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(n)
            req = json.loads(raw)
            meth = req.get("method")
            with rpc_state["lock"]:
                if rpc_state["close_next"]:
                    rpc_state["close_next"] = False
                    self.close_connection = True
                    # Drop connection abruptly before sending status line to simulate idle close.
                    self.connection.close()
                    return
                rpc_state["calls"].append(meth)
                rpc_state["active"] += 1
                if rpc_state["active"] > rpc_state["max_active"]:
                    rpc_state["max_active"] = rpc_state["active"]
            try:
                if rpc_state["delay_s"] > 0:
                    time.sleep(rpc_state["delay_s"])
                if meth == "getSlot":
                    res = rpc_state["slot"]
                elif meth == "getMinimumBalanceForRentExemption":
                    res = 890880
                elif meth == "getAccountInfo":
                    val = {"lamports": 1000, "owner": gw.SYSTEM_PROGRAM, "executable": False, "data": ["", "base64"]} if rpc_state["marker_exists"] else None
                    res = {"context": {"slot": rpc_state["slot"]}, "value": val}
                else:
                    res = None
                out = json.dumps({"jsonrpc": "2.0", "id": req.get("id", 1), "result": res}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(out)))
                self.send_header("Connection", "keep-alive")
                self.end_headers()
                self.wfile.write(out)
            finally:
                with rpc_state["lock"]:
                    rpc_state["active"] -= 1

    class MockKoraHandler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *a):
            pass

        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            req = json.loads(self.rfile.read(n))
            meth = req.get("method")
            res = {"signer_address": kora_signer} if meth == "getPayerSigner" else {"ok": True}
            out = json.dumps({"jsonrpc": "2.0", "id": req.get("id", 1), "result": res}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.send_header("Connection", "keep-alive")
            self.end_headers()
            self.wfile.write(out)

    rpc_srv, rpc_url = _start_mock_server(MockRpcHandler)
    kora_srv, kora_url = _start_mock_server(MockKoraHandler)
    try:
        cfg = {
            "listen": "127.0.0.1:0",
            "kora_url": kora_url,
            "rpc_url": rpc_url,
            "pool": str(pool_pk),
            "upload_program": str(Keypair().pubkey()),
            "verifier": str(Keypair().pubkey()),
            "payout_account": payout_account,
            "asset_id": 1,
            "transfer_fee": 10,
            "withdrawal_fee": 10,
            "min_expiry_slots": 20,
        }
        st = gw.GatewayState(cfg)
        assert st.kora_signer == kora_signer

        # 1. fetch_account_facts: concurrent getAccountInfo + getMinimumBalanceForRentExemption on miss
        target_pk = str(Keypair().pubkey())
        t0 = time.monotonic()
        f1 = st.fetch_account_facts(target_pk)
        dt1 = time.monotonic() - t0
        assert f1["rent_exempt_min_0"] == 890880
        assert rpc_state["max_active"] >= 2, f"expected concurrent RPC calls, max_active={rpc_state['max_active']}"
        assert dt1 < 0.22, f"expected concurrent fetch_account_facts < 0.22s, got {dt1:.3f}s"

        # 2. Second fetch_account_facts reuses cached rent_0 (only 1 RPC call) and pooled socket
        rpc_state["calls"].clear()
        reused_before = st.rpc_pool.connections_reused
        f2 = st.fetch_account_facts(target_pk)
        assert f2["rent_exempt_min_0"] == 890880
        assert rpc_state["calls"] == ["getAccountInfo"], rpc_state["calls"]
        assert st.rpc_pool.connections_reused > reused_before

        # 3. validate_payment_terms runs getSlot + getAccountInfo concurrently
        rpc_state["calls"].clear()
        rpc_state["max_active"] = 0
        parsed = {
            "kind": "transfer",
            "pool": str(master_pk),
            "asset_id": 1,
            "nullifier_bytes": bytes([7] * 40),
            "fee_amount": 10,
            "fee_payout": payout_account,
            "expiry_slot": 1500,
        }
        t0 = time.monotonic()
        st.validate_payment_terms(parsed)
        dt_val = time.monotonic() - t0
        assert set(rpc_state["calls"]) == {"getSlot", "getAccountInfo"}, rpc_state["calls"]
        assert rpc_state["max_active"] >= 2, f"expected concurrent validate_payment_terms, max_active={rpc_state['max_active']}"
        assert dt_val < 0.22, f"expected concurrent validate_payment_terms < 0.22s, got {dt_val:.3f}s"

        # 4. Stale keep-alive socket retry succeeds transparently
        rpc_state["delay_s"] = 0.0
        rpc_state["close_next"] = True
        assert st.rpc_pool.rpc_post("getSlot", [{"commitment": "confirmed"}]) == 1000

        # 5. All security rejections remain enforced
        for label, mutate, want in [
            ("low fee", lambda p: p.update(fee_amount=9), "insufficient fee"),
            ("wrong payout", lambda p: p.update(fee_payout=kora_signer), "wrong fee payout"),
            ("expired slot", lambda p: p.update(expiry_slot=1020), "expiry_slot"),
        ]:
            bad = dict(parsed)
            mutate(bad)
            try:
                st.validate_payment_terms(bad)
                raise AssertionError(f"expected rejection for {label}")
            except ValueError as e:
                assert want in str(e), f"{label}: {e}"

        rpc_state["marker_exists"] = True
        try:
            st.validate_payment_terms(parsed)
            raise AssertionError("expected spent nullifier rejection")
        except ValueError as e:
            assert "already spent" in str(e), str(e)

        # 6. Kora pool reuses connections across repeated calls
        kora_reused_before = st.kora_pool.connections_reused
        for _ in range(5):
            st.kora_pool.rpc_post("getPayerSigner", {})
        assert st.kora_pool.connections_reused >= kora_reused_before + 5
        assert st.kora_pool.connections_created <= 2

        st.rpc_pool.close_all()
        st.kora_pool.close_all()
        st.executor.shutdown(wait=True)
        print("test_kora_gateway_pool: ALL PASS")
    finally:
        rpc_srv.shutdown()
        kora_srv.shutdown()


if __name__ == "__main__":
    main()
