#!/usr/bin/env python3
"""Public Aspis V2 demo front server (Devnet SOL + Edgenet ML-DSA-44 SOL).

Serves:
  - /demo/                  static Devnet V2 browser wallet
  - /demo/edgenet/          static Edgenet ML-DSA-44 V2 browser wallet
  - /demo/config.json       runtime Devnet config (points to /demo/rpc and public relayer)
  - /demo/edgenet/config.json runtime Edgenet config (points to /demo/edgenet/rpc and public relayer)
  - /demo/rpc               rate-limited, method-allowlisted Devnet JSON-RPC proxy (via loopback forwarder)
  - /demo/edgenet/rpc       rate-limited, method-allowlisted Edgenet JSON-RPC proxy (via loopback forwarder)
  - /demo/pool-index        public finalized Devnet Pool transaction index (gzipped)
  - /demo/edgenet/pool-index public finalized Edgenet Pool transaction index (gzipped)
  - /demo/flow-config       read-only finalized checkpoint/events state (NO on-demand checkpointing)
  - /demo/edgenet/flow-config read-only finalized Edgenet checkpoint/events state (NO on-demand checkpointing)
  - /demo/edgenet/faucet    strictly rate-limited ML-DSA-44 faucet (fixed 0.100 SOL, 1/IP/24h, 20/day global)
  - /demo/relay-status.json and /relay/status  watchdog status JSON (read-only)
  - /relay/devnet/*         proxy to loopback Devnet Kora paid-mode gateway
  - /relay/edgenet/*        proxy to loopback Edgenet ML-DSA-44 Kora paid-mode gateway

Hardening:
  - No keeper binary, no on-demand checkpointing, no test-provider endpoint, no receipt logging.
  - Strict site-origin CORS on /demo/* (rejects foreign Origin on POST/OPTIONS with 403).
  - COOP/COEP headers on /demo/* for multi-threaded SharedArrayBuffer STARK proving.
  - Per-IP + global sliding-window rate limits on RPC, sends, flow-config polling, and faucet.
  - Never logs request bodies, client IPs, keys, or upstream RPC URLs.

Usage:
  public_demo_server.py CONFIG.json
"""
from __future__ import annotations

import base64
import gzip
import http.client
import http.server
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor

B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def un58(s: str) -> bytes:
    if not isinstance(s, str) or not s:
        raise ValueError("empty base58")
    n = 0
    for c in s:
        idx = B58_ALPHABET.find(c)
        if idx < 0:
            raise ValueError("invalid base58 character")
        n = n * 58 + idx
    lead = len(s) - len(s.lstrip("1"))
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return (b"\x00" * lead) + raw


def validate_pubkey(s: str) -> str:
    raw = un58(s)
    if len(raw) != 32:
        raise ValueError("pubkey must decode to 32 bytes")
    return s


RPC_METHODS = frozenset({
    "getAccountInfo",
    "getMultipleAccounts",
    "getBalance",
    "getLatestBlockhash",
    "getSlot",
    "getBlockHeight",
    "isBlockhashValid",
    "getSignatureStatuses",
    "getTransaction",
    "getFeeForMessage",
    "getMinimumBalanceForRentExemption",
    "getProgramAccounts",
    "getSignaturesForAddress",
    "sendTransaction",
    "simulateTransaction",
    "getGenesisHash",
    "getHealth",
    "getTokenAccountBalance",
})

STATIC_TYPES = {
    ".js": "text/javascript; charset=utf-8",
    ".mjs": "text/javascript; charset=utf-8",
    ".wasm": "application/wasm",
    ".html": "text/html; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
}


class BodyTooLarge(ValueError):
    pass


class BadRequest(ValueError):
    pass


class ForwardPool:
    """Thread-safe HTTP/1.1 keep-alive connection pool to a loopback rpc_forwarder.py."""

    def __init__(self, addr: str, max_idle: int = 16) -> None:
        host, port_s = addr.rsplit(":", 1)
        if host not in ("127.0.0.1", "localhost", "::1"):
            raise ValueError(f"rpc_forward must be loopback, got {host!r}")
        self.host = host
        self.port = int(port_s)
        self.max_idle = max_idle
        self._lock = threading.Lock()
        self._idle: deque[http.client.HTTPConnection] = deque()

    def _new_conn(self, timeout: float) -> http.client.HTTPConnection:
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout)

    def _acquire(self, timeout: float) -> http.client.HTTPConnection:
        with self._lock:
            if self._idle:
                conn = self._idle.pop()
                if conn.sock is not None:
                    conn.timeout = timeout
                    return conn
        return self._new_conn(timeout)

    def _release(self, conn: http.client.HTTPConnection) -> None:
        with self._lock:
            if len(self._idle) < self.max_idle and conn.sock is not None:
                self._idle.append(conn)
                return
        try:
            conn.close()
        except Exception:
            pass

    def post(self, body: bytes, timeout: float = 60.0) -> bytes:
        headers = {
            "Content-Type": "application/json",
            "Connection": "keep-alive",
            "Content-Length": str(len(body)),
        }
        for attempt in range(2):
            conn = self._acquire(timeout) if attempt == 0 else self._new_conn(timeout)
            try:
                conn.request("POST", "/", body=body, headers=headers)
                resp = conn.getresponse()
                data = resp.read()
                if resp.status >= 500 or resp.will_close:
                    try:
                        conn.close()
                    except Exception:
                        pass
                else:
                    self._release(conn)
                if resp.status != 200:
                    raise RuntimeError(f"upstream RPC HTTP {resp.status}")
                return data
            except Exception:
                try:
                    conn.close()
                except Exception:
                    pass
                if attempt == 1:
                    raise
        raise RuntimeError("unreachable")


class RateLimiter:
    """Sliding-window per-IP and global rate limiter."""

    def __init__(self, limits: dict[str, list[int]]) -> None:
        # route -> (per_ip_hour, global_hour, per_ip_min)
        self.limits: dict[str, tuple[int, int, int]] = {}
        for k, v in limits.items():
            if len(v) == 2:
                self.limits[k] = (int(v[0]), int(v[1]), 0)
            else:
                self.limits[k] = (int(v[0]), int(v[1]), int(v[2]))
        self._hits: dict[tuple[str, str], deque[float]] = defaultdict(deque)
        self._burst: dict[tuple[str, str], deque[float]] = defaultdict(deque)
        self._lock = threading.Lock()

    def allow(self, route: str, ip: str) -> bool:
        per_ip, total, per_min = self.limits[route]
        now = time.monotonic()
        with self._lock:
            if per_min > 0:
                bq = self._burst[(route, ip)]
                while bq and now - bq[0] > 60.0:
                    bq.popleft()
                if len(bq) >= per_min:
                    return False
            for key, cap in (((route, ip), per_ip), ((route, "*"), total)):
                q = self._hits[key]
                while q and now - q[0] > 3600.0:
                    q.popleft()
                if len(q) >= cap:
                    return False
            self._hits[(route, ip)].append(now)
            self._hits[(route, "*")].append(now)
            if per_min > 0:
                self._burst[(route, ip)].append(now)
            return True


class ClusterContext:
    """State and read-only chain index for one cluster (devnet or edgenet)."""

    def __init__(self, name: str, cfg: dict) -> None:
        self.name = name
        self.web_dir = pathlib.Path(cfg["web_dir"]).resolve()
        self.rpc_pool = ForwardPool(cfg["rpc_forward"])
        self.tx_version = int(cfg.get("tx_version", 1))
        self.provider = cfg["provider"]
        self.relayers = list(cfg["relayers"])
        self.display = dict(cfg["display"])
        self.caps = dict(cfg.get("caps", {"max_deposit_units": 500, "max_payment_units": 500, "max_withdrawal_units": 500}))
        self.deployment = dict(cfg["deployment"])
        self.pool = self.deployment["pool"]
        self.master = self.deployment["pool_account"]
        self.master_bytes = un58(self.master)
        self.lanes = list(self.deployment["lanes"])
        if len(self.lanes) != 8:
            raise ValueError(f"{name}: expected 8 lane addresses")
        self.created_sig = self.deployment["pool_creation_signature"]
        self.faucet_cfg = cfg.get("faucet")

        # Event cache for flow-config (finalized leaves only)
        self._ev_lock = threading.Lock()
        self._tx_cache: dict[str, list[str]] = {}
        self._events_list: list[str] = []
        self._events_seen: set[str] = set()
        self._events_newest: str | None = None

        # Full pool tx index for fast wallet scanning (finalized only)
        self._idx_lock = threading.RLock()
        self._idx_sigs: list[str] = []
        self._idx_json: dict[str, str] = {}
        self._idx_creation: str | None = None
        self._idx_creation_slot: int | None = None
        self._idx_updated_at: float = 0.0

        # Faucet state (Edgenet only)
        self._faucet_lock = threading.Lock()
        self._faucet_state_path = pathlib.Path(self.faucet_cfg["state_file"]) if self.faucet_cfg else None
        self._faucet_address = self.faucet_cfg["faucet_address"] if self.faucet_cfg else None

    def rpc(self, method: str, params: list) -> object:
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        v = json.loads(self.rpc_pool.post(body, timeout=60.0))
        if "error" in v and v["error"] is not None:
            raise RuntimeError(f"{self.name} rpc {method} error")
        return v["result"]

    def tx_opts(self) -> dict:
        return {
            "encoding": "json",
            "commitment": "finalized",
            "maxSupportedTransactionVersion": self.tx_version,
        }

    def lanes_state(self) -> tuple[int, bool, list[int], list[int], int]:
        """Read ASM8 v5 master (384 B) and eight ASPF24L1 v3 lanes (928 B) at finalized commitment."""
        res = self.rpc("getMultipleAccounts", [[self.master] + self.lanes, {"encoding": "base64", "commitment": "finalized"}])
        slot = int(res.get("context", {}).get("slot", 0))
        vals = res["value"]
        if len(vals) != 9 or any(a is None or a["owner"] != self.pool for a in vals):
            raise RuntimeError("pool accounts missing")
        m = base64.b64decode(vals[0]["data"][0])
        if len(m) != 384 or m[:4] != b"ASM8" or m[4] != 5 or m[49] not in (0, 1):
            raise RuntimeError("master layout mismatch")
        seqs = []
        for i, a in enumerate(vals[1:]):
            b = base64.b64decode(a["data"][0])
            if len(b) != 928 or b[:8] != b"ASPF24L1" or b[8] != 3 or b[9] != i or b[40:72] != self.master_bytes:
                raise RuntimeError(f"lane {i} layout mismatch")
            seqs.append(struct.unpack_from("<Q", b, 80)[0])
        nxt = struct.unpack_from("<Q", m, 40)[0]
        has = m[49] == 1
        last = list(struct.unpack_from("<8Q", m, 320))
        return nxt, has, last, seqs, slot

    def pool_events(self, expected_count: int | None = None) -> list[str]:
        """Finalized width-24 deposit (AS2D) and terminal (ASQ24V01) instruction data in chain order."""
        with self._ev_lock:
            if expected_count is not None and len(self._events_list) == expected_count:
                return list(self._events_list)
            rows: list[dict] = []
            before = None
            until = self._events_newest
            while True:
                opts: dict = {"limit": 1000, "commitment": "finalized"}
                if until:
                    opts["until"] = until
                if before:
                    opts["before"] = before
                page = self.rpc("getSignaturesForAddress", [self.master, opts])
                rows.extend(page)
                if len(page) < 1000:
                    break
                before = page[-1]["signature"]
            new_sigs = [r["signature"] for r in reversed(rows) if r["err"] is None and r["signature"] not in self._events_seen]
            missing = [s for s in new_sigs if s not in self._tx_cache]
            if missing:
                txopts = self.tx_opts()
                with ThreadPoolExecutor(max_workers=6) as ex:
                    fetched = list(ex.map(lambda s: self.rpc("getTransaction", [s, txopts]), missing))
                for s, t in zip(missing, fetched):
                    if t is None:
                        continue
                    m = t["transaction"]["message"]
                    keys = list(m["accountKeys"])
                    loaded = (t.get("meta") or {}).get("loadedAddresses") or {}
                    for grp in ("writable", "readonly"):
                        keys.extend(loaded.get(grp, []))
                    found: list[str] = []
                    for ix in m["instructions"]:
                        if keys[ix["programIdIndex"]] != self.pool:
                            continue
                        if not ix["accounts"] or keys[ix["accounts"][0]] != self.master:
                            continue
                        d = un58(ix["data"])
                        if d[:4] == b"AS2D" or (len(d) == 433 and d[:8] == b"ASQ24V01"):
                            found.append(d.hex())
                    self._tx_cache[s] = found
            for s in new_sigs:
                if s not in self._tx_cache:
                    break
                self._events_seen.add(s)
                self._events_list.extend(self._tx_cache[s])
                self._events_newest = s
            return list(self._events_list)

    def flow_anchor(self) -> dict:
        """Read-only checkpoint state. Never invokes any keeper or sends any transaction."""
        nxt, has, last, seqs, slot = self.lanes_state()
        covered = sum(last)
        total = sum(seqs)
        if has:
            ev = self.pool_events(expected_count=total)
            if len(ev) >= total:
                ev = ev[:total]
                uncovered = max(0, total - covered)
                return {
                    "ready": uncovered == 0,
                    "waiting_for_checkpoint": uncovered > 0,
                    "checkpoint": nxt - 1,
                    "checkpoint_lane_sequences": list(last),
                    "live_lane_sequences": list(seqs),
                    "events": ev,
                    "anchor_events": ev if uncovered == 0 else None,
                    "covered_leaves": covered,
                    "total_leaves": total,
                    "uncheckpointed_leaves": uncovered,
                    "current_slot": slot,
                }
        return {
            "ready": False,
            "waiting_for_checkpoint": True,
            "last_checkpoint": (nxt - 1) if has else None,
            "checkpoint_lane_sequences": list(last) if has else None,
            "live_lane_sequences": list(seqs),
            "covered_leaves": covered,
            "total_leaves": total,
            "uncheckpointed_leaves": max(0, total - covered),
            "current_slot": slot,
        }

    def _creation_tx_json(self) -> tuple[str, int]:
        with self._idx_lock:
            if self._idx_creation is None:
                tx = self.rpc("getTransaction", [self.created_sig, self.tx_opts()])
                if tx is None:
                    raise RuntimeError("creation transaction unavailable")
                self._idx_creation = json.dumps(tx, separators=(",", ":"))
                self._idx_creation_slot = int(tx["slot"])
            return self._idx_creation, int(self._idx_creation_slot)

    def index_update(self) -> None:
        with self._idx_lock:
            _, lower = self._creation_tx_json()
            until = self._idx_sigs[0] if self._idx_sigs else None
            before = None
            rows: list[dict] = []
            while True:
                opts: dict = {"limit": 1000, "commitment": "finalized"}
                if until:
                    opts["until"] = until
                if before:
                    opts["before"] = before
                page = self.rpc("getSignaturesForAddress", [self.pool, opts])
                rows.extend(r for r in page if r["slot"] >= lower)
                if len(page) < 1000 or any(r["slot"] < lower for r in page):
                    break
                before = page[-1]["signature"]
            new_sigs = [r["signature"] for r in rows if r["signature"] not in self._idx_json]
            if new_sigs:
                txopts = self.tx_opts()
                with ThreadPoolExecutor(max_workers=6) as ex:
                    got = list(ex.map(lambda s: self.rpc("getTransaction", [s, txopts]), new_sigs))
                if any(t is None for t in got):
                    raise RuntimeError("index: transaction unavailable")
                for s, t in zip(new_sigs, got):
                    self._idx_json[s] = json.dumps(t, separators=(",", ":"))
                self._idx_sigs[:0] = new_sigs
            self._idx_updated_at = time.monotonic()

    def index_body(self, after: str) -> bytes:
        if not self._idx_updated_at:
            self.index_update()
        with self._idx_lock:
            creation_json, _ = self._creation_tx_json()
            sigs = list(self._idx_sigs)
            n = sigs.index(after) if after in sigs else len(sigs)
            txs = ",".join(self._idx_json[s] for s in reversed(sigs[:n]))
            found = "true" if (not after or after in sigs) else "false"
            newest = json.dumps(sigs[0] if sigs else None)
            created = json.dumps(self.created_sig)
        return (
            f'{{"count":{len(sigs)},"found":{found},"newest":{newest},'
            f'"creation":{{"signature":{created},"tx":{creation_json}}},"txs":[{txs}]}}'
        ).encode()

    def _load_faucet_state(self) -> dict:
        if not self._faucet_state_path or not self._faucet_state_path.exists():
            return {"ip": {}, "addr": {}, "global": []}
        try:
            return json.loads(self._faucet_state_path.read_text())
        except Exception:
            return {"ip": {}, "addr": {}, "global": []}

    def _save_faucet_state(self, st: dict) -> None:
        assert self._faucet_state_path is not None
        self._faucet_state_path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        tmp = self._faucet_state_path.with_suffix(".tmp")
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            json.dump(st, f)
        os.replace(tmp, self._faucet_state_path)

    def faucet_drip(self, ip: str, address: str) -> tuple[int, dict]:
        if not self.faucet_cfg:
            return 404, {"error": "Faucet not enabled on this network"}
        try:
            validate_pubkey(address)
        except ValueError:
            return 400, {"error": "Invalid Edgenet address"}

        forbidden = {
            self.pool,
            self.master,
            self.deployment.get("vault", ""),
            self.faucet_cfg.get("faucet_address", ""),
            self.faucet_cfg.get("relayer_payout", ""),
            "11111111111111111111111111111111",
        }
        if address in forbidden:
            return 400, {"error": "Address not eligible for faucet"}

        window = int(self.faucet_cfg.get("window_seconds", 86400))
        per_ip_cap = int(self.faucet_cfg.get("per_ip_per_window", 1))
        per_addr_cap = int(self.faucet_cfg.get("per_address_per_window", 1))
        global_cap = int(self.faucet_cfg.get("global_per_window", 20))
        drip_lamports = int(self.faucet_cfg.get("drip_lamports", 100_000_000))
        max_existing = int(self.faucet_cfg.get("max_existing_lamports", 50_000_000))
        min_reserve = int(self.faucet_cfg.get("min_reserve_lamports", 500_000_000))

        with self._faucet_lock:
            now = time.time()
            st = self._load_faucet_state()
            st["global"] = [t for t in st.get("global", []) if now - t < window]
            st["ip"] = {k: [t for t in v if now - t < window] for k, v in st.get("ip", {}).items() if any(now - t < window for t in v)}
            st["addr"] = {k: [t for t in v if now - t < window] for k, v in st.get("addr", {}).items() if any(now - t < window for t in v)}

            if len(st["ip"].get(ip, [])) >= per_ip_cap:
                return 429, {"error": "Faucet limit reached for this visitor (1 request per 24 hours)."}
            if len(st["addr"].get(address, [])) >= per_addr_cap:
                return 429, {"error": "Faucet limit reached for this address (1 request per 24 hours)."}
            if len(st["global"]) >= global_cap:
                return 429, {"error": "Daily demo faucet cap reached; try again tomorrow."}

            # Check recipient balance and faucet reserve before sending.
            rec_bal = int(self.rpc("getBalance", [address, {"commitment": "confirmed"}])["value"])
            if rec_bal >= max_existing:
                return 409, {"error": f"Address already holds {(rec_bal / 1e9):.3f} SOL."}

            if self._faucet_address:
                faucet_bal = int(self.rpc("getBalance", [self._faucet_address, {"commitment": "confirmed"}])["value"])
                if faucet_bal < min_reserve + drip_lamports:
                    return 503, {"error": "Demo faucet reserve is low; try again later."}

            # Execute 100% ML-DSA-44 transfer via pq_ops.
            out_fd, out_name = tempfile.mkstemp(prefix="faucet-", suffix=".json")
            os.close(out_fd)
            try:
                cmd = [
                    self.faucet_cfg["pq_ops_binary"],
                    "transfer",
                    self.faucet_cfg["rpc_url_file"],
                    self.faucet_cfg["key_path"],
                    address,
                    str(drip_lamports),
                    out_name,
                ]
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=90)
                receipt = json.loads(pathlib.Path(out_name).read_text())
            finally:
                try:
                    os.unlink(out_name)
                except OSError:
                    pass

            st["global"].append(now)
            st["ip"].setdefault(ip, []).append(now)
            st["addr"].setdefault(address, []).append(now)
            self._save_faucet_state(st)

            return 200, {
                "signature": receipt["signature"],
                "lamports": int(receipt.get("lamports", drip_lamports)),
                "address": address,
                "version": receipt.get("version", 2),
                "scheme": receipt.get("scheme", "ML-DSA-44"),
            }


def main() -> None:
    cfg = json.loads(pathlib.Path(sys.argv[1]).read_text())
    port = int(cfg["port"])
    public_hosts = set(cfg["public_hosts"])
    allowed_origins = set(cfg["allowed_origins"])
    status_file = pathlib.Path(cfg["relay_status_file"]) if cfg.get("relay_status_file") else None
    v2_relays = {k: tuple(v) for k, v in cfg.get("v2_relays", {}).items()}
    limiter = RateLimiter(cfg["limits"])

    clusters = {
        "devnet": ClusterContext("devnet", cfg["clusters"]["devnet"]),
        "edgenet": ClusterContext("edgenet", cfg["clusters"]["edgenet"]),
    }

    # Background index warmers (read-only, every 6 s).
    def start_poller(ctx: ClusterContext) -> None:
        def _loop() -> None:
            while True:
                try:
                    ctx.index_update()
                    ctx.pool_events()
                except Exception as e:
                    print(f"{ctx.name} index refresh failed: {type(e).__name__}", flush=True)
                time.sleep(6)

        threading.Thread(target=_loop, daemon=True).start()

    for c in clusters.values():
        start_poller(c)

    def ip_of(h: http.server.BaseHTTPRequestHandler) -> str:
        return h.headers.get("CF-Connecting-IP") or h.client_address[0]

    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def parse_request(self) -> bool:
            self._body_consumed = False
            return super().parse_request()

        def log_message(self, *args) -> None:
            pass

        def _cors_headers(self, allow_foreign: bool = False) -> tuple[bool, list[tuple[str, str]]]:
            origin = self.headers.get("Origin")
            if not origin:
                return True, []
            if origin in allowed_origins:
                return True, [
                    ("Access-Control-Allow-Origin", origin),
                    ("Vary", "Origin"),
                ]
            return allow_foreign, []

        def send_resp(
            self,
            code: int,
            body: bytes,
            ctype: str = "application/json",
            extra: list[tuple[str, str]] | None = None,
            coop_coep: bool = True,
        ) -> None:
            has_unread_body = not getattr(self, "_body_consumed", False) and (
                bool(self.headers.get("Transfer-Encoding"))
                or (self.headers.get("Content-Length") not in (None, "", "0"))
            )
            if has_unread_body:
                self.close_connection = True
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Referrer-Policy", "no-referrer")
            self.send_header("X-Frame-Options", "DENY")
            if coop_coep:
                self.send_header("Cross-Origin-Opener-Policy", "same-origin")
                self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
                self.send_header("Cross-Origin-Resource-Policy", "same-origin")
            if extra:
                for k, v in extra:
                    self.send_header(k, v)
            if self.close_connection:
                self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

        def send_json(self, obj: object, code: int = 200, extra: list[tuple[str, str]] | None = None, coop_coep: bool = True) -> None:
            self.send_resp(code, json.dumps(obj).encode(), "application/json", extra=extra, coop_coep=coop_coep)

        def read_body(self, cap: int) -> bytes:
            if self.headers.get("Transfer-Encoding"):
                raise BadRequest("transfer-encoding not supported")
            raw_cl = self.headers.get("Content-Length", "0")
            try:
                n = int(raw_cl)
            except ValueError:
                raise BadRequest("invalid content-length")
            if n < 0:
                raise BadRequest("invalid content-length")
            if n > cap:
                raise BodyTooLarge("body too large")
            data = self.rfile.read(n)
            if len(data) == n:
                self._body_consumed = True
            return data

        def match_v2_relay(self, path: str) -> tuple[str | None, tuple[str, int] | None]:
            for prefix, target in v2_relays.items():
                if path == prefix or path.startswith(prefix + "/"):
                    return prefix, target
            return None, None

        def proxy_v2_relay(self, prefix: str, target: tuple[str, int], u: urllib.parse.SplitResult, body: bytes) -> None:
            sub = u.path[len(prefix):] or "/"
            if u.query:
                sub += "?" + u.query
            hdrs = {"Content-Length": str(len(body))}
            ct = self.headers.get("Content-Type")
            if ct:
                hdrs["Content-Type"] = ct
            origin = self.headers.get("Origin")
            if origin:
                hdrs["Origin"] = origin
            c = http.client.HTTPConnection(target[0], int(target[1]), timeout=120)
            try:
                c.request(self.command, sub, body, hdrs)
                r = c.getresponse()
                b = r.read()
                extra = []
                for h in (
                    "Access-Control-Allow-Origin",
                    "Access-Control-Allow-Methods",
                    "Access-Control-Allow-Headers",
                    "Cross-Origin-Resource-Policy",
                    "Vary",
                ):
                    val = r.getheader(h)
                    if val is not None:
                        extra.append((h, val))
                self.send_resp(r.status, b, r.getheader("Content-Type", "application/json"), extra=extra, coop_coep=False)
            finally:
                c.close()

        def resolve_cluster_route(self, path: str) -> tuple[ClusterContext | None, str | None, str | None]:
            if path.startswith("/demo/edgenet/"):
                return clusters["edgenet"], "/demo/edgenet", path[len("/demo/edgenet/"):]
            if path.startswith("/demo/"):
                return clusters["devnet"], "/demo", path[len("/demo/"):]
            return None, None, None

        def serve_static(self, ctx: ClusterContext, rel: str) -> None:
            if not rel:
                rel = "index.html"
            p = (ctx.web_dir / rel).resolve()
            if ctx.web_dir not in p.parents and p != ctx.web_dir:
                return self.send_resp(404, b"not found", "text/plain")
            if not p.is_file():
                return self.send_resp(404, b"not found", "text/plain")
            ctype = STATIC_TYPES.get(p.suffix, "application/octet-stream")
            self.send_resp(200, p.read_bytes(), ctype)

        def do_OPTIONS(self) -> None:
            u = urllib.parse.urlsplit(self.path)
            prefix, target = self.match_v2_relay(u.path)
            if prefix and target:
                try:
                    return self.proxy_v2_relay(prefix, target, u, b"")
                except Exception:
                    return self.send_resp(502, b"bad gateway", "text/plain", coop_coep=False)
            if u.path.startswith("/demo/"):
                ok, cors = self._cors_headers(allow_foreign=False)
                if not ok or not cors:
                    return self.send_resp(403, b"origin refused", "text/plain")
                extra = cors + [
                    ("Access-Control-Allow-Methods", "GET, POST, OPTIONS"),
                    ("Access-Control-Allow-Headers", "Content-Type"),
                    ("Access-Control-Max-Age", "600"),
                ]
                return self.send_resp(204, b"", "text/plain", extra=extra)
            self.send_resp(404, b"not found", "text/plain")

        def do_GET(self) -> None:
            u = urllib.parse.urlsplit(self.path)
            q = urllib.parse.parse_qs(u.query)
            ip = ip_of(self)
            try:
                if u.path == "/demo":
                    return self.send_resp(301, b"", "text/plain", extra=[("Location", "/demo/")])
                if u.path == "/demo/edgenet":
                    return self.send_resp(301, b"", "text/plain", extra=[("Location", "/demo/edgenet/")])
                if u.path in ("/demo/relay-status.json", "/relay/status"):
                    if not limiter.allow("status", ip):
                        return self.send_resp(429, b"rate limit", "text/plain")
                    if not status_file or not status_file.is_file():
                        return self.send_resp(404, b"not found", "text/plain")
                    _, cors = self._cors_headers(allow_foreign=True)
                    return self.send_resp(200, status_file.read_bytes(), "application/json", extra=cors, coop_coep=False)

                prefix, target = self.match_v2_relay(u.path)
                if prefix and target:
                    if not limiter.allow("relay_proxy", ip):
                        return self.send_resp(429, b"rate limit", "text/plain", coop_coep=False)
                    return self.proxy_v2_relay(prefix, target, u, b"")

                ctx, mount, sub = self.resolve_cluster_route(u.path)
                if ctx is None or mount is None or sub is None:
                    return self.send_resp(404, b"not found", "text/plain")

                _, cors = self._cors_headers(allow_foreign=True)

                if sub == "config.json":
                    host_hdr = self.headers.get("Host") or ""
                    host = host_hdr.split(":")[0]
                    if host in ("127.0.0.1", "localhost"):
                        endpoint = f"http://{host_hdr}{mount}/rpc"
                    elif host in public_hosts:
                        endpoint = f"https://{host}{mount}/rpc"
                    else:
                        return self.send_resp(400, b"host", "text/plain")
                    faucet_pub = None
                    if ctx.faucet_cfg:
                        faucet_pub = {
                            "url": "./faucet",
                            "amount_lamports": int(ctx.faucet_cfg.get("drip_lamports", 100_000_000)),
                            "window_seconds": int(ctx.faucet_cfg.get("window_seconds", 86400)),
                        }
                    return self.send_json(
                        {
                            "endpoint": endpoint,
                            "provider": ctx.provider,
                            "relayer": ctx.relayers[0] if ctx.relayers else None,
                            "relayers": ctx.relayers,
                            "cluster": ctx.name,
                            "display": ctx.display,
                            "caps": ctx.caps,
                            "faucet": faucet_pub,
                            "deployment": ctx.deployment,
                        },
                        extra=cors,
                    )

                if sub == "pool-index":
                    if not limiter.allow("rpc", ip):
                        return self.send_resp(429, b"rate limit", "text/plain")
                    body = ctx.index_body((q.get("after") or [""])[0])
                    extra = list(cors)
                    if "gzip" in (self.headers.get("Accept-Encoding") or ""):
                        body = gzip.compress(body, 3)
                        extra.append(("Content-Encoding", "gzip"))
                    return self.send_resp(200, body, "application/json", extra=extra)

                if sub == "flow-config":
                    if not limiter.allow("flow", ip):
                        return self.send_resp(429, b"rate limit", "text/plain")
                    wallet_s = (q.get("wallet") or [""])[0]
                    try:
                        validate_pubkey(wallet_s)
                    except ValueError:
                        return self.send_json({"error": "invalid wallet"}, code=400, extra=cors)
                    step = (q.get("step") or [""])[0]
                    out: dict = {"source": wallet_s}
                    if step in ("payment", "withdrawal"):
                        out.update(ctx.flow_anchor())
                    return self.send_json(out, extra=cors)

                if sub == "test-provider.json" or sub == "provider-test.js":
                    return self.send_resp(404, b"not found", "text/plain")

                return self.serve_static(ctx, sub)
            except Exception as e:
                print("GET failed", type(e).__name__, flush=True)
                self.send_resp(500, b"error", "text/plain")

        def do_POST(self) -> None:
            u = urllib.parse.urlsplit(self.path)
            ip = ip_of(self)
            try:
                prefix, target = self.match_v2_relay(u.path)
                if prefix and target:
                    if not limiter.allow("relay_proxy", ip):
                        return self.send_resp(429, b"rate limit", "text/plain", coop_coep=False)
                    body = self.read_body(131072)
                    return self.proxy_v2_relay(prefix, target, u, body)

                ctx, _mount, sub = self.resolve_cluster_route(u.path)
                if ctx is None or sub is None:
                    return self.send_resp(404, b"not found", "text/plain")

                ok, cors = self._cors_headers(allow_foreign=False)
                if not ok:
                    return self.send_json({"error": "origin refused"}, code=403)

                if sub == "rpc":
                    body = self.read_body(65536)
                    try:
                        v = json.loads(body)
                    except ValueError:
                        return self.send_json({"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "parse error"}}, code=400, extra=cors)
                    if not isinstance(v, dict) or v.get("method") not in RPC_METHODS:
                        return self.send_json({"jsonrpc": "2.0", "id": None, "error": {"code": -32601, "message": "method not offered"}}, code=400, extra=cors)
                    method = v["method"]
                    params = v.get("params", [])
                    if not isinstance(params, list):
                        return self.send_json({"jsonrpc": "2.0", "id": v.get("id"), "error": {"code": -32602, "message": "invalid params"}}, code=400, extra=cors)
                    if method == "getProgramAccounts":
                        if not params or params[0] != ctx.pool:
                            return self.send_json({"jsonrpc": "2.0", "id": v.get("id"), "error": {"code": -32602, "message": "program not offered"}}, code=400, extra=cors)
                    if method == "getSignaturesForAddress":
                        if not params or params[0] not in (ctx.pool, ctx.master):
                            return self.send_json({"jsonrpc": "2.0", "id": v.get("id"), "error": {"code": -32602, "message": "address not offered"}}, code=400, extra=cors)
                    bucket = "send" if method in ("sendTransaction", "simulateTransaction") else "rpc"
                    if not limiter.allow(bucket, ip):
                        return self.send_resp(429, b"rate limit", "text/plain", extra=cors)
                    payload = json.dumps({"jsonrpc": "2.0", "id": v.get("id", 1), "method": method, "params": params}).encode()
                    out = ctx.rpc_pool.post(payload, timeout=60.0)
                    return self.send_resp(200, out, "application/json", extra=cors)

                if sub == "faucet":
                    body = self.read_body(512)
                    try:
                        v = json.loads(body)
                    except ValueError:
                        return self.send_json({"error": "invalid json"}, code=400, extra=cors)
                    if not isinstance(v, dict) or not isinstance(v.get("address"), str):
                        return self.send_json({"error": "address required"}, code=400, extra=cors)
                    code, resp = ctx.faucet_drip(ip, v["address"].strip())
                    return self.send_json(resp, code=code, extra=cors)

                # flow-receipt and warm-checkpoint intentionally disabled (404).
                return self.send_resp(404, b"not found", "text/plain", extra=cors)
            except BodyTooLarge:
                try:
                    self.send_resp(413, b"payload too large", "text/plain")
                except Exception:
                    pass
            except BadRequest as e:
                try:
                    self.send_resp(400, str(e).encode(), "text/plain")
                except Exception:
                    pass
            except Exception as e:
                print("POST failed", type(e).__name__, flush=True)
                try:
                    self.send_resp(500, b"error", "text/plain")
                except Exception:
                    pass

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler)
    print(f"public_demo_server ready on 127.0.0.1:{port}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
