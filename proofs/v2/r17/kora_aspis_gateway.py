#!/usr/bin/env python3
"""Paid-mode Aspis V2 gateway for Kora paymasters (Client R17).

Runs in front of an unmodified stock Solana Foundation Kora v3.1.0 server bound to loopback
(`tx_version = 1`, Ed25519, `price.type = "free"`) on devnet/mainnet, or in front of
`kora_mldsa44_signer` (`tx_version = 2`, ML-DSA-44) on Edgenet:
  - Advertises `GET /fees` with the operator's `payout_account`, `fee_table`, `kora_signer`,
    `protocol: "kora"`, `tx_version`, `signature_scheme`, and `carrier_program`.
  - Serves `POST /account-facts` so wallets can inspect withdrawal destination accounts without
    revealing the destination address to their own RPC provider.
  - Accepts `POST /aspis/session` presenting the 429-byte `PairForestTerminalRequest24`
    and staging seed before Stage 1, checking that:
      * `pool` and `asset_id` match the operator's configured pool,
      * `fee_amount` meets `transfer_fee` (or `withdrawal_fee`),
      * `fee_payout_token_account` equals the operator's `payout_account`,
      * `expiry_slot` is strictly above `current_slot + min_expiry_slots`,
      * the on-chain nullifier marker PDA does not already exist.
  - Parses every Solana Transaction V1 (`0x81`) or V2 (`0x82`) wire message sent to
    `signTransaction` or `signAndSendTransaction` and forwards to Kora ONLY if every
    instruction belongs to one of four allowed Aspis operations:
      1. Stage 1 `CreateAccountWithSeed` for an authorized session's `(proof_pk, vcheck_pk)`
      2. Stage 2 `upload_write` (tag 1) for an authorized session's `proof_pk`
      3. Stage 3 `[ASC8, ASQ2]` settlement whose embedded `PairForestTerminalRequest24`
         independently passes every fee, payout-account, expiry, and writable-account check
      4. Stage 4 `upload_close` (tag 2) / `verifier_close_checkpoint` (tag 7) returning
         rent to the Kora signer (always allowed).
  - Rejects unpaid, underpaid, wrong-payout, or unauthorized transactions with JSON-RPC
    error `-32001` before they reach Kora.
"""
from __future__ import annotations

import base64
from collections import deque
import concurrent.futures
import hashlib
import http.client
import http.server
import json
import os
import pathlib
import ssl
import struct
import sys
import threading
import time
import urllib.parse
import urllib.request
from solders.pubkey import Pubkey

SYSTEM_PROGRAM = "11111111111111111111111111111111"
TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
NOOP_PROGRAM = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
NATIVE_SOL_MINT = str(Pubkey.from_bytes(b"aspis-pool-native-sol-asset-v1\0\0"))
MAGIC_REQUEST_24 = b"ASQ24V01"
MAGIC_TRANSFER_24 = b"ASP24PT1"
MAGIC_WITHDRAWAL_24 = b"ASP24WD1"
MARKER_24_SEED_DOMAIN = b"aspis-marker-seed-24"
REQUEST_24_BYTES = 429
PAYMENT_24_OFFSET = 113
PAYMENT_24_BYTES = 316
VCHECK_ACCOUNT_BYTES = 1768
PROOF_BLOB_BYTES = 848 + 65372
ML_DSA_44_TYPED_SIG_LEN = 3734


def derive_marker_24(pool_pk: Pubkey, master_pk: Pubkey, nullifier_40: bytes) -> Pubkey:
    """Exact B1 width-24 nullifier marker address (pair_forest_w24.rs:378-413)."""
    digest = hashlib.sha256(MARKER_24_SEED_DOMAIN + bytes(master_pk) + nullifier_40).digest()
    seed = bytearray(32)
    for chunk in range(4):
        word = 0
        for b in range(7):
            word = (word << 8) | digest[7 * chunk + b]
        for grp in range(8):
            seed[8 * chunk + grp] = (word >> (7 * (7 - grp))) & 0x7F
    return Pubkey.create_with_seed(master_pk, seed.decode("ascii"), pool_pk)


def decode_v1_or_v2_transaction(wire: bytes, expected_version: int) -> dict:
    """Decode a Solana Transaction V1 (`0x81`) or V2 (`0x82`) wire buffer into keys and instructions."""
    want_byte = 0x82 if expected_version == 2 else 0x81
    if len(wire) < 42 or wire[0] != want_byte:
        raise ValueError(f"expected Solana Transaction V{expected_version} (0x{want_byte:02x})")
    n_sig, n_ro_sig, n_ro_unsig = wire[1], wire[2], wire[3]
    mask = struct.unpack_from("<I", wire, 4)[0]
    if (mask >> 5) != 0:
        raise ValueError(f"unsupported config mask 0x{mask:x}")
    n_ix = wire[40]
    n_addr = wire[41]
    off = 42
    if n_addr > 64 or n_ix > 64 or n_sig == 0 or n_sig > 12:
        raise ValueError("transaction header bounds invalid")
    if off + n_addr * 32 > len(wire):
        raise ValueError("truncated account keys")
    keys = [str(Pubkey.from_bytes(wire[off + 32 * i : off + 32 * (i + 1)])) for i in range(n_addr)]
    off += n_addr * 32

    cfg_size = 0
    if (mask & 0b11) == 0b11:
        cfg_size += 8
    elif (mask & 0b11) != 0:
        raise ValueError("partial priority fee mask")
    if mask & 0b100:
        cfg_size += 4
    if mask & 0b1000:
        cfg_size += 4
    if mask & 0b10000:
        cfg_size += 4
    off += cfg_size
    if off + n_ix * 4 > len(wire):
        raise ValueError("truncated instruction headers")

    ix_hdrs = []
    for _ in range(n_ix):
        prog_idx, n_accts, data_len = struct.unpack_from("<BBH", wire, off)
        off += 4
        if prog_idx >= n_addr:
            raise ValueError("instruction program_id_index out of range")
        ix_hdrs.append((prog_idx, n_accts, data_len))

    ixs = []
    for prog_idx, n_accts, data_len in ix_hdrs:
        if off + n_accts + data_len > len(wire):
            raise ValueError("truncated instruction payload")
        acct_idxs = list(wire[off : off + n_accts])
        off += n_accts
        if any(a >= n_addr for a in acct_idxs):
            raise ValueError("instruction account index out of range")
        data = wire[off : off + data_len]
        off += data_len
        ixs.append(
            {
                "program": keys[prog_idx],
                "accounts": [keys[a] for a in acct_idxs],
                "account_indices": acct_idxs,
                "data": data,
            }
        )

    if expected_version == 1:
        expected_end = off + n_sig * 64
        if expected_end != len(wire):
            raise ValueError(f"V1 wire length mismatch: {expected_end} != {len(wire)}")
    else:
        # V2 input may be an unsigned message (len == off) or a signed ML-DSA-44 wire packet.
        if len(wire) not in (off, off + n_sig * ML_DSA_44_TYPED_SIG_LEN):
            raise ValueError(f"V2 wire length mismatch: {len(wire)} (msg={off})")

    def is_writable(idx: int) -> bool:
        if idx < n_sig:
            return idx < (n_sig - n_ro_sig)
        return idx < (n_addr - n_ro_unsig)

    return {
        "fee_payer": keys[0],
        "keys": keys,
        "writable": [is_writable(i) for i in range(n_addr)],
        "instructions": ixs,
    }


def decode_v1_transaction(wire: bytes) -> dict:
    return decode_v1_or_v2_transaction(wire, 1)


def parse_request_24(req: bytes) -> dict:
    """Parse canonical 429-byte PairForestTerminalRequest24 (and 316-byte PaymentPublic24)."""
    if len(req) < REQUEST_24_BYTES or req[0:8] != MAGIC_REQUEST_24:
        raise ValueError("invalid ASQ24V01 request header")
    pay = req[PAYMENT_24_OFFSET : PAYMENT_24_OFFSET + PAYMENT_24_BYTES]
    magic = pay[0:8]
    if magic == MAGIC_TRANSFER_24:
        kind = "transfer"
    elif magic == MAGIC_WITHDRAWAL_24:
        kind = "withdrawal"
    else:
        raise ValueError("unknown PaymentPublic24 kind magic")
    pool = str(Pubkey.from_bytes(pay[8:40]))
    asset_id = struct.unpack_from("<I", pay, 80)[0]
    nullifier_bytes = pay[124:164]
    fee_amount = struct.unpack_from("<I", pay, 244)[0]
    fee_payout = str(Pubkey.from_bytes(pay[248:280]))
    expiry_slot = struct.unpack_from("<I", pay, 312)[0]
    return {
        "kind": kind,
        "pool": pool,
        "asset_id": asset_id,
        "nullifier_bytes": nullifier_bytes,
        "fee_amount": fee_amount,
        "fee_payout": fee_payout,
        "expiry_slot": expiry_slot,
    }


_STALE_CONN_ERRS = (
    http.client.RemoteDisconnected,
    http.client.BadStatusLine,
    http.client.CannotSendRequest,
    http.client.ResponseNotReady,
    BrokenPipeError,
    ConnectionResetError,
    ConnectionAbortedError,
)


class KeepAliveHttpPool:
    """Thread-safe HTTP/1.1 keep-alive connection pool (HTTP and HTTPS) with stale-socket retry."""

    def __init__(self, url: str, max_idle: int = 32, idle_ttl: float = 45.0) -> None:
        u = urllib.parse.urlsplit(url)
        if u.scheme not in ("http", "https") or not u.hostname:
            raise ValueError(f"unsupported HTTP pool URL scheme: {u.scheme!r}")
        self.scheme = u.scheme
        self.host = u.hostname
        self.port = u.port or (443 if u.scheme == "https" else 80)
        self.path = (u.path or "/") + (f"?{u.query}" if u.query else "")
        self.max_idle = max_idle
        self.idle_ttl = idle_ttl
        self._ssl_ctx = ssl.create_default_context() if u.scheme == "https" else None
        self._lock = threading.Lock()
        self._idle: deque[tuple[http.client.HTTPConnection, float]] = deque()
        self.connections_created = 0
        self.connections_reused = 0

    def _new_conn(self, timeout: float) -> http.client.HTTPConnection:
        with self._lock:
            self.connections_created += 1
        if self.scheme == "https":
            return http.client.HTTPSConnection(self.host, self.port, timeout=timeout, context=self._ssl_ctx)
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout)

    def _acquire(self, timeout: float) -> tuple[http.client.HTTPConnection, bool]:
        now = time.monotonic()
        stale: list[http.client.HTTPConnection] = []
        conn: http.client.HTTPConnection | None = None
        with self._lock:
            while self._idle:
                c, ts = self._idle.pop()
                if c.sock is None or (now - ts) > self.idle_ttl:
                    stale.append(c)
                    continue
                self.connections_reused += 1
                conn = c
                break
        for c in stale:
            try:
                c.close()
            except Exception:
                pass
        if conn is not None:
            conn.timeout = timeout
            try:
                conn.sock.settimeout(timeout)
            except Exception:
                pass
            return conn, True
        return self._new_conn(timeout), False

    def _release(self, conn: http.client.HTTPConnection) -> None:
        if conn.sock is not None:
            with self._lock:
                if len(self._idle) < self.max_idle:
                    self._idle.append((conn, time.monotonic()))
                    return
        try:
            conn.close()
        except Exception:
            pass

    def post(self, body: bytes, timeout: float = 60.0, retry_on_stale: bool = True) -> tuple[int, bytes]:
        hdrs = {
            "Content-Type": "application/json",
            "Content-Length": str(len(body)),
            "Connection": "keep-alive",
        }
        for attempt in (0, 1):
            conn, reused = self._acquire(timeout)
            try:
                conn.request("POST", self.path, body=body, headers=hdrs)
                resp = conn.getresponse()
                data = resp.read()
                will_close = resp.will_close or (resp.getheader("Connection") or "").lower() == "close"
                if will_close:
                    try:
                        conn.close()
                    except Exception:
                        pass
                else:
                    self._release(conn)
                return resp.status, data
            except _STALE_CONN_ERRS:
                try:
                    conn.close()
                except Exception:
                    pass
                if reused and retry_on_stale and attempt == 0:
                    continue
                raise
            except Exception:
                try:
                    conn.close()
                except Exception:
                    pass
                raise
        raise RuntimeError("unreachable")

    def rpc_post(self, method: str, params, timeout: float = 60.0):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        status, data = self.post(body, timeout=timeout, retry_on_stale=True)
        if status != 200:
            raise RuntimeError(f"RPC {method}: HTTP {status}")
        v = json.loads(data)
        if "error" in v and v["error"] is not None:
            raise RuntimeError(f"RPC {method}: {v['error']}")
        return v["result"]

    def close_all(self) -> None:
        with self._lock:
            conns = list(self._idle)
            self._idle.clear()
        for c, _ in conns:
            try:
                c.close()
            except Exception:
                pass


def rpc_post(url: str, method: str, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    req = urllib.request.Request(url, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        v = json.load(r)
    if "error" in v and v["error"] is not None:
        raise RuntimeError(f"RPC {method}: {v['error']}")
    return v["result"]


def resolve_rpc_url(cfg: dict) -> str:
    if cfg.get("rpc_url_env"):
        val = os.environ.get(str(cfg["rpc_url_env"]), "").strip()
        if val:
            return val
    if cfg.get("rpc_url_file_env"):
        fp = os.environ.get(str(cfg["rpc_url_file_env"]), "").strip()
        if fp:
            return pathlib.Path(fp).read_text().strip()
    if cfg.get("rpc_url_file"):
        return pathlib.Path(cfg["rpc_url_file"]).read_text().strip()
    if os.environ.get("ASPIS_RPC_URL"):
        return os.environ["ASPIS_RPC_URL"].strip()
    if os.environ.get("ASPIS_RPC_URL_FILE"):
        return pathlib.Path(os.environ["ASPIS_RPC_URL_FILE"]).read_text().strip()
    return str(cfg["rpc_url"]).strip()


class GatewayState:
    def __init__(self, cfg: dict) -> None:
        self.cfg = cfg
        self.kora_url = cfg["kora_url"].rstrip("/")
        self.rpc_url = resolve_rpc_url(cfg)
        self.pool = cfg["pool"]
        self.mint = cfg.get("mint", NATIVE_SOL_MINT)
        self.upload = cfg["upload_program"]
        self.verifier = cfg["verifier"]
        self.carrier = cfg.get("carrier_program", NOOP_PROGRAM)
        self.tx_version = int(cfg.get("tx_version", 1))
        if self.tx_version not in (1, 2):
            raise ValueError(f"unsupported tx_version {self.tx_version}")
        self.signature_scheme = cfg.get(
            "signature_scheme",
            "ml-dsa-44" if self.tx_version == 2 else "ed25519",
        )
        self.asset_id = int(cfg.get("asset_id", 1))
        self.transfer_fee = int(cfg["transfer_fee"])
        self.withdrawal_fee = int(cfg["withdrawal_fee"])
        self.min_expiry_slots = int(cfg.get("min_expiry_slots", 20))
        self.session_ttl = int(cfg.get("session_ttl_seconds", 180))
        self.max_sessions = int(cfg.get("max_concurrent_sessions", 16))
        self.cors = cfg.get("cors_allow_origin")
        self.master = str(
            Pubkey.find_program_address(
                [b"aspis-pair-forest-master-v1", bytes(Pubkey.from_string(self.mint))],
                Pubkey.from_string(self.pool),
            )[0]
        )
        self.rpc_pool = KeepAliveHttpPool(self.rpc_url, max_idle=32)
        self.kora_pool = KeepAliveHttpPool(self.kora_url, max_idle=32)
        self.executor = concurrent.futures.ThreadPoolExecutor(max_workers=24, thread_name_prefix="gw-rpc")
        self._rent_lock = threading.Lock()
        self._rent_0_cache: tuple[int, float] | None = None
        # Retry briefly at startup in case upstream Kora is still binding its loopback socket.
        ps = None
        last_err = None
        for _ in range(30):
            try:
                ps = self.kora_pool.rpc_post("getPayerSigner", {})
                break
            except Exception as e:
                last_err = e
                time.sleep(0.5)
        if ps is None:
            raise RuntimeError(f"failed to reach upstream Kora getPayerSigner: {last_err}")
        self.kora_signer = ps["signer_address"]
        payout_raw = str(cfg.get("payout_account") or "").strip()
        if not payout_raw:
            raise ValueError("gateway config requires payout_account (distinct from kora_signer)")
        if payout_raw == self.kora_signer:
            raise ValueError(
                "payout_account must differ from kora_signer (the on-chain Pool enforces distinct account keys in ASQ2)"
            )
        self.payout_account = payout_raw
        self.lock = threading.Lock()
        self.sessions: dict[str, dict] = {}

    def prune_sessions(self) -> None:
        now = time.monotonic()
        expired = [k for k, v in self.sessions.items() if now - v["created_at"] > self.session_ttl]
        for k in expired:
            del self.sessions[k]

    def _get_rent_exempt_min_0(self) -> int:
        now = time.monotonic()
        with self._rent_lock:
            if self._rent_0_cache is not None and (now - self._rent_0_cache[1]) < 3600.0:
                return self._rent_0_cache[0]
        rent_0 = int(self.rpc_pool.rpc_post("getMinimumBalanceForRentExemption", [0]))
        with self._rent_lock:
            self._rent_0_cache = (rent_0, time.monotonic())
        return rent_0

    def fetch_account_facts(self, address: str) -> dict:
        # Validate base58 pubkey cleanly before touching RPC.
        pk_str = str(Pubkey.from_string(address.strip()))
        now = time.monotonic()
        cached_rent: int | None = None
        with self._rent_lock:
            if self._rent_0_cache is not None and (now - self._rent_0_cache[1]) < 3600.0:
                cached_rent = self._rent_0_cache[0]
        if cached_rent is not None:
            info = self.rpc_pool.rpc_post(
                "getAccountInfo", [pk_str, {"encoding": "base64", "commitment": "finalized"}]
            )
            rent_0 = cached_rent
        else:
            f_info = self.executor.submit(
                self.rpc_pool.rpc_post,
                "getAccountInfo",
                [pk_str, {"encoding": "base64", "commitment": "finalized"}],
            )
            f_rent = self.executor.submit(
                self.rpc_pool.rpc_post, "getMinimumBalanceForRentExemption", [0]
            )
            info = f_info.result()
            rent_0 = int(f_rent.result())
            with self._rent_lock:
                self._rent_0_cache = (rent_0, time.monotonic())
        val = info.get("value")
        out: dict = {
            "commitment": "finalized",
            "slot": int((info.get("context") or {}).get("slot") or 0),
            "exists": val is not None,
            "lamports": 0,
            "owner": None,
            "executable": False,
            "data_len": 0,
            "token": None,
            "rent_exempt_min_0": rent_0,
        }
        if val is not None:
            raw = base64.b64decode(val["data"][0])
            out["lamports"] = int(val["lamports"])
            out["owner"] = str(val["owner"])
            out["executable"] = bool(val["executable"])
            out["data_len"] = min(len(raw), 166)
            if out["owner"] == TOKEN_PROGRAM and len(raw) == 165:
                out["token"] = {
                    "mint": str(Pubkey.from_bytes(raw[0:32])),
                    "amount": int(struct.unpack_from("<Q", raw, 64)[0]),
                    "state": int(raw[108]),
                    "is_native_flag": int(struct.unpack_from("<I", raw, 109)[0]),
                }
        return out

    def validate_payment_terms(self, parsed: dict) -> None:
        if parsed["pool"] != self.master:
            raise ValueError(f"pool master mismatch: {parsed['pool']} != {self.master}")
        if parsed["asset_id"] != self.asset_id:
            raise ValueError(f"asset_id mismatch: {parsed['asset_id']} != {self.asset_id}")
        min_fee = self.withdrawal_fee if parsed["kind"] == "withdrawal" else self.transfer_fee
        if parsed["fee_amount"] < min_fee:
            raise ValueError(f"insufficient fee: {parsed['fee_amount']} < required {min_fee}")
        if parsed["fee_amount"] > 0 and parsed["fee_payout"] != self.payout_account:
            raise ValueError(f"wrong fee payout account: {parsed['fee_payout']} != {self.payout_account}")
        marker = derive_marker_24(
            Pubkey.from_string(self.pool),
            Pubkey.from_string(self.master),
            parsed["nullifier_bytes"],
        )
        f_slot = self.executor.submit(
            self.rpc_pool.rpc_post, "getSlot", [{"commitment": "confirmed"}]
        )
        f_info = self.executor.submit(
            self.rpc_pool.rpc_post,
            "getAccountInfo",
            [str(marker), {"encoding": "base64", "commitment": "confirmed"}],
        )
        slot = int(f_slot.result())
        info = f_info.result()
        if parsed["expiry_slot"] <= slot + self.min_expiry_slots:
            raise ValueError(f"expiry_slot {parsed['expiry_slot']} too close to slot {slot}")
        if info["value"] is not None:
            raise ValueError("nullifier already spent on chain")

    def authorize_session(self, body: dict) -> dict:
        req_bytes = base64.b64decode(body["request_b64"])
        seed = str(body["seed"])
        if not seed or len(seed) > 32:
            raise ValueError("invalid seed")
        parsed = parse_request_24(req_bytes)
        self.validate_payment_terms(parsed)
        payer_pk = Pubkey.from_string(self.kora_signer)
        proof_pk = str(Pubkey.create_with_seed(payer_pk, seed, Pubkey.from_string(self.upload)))
        vcheck_pk = str(Pubkey.create_with_seed(payer_pk, seed, Pubkey.from_string(self.verifier)))
        if body.get("proof_pk") and body["proof_pk"] != proof_pk:
            raise ValueError("proof_pk seed derivation mismatch")
        if body.get("vcheck_pk") and body["vcheck_pk"] != vcheck_pk:
            raise ValueError("vcheck_pk seed derivation mismatch")
        with self.lock:
            self.prune_sessions()
            if len(self.sessions) >= self.max_sessions and seed not in self.sessions:
                raise ValueError("too many concurrent staging sessions")
            self.sessions[seed] = {
                "proof_pk": proof_pk,
                "vcheck_pk": vcheck_pk,
                "created_at": time.monotonic(),
                "nullifier_hex": parsed["nullifier_bytes"].hex(),
            }
        return {"authorized": True, "seed": seed, "proof_pk": proof_pk, "vcheck_pk": vcheck_pk}

    def validate_tx_for_signing(self, tx_b64: str) -> str:
        wire = base64.b64decode(tx_b64)
        tx = decode_v1_or_v2_transaction(wire, self.tx_version)
        if tx["fee_payer"] != self.kora_signer:
            raise ValueError("transaction fee_payer does not match Kora signer")
        ixs = tx["instructions"]
        if not ixs:
            raise ValueError("empty transaction")

        # Case 4: Stage 4 close (always safe: returns rent to Kora signer)
        if all(
            (ix["program"] == self.upload and len(ix["data"]) >= 2 and ix["data"][0] == 2)
            or (ix["program"] == self.verifier and len(ix["data"]) >= 2 and ix["data"][0] == 7)
            for ix in ixs
        ):
            for ix in ixs:
                if len(ix["accounts"]) != 2 or ix["accounts"][1] != self.kora_signer:
                    raise ValueError("close instruction must refund Kora signer")
            return "close"

        # Case 1: Stage 1 CreateAccountWithSeed for an authorized session
        if len(ixs) == 2 and all(ix["program"] == SYSTEM_PROGRAM for ix in ixs):
            seeds = set()
            owners = set()
            for ix in ixs:
                d = ix["data"]
                if len(d) < 44 or struct.unpack_from("<I", d, 0)[0] != 3:
                    raise ValueError("only CreateAccountWithSeed allowed on System program")
                base = str(Pubkey.from_bytes(d[4:36]))
                slen = struct.unpack_from("<Q", d, 36)[0]
                if base != self.kora_signer or slen == 0 or slen > 32 or len(d) != 44 + slen + 48:
                    raise ValueError("invalid CreateAccountWithSeed parameters")
                seed = d[44 : 44 + slen].decode("utf-8")
                _lam, space = struct.unpack_from("<QQ", d, 44 + slen)
                owner = str(Pubkey.from_bytes(d[44 + slen + 16 : 44 + slen + 48]))
                if owner == self.upload and space != PROOF_BLOB_BYTES:
                    raise ValueError("unexpected proof staging account size")
                if owner == self.verifier and space != VCHECK_ACCOUNT_BYTES:
                    raise ValueError("unexpected vcheck staging account size")
                if owner not in (self.upload, self.verifier):
                    raise ValueError("CreateAccountWithSeed owner not upload/verifier")
                seeds.add(seed)
                owners.add(owner)
            if len(seeds) != 1 or owners != {self.upload, self.verifier}:
                raise ValueError("open tx must create both proof and vcheck for one seed")
            seed = next(iter(seeds))
            with self.lock:
                self.prune_sessions()
                if seed not in self.sessions:
                    raise ValueError("staging session not authorized via /aspis/session")
            return "open"

        # Case 2: Stage 2 upload_write (tag 1) for an authorized session
        if len(ixs) == 1 and ixs[0]["program"] == self.upload:
            d = ixs[0]["data"]
            if len(d) < 6 or d[0] != 1:
                raise ValueError("unsupported upload instruction")
            slen = d[1]
            seed = d[2 : 2 + slen].decode("utf-8")
            with self.lock:
                self.prune_sessions()
                sess = self.sessions.get(seed)
                if not sess or ixs[0]["accounts"][0] != sess["proof_pk"]:
                    raise ValueError("upload chunk for unauthorized session")
            return "upload"

        # Case 3: Stage 3 atomic [ASC8, ASQ2] settlement paying operator fee (native SOL or SPL)
        if len(ixs) == 2 and ixs[0]["program"] == self.carrier and ixs[1]["program"] == self.pool:
            pool_ix = ixs[1]
            parsed = parse_request_24(pool_ix["data"])
            self.validate_payment_terms(parsed)
            if pool_ix["accounts"][0] != self.master:
                raise ValueError("pool master account mismatch")
            if parsed["fee_amount"] > 0:
                payout_indices = [
                    idx for idx, k in zip(pool_ix["account_indices"], pool_ix["accounts"]) if k == self.payout_account
                ]
                if not payout_indices or not any(tx["writable"][i] for i in payout_indices):
                    raise ValueError("operator payout_account missing or read-only in ASQ2")
            return "settle"

        raise ValueError("transaction does not match any paid Aspis V2 stage")


def make_handler(state: GatewayState):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *a):
            pass

        def send_json(self, code: int, payload: dict) -> None:
            raw = json.dumps(payload).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            if state.cors:
                self.send_header("Access-Control-Allow-Origin", state.cors)
                self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type")
                self.send_header("Cross-Origin-Resource-Policy", "cross-origin")
            self.end_headers()
            self.wfile.write(raw)

        def do_OPTIONS(self):
            if state.cors:
                self.send_response(204)
                self.send_header("Access-Control-Allow-Origin", state.cors)
                self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type")
                self.send_header("Cross-Origin-Resource-Policy", "cross-origin")
                self.send_header("Content-Length", "0")
                self.end_headers()
            else:
                self.send_json(404, {"error": "not found"})

        def do_GET(self):
            path = self.path.split("?", 1)[0]
            if path == "/health":
                return self.send_json(
                    200,
                    {
                        "status": "ok",
                        "kora_signer": state.kora_signer,
                        "payout_account": state.payout_account,
                        "mode": "kora-paid",
                        "protocol": "kora",
                        "tx_version": state.tx_version,
                        "signature_scheme": state.signature_scheme,
                    },
                )
            if path == "/fees":
                return self.send_json(
                    200,
                    {
                        "payout_account": state.payout_account,
                        "fee_table": [[state.asset_id, state.transfer_fee, state.withdrawal_fee]],
                        "kora_signer": state.kora_signer,
                        "mode": "kora-paid",
                        "protocol": "kora",
                        "tx_version": state.tx_version,
                        "signature_scheme": state.signature_scheme,
                        "carrier_program": state.carrier,
                    },
                )
            self.send_json(404, {"error": "not found"})

        def do_POST(self):
            n = int(self.headers.get("Content-Length", "0"))
            if n > 131072:
                return self.send_json(413, {"error": "payload too large"})
            raw = self.rfile.read(n)
            path = self.path.split("?", 1)[0]
            if path == "/account-facts":
                try:
                    req = json.loads(raw)
                    addr = req.get("address", "")
                    if not isinstance(addr, str) or not addr.strip():
                        return self.send_json(400, {"error": "missing address"})
                    facts = state.fetch_account_facts(addr)
                    return self.send_json(200, facts)
                except Exception as e:
                    return self.send_json(400, {"error": str(e)})
            if path == "/aspis/session":
                try:
                    res = state.authorize_session(json.loads(raw))
                    return self.send_json(200, res)
                except Exception as e:
                    return self.send_json(400, {"error": str(e)})
            # Kora JSON-RPC proxy
            try:
                req = json.loads(raw)
                method = req.get("method", "")
                req_id = req.get("id", 1)
                params = req.get("params") or {}
            except Exception:
                return self.send_json(
                    400,
                    {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "parse error"}},
                )

            if method in ("signTransaction", "signAndSendTransaction"):
                tx_b64 = params.get("transaction", "")
                try:
                    state.validate_tx_for_signing(tx_b64)
                except Exception as e:
                    return self.send_json(
                        200,
                        {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32001, "message": f"Aspis fee gate rejected: {e}"}},
                    )
            elif method not in ("getPayerSigner", "getVersion", "getConfig", "liveness", "getBlockhash", "getSupportedTokens"):
                return self.send_json(
                    200,
                    {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"method {method} not allowed"}},
                )

            try:
                status, out = state.kora_pool.post(raw, timeout=120.0, retry_on_stale=True)
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(out)))
                self.send_header("Cache-Control", "no-store")
                if state.cors:
                    self.send_header("Access-Control-Allow-Origin", state.cors)
                    self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
                    self.send_header("Access-Control-Allow-Headers", "Content-Type")
                    self.send_header("Cross-Origin-Resource-Policy", "cross-origin")
                self.end_headers()
                self.wfile.write(out)
            except Exception as e:
                self.send_json(502, {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32002, "message": str(e)}})

    return Handler


class _GatewayServer(http.server.ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: kora_aspis_gateway.py <gateway-config.json>")
    cfg = json.loads(pathlib.Path(sys.argv[1]).read_text())
    state = GatewayState(cfg)
    host, port_s = cfg["listen"].rsplit(":", 1)
    srv = _GatewayServer((host, int(port_s)), make_handler(state))
    print(
        f"kora_aspis_gateway ready on {host}:{port_s} "
        f"(tx_version={state.tx_version}, scheme={state.signature_scheme}, "
        f"kora_signer={state.kora_signer}, payout={state.payout_account})",
        flush=True,
    )
    srv.serve_forever()


if __name__ == "__main__":
    main()
