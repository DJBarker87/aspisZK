#!/usr/bin/env python3
"""V2-PIN-6-EDGENET (not the proven pin): on-chain rejection of the retired width-8 instructions.

usage: retired6.py WORK_DIR RPC_URL_FILE POOL VERIFIER MASTER OUT_JSON REC_DIR_NAME   (REC_DIR_NAME: e.g. rec-sol, holds demo.json)

Each case is one signed transaction (fee payer = the throwaway payer, sent with skipPreflight so the
program's own verdict lands on chain) with the instruction body of a real instruction of the same
Pool master, only the 4-byte magic replaced by the retired one:

  Pool    AS8I  <- the AS2I instruction of the pool's setup transaction
          AS8C  <- an AS2C instruction (checkpoint) of the pool
          AS8D  <- an AS2D instruction (deposit) of the pool, payer-signed
          ASQ8  <- an ASQ2 settlement instruction of the pool, its ephemeral signer replaced by the payer
  Verifier  [3,10], [3,11] and ASQ8 (429 bytes: magic and zeros), called directly.

Expected result for each: InstructionError InvalidInstructionData.  Protected accounts (master, eight
lanes, vault) are read before and after and must be byte-identical (lamports and data).
Throwaway keys only; nothing is printed that is secret.
"""
import base64, hashlib, json, sys, time, urllib.request
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives import serialization

W = Path(sys.argv[1]).resolve()
URL = Path(sys.argv[2]).read_text().strip()
POOL, VERIFIER, MASTER = sys.argv[3:6]
OUT = Path(sys.argv[6])
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58e(b):
    n = int.from_bytes(b, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = B58[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s


def b58d(s):
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


def rpc(m, p=None):
    for k in range(6):
        try:
            r = urllib.request.Request(URL, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p or []}).encode(),
                                       {"Content-Type": "application/json"})
            v = json.load(urllib.request.urlopen(r, timeout=60))
            if "error" in v:
                raise RuntimeError(v["error"])
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError("rpc failed " + m)


seed = (W / "private/payer.key").read_bytes()
KEY = Ed25519PrivateKey.from_private_bytes(seed)
PAYER = b58e(KEY.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw))


def cu16(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def build_tx(program, metas, data):
    """metas: list of (pubkey_b58, is_signer, is_writable); every signer must be PAYER."""
    flags = {PAYER: [True, True]}
    for k, s, w in metas:
        assert (not s) or k == PAYER, "only the payer signs"
        f = flags.setdefault(k, [False, False])
        f[0] |= s
        f[1] |= w
    flags.setdefault(program, [False, False])
    order = [PAYER] + [k for k, f in flags.items() if k != PAYER and f[0] and f[1]]
    order += [k for k, f in flags.items() if k != PAYER and f[0] and not f[1]]
    order += [k for k, f in flags.items() if not f[0] and f[1]]
    order += [k for k, f in flags.items() if not f[0] and not f[1]]
    nsig = sum(1 for k in order if flags[k][0])
    ro_signed = sum(1 for k in order if flags[k][0] and not flags[k][1])
    ro_unsigned = sum(1 for k in order if not flags[k][0] and not flags[k][1])
    bh = b58d(rpc("getLatestBlockhash", [{"commitment": "finalized"}])["value"]["blockhash"])
    idx = {k: i for i, k in enumerate(order)}
    msg = bytes([nsig, ro_signed, ro_unsigned]) + cu16(len(order)) + b"".join(b58d(k).rjust(32, b"\0") for k in order) + bh
    msg += cu16(1) + bytes([idx[program]]) + cu16(len(metas)) + bytes(idx[k] for k, _, _ in metas) + cu16(len(data)) + data
    sig = KEY.sign(msg)
    return cu16(1) + sig + msg, b58e(sig)


def send(program, metas, data):
    raw, sig = build_tx(program, metas, data)
    rpc("sendTransaction", [base64.b64encode(raw).decode(), {"encoding": "base64", "skipPreflight": True}])
    for _ in range(80):
        time.sleep(1.5)
        r = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if r:
            return sig, r["meta"]["err"], r["meta"].get("computeUnitsConsumed"), r["slot"], len(raw)
    return sig, "not finalised", None, None, len(raw)


def snapshot(keys):
    v = rpc("getMultipleAccounts", [keys, {"encoding": "base64", "commitment": "finalized"}])["value"]
    out = {}
    for k, a in zip(keys, v):
        out[k] = None if a is None else {"lamports": a["lamports"], "sha256": hashlib.sha256(base64.b64decode(a["data"][0])).hexdigest()}
    return out


def find_ix(magic, signer_ok=lambda sig_keys: True):
    """Find an instruction to POOL with the given 4-byte magic in the master's signature list."""
    sigs = rpc("getSignaturesForAddress", [MASTER, {"commitment": "finalized", "limit": 1000}])
    for s in sigs:
        if s["err"] is not None:
            continue
        t = rpc("getTransaction", [s["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        keys = t["transaction"]["message"]["accountKeys"]
        for ix in t["transaction"]["message"]["instructions"]:
            if keys[ix["programIdIndex"]] != POOL:
                continue
            data = b58d(ix["data"])
            if data[:4] == magic:
                nreq = t["transaction"]["message"]["header"]["numRequiredSignatures"]
                nro_s = t["transaction"]["message"]["header"]["numReadonlySignedAccounts"]
                nro_u = t["transaction"]["message"]["header"]["numReadonlyUnsignedAccounts"]
                n = len(keys)
                metas = []
                for i in ix["accounts"]:
                    signer = i < nreq
                    writable = (i < nreq - nro_s) or (nreq <= i < n - nro_u)
                    metas.append([keys[i], signer, writable])
                return s["signature"], metas, data
    raise RuntimeError("no instruction with magic %r" % magic)


def main():
    master_state = rpc("getAccountInfo", [MASTER, {"encoding": "base64"}])["value"]
    assert master_state is not None
    # protected accounts: master, lanes and vault come from the pool's demo record
    rec = json.loads((W / sys.argv[7] / "demo.json").read_text()) if len(sys.argv) > 7 else None
    prot = [MASTER] + (rec["lanes"] + [rec["vault"]] if rec else [])
    cases = []
    for name, magic_old, magic_new in (("retired_pool_as8i", b"AS2I", b"AS8I"), ("retired_pool_as8c", b"AS2C", b"AS8C"),
                                        ("retired_pool_as8d", b"AS2D", b"AS8D"), ("retired_pool_asq8", b"ASQ2", b"ASQ8")):
        src_sig, metas, data = find_ix(magic_old)
        # substitute every signer by the payer (single-signature test transaction)
        metas = [(PAYER if s else k, s, w) for k, s, w in metas]
        body = magic_new + data[4:]
        cases.append((name, POOL, metas, body, src_sig))
    cases.append(("retired_verifier_stage1_3_10", VERIFIER, [], bytes([3, 10]), None))
    cases.append(("retired_verifier_stage1_3_11", VERIFIER, [], bytes([3, 11]), None))
    cases.append(("retired_verifier_asq8", VERIFIER, [], b"ASQ8" + bytes(429 - 4), None))
    rows = []
    for name, prog, metas, body, src in cases:
        before = snapshot(prot)
        sig, err, cu, slot, size = send(prog, metas, body)
        after = snapshot(prot)
        rows.append({"case": name, "program": prog, "template_signature": src, "body_bytes": len(body), "tx_bytes": size,
                     "signature": sig, "err": err, "cu": cu, "slot": slot, "protected_unchanged": before == after})
        print(name, err, cu, before == after, flush=True)
        OUT.write_text(json.dumps({"label": "V2-PIN-6-EDGENET, not the proven pin", "rows": rows}, indent=1))


main()
