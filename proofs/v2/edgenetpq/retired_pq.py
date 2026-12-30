#!/usr/bin/env python3
"""V2-PIN-8-EDGENET-PQ: on-chain rejection of retired width-8 instructions via ML-DSA-44 v2 txs.

usage: retired_pq.py WORK_DIR PQ_OPS_BIN RPC_URL_FILE POOL VERIFIER MASTER OUT_JSON REC_DIR_NAME
"""
import base64, hashlib, json, subprocess, sys, time, urllib.request
from pathlib import Path

W = Path(sys.argv[1]).resolve()
PQ_OPS = Path(sys.argv[2]).resolve()
RPC_FILE = Path(sys.argv[3]).resolve()
URL = RPC_FILE.read_text().strip()
POOL, VERIFIER, MASTER = sys.argv[4:7]
OUT = Path(sys.argv[7]).resolve()
REC_DIR = sys.argv[8]
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58d(s):
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


def rpc(m, p=None):
    for k in range(6):
        try:
            r = urllib.request.Request(
                URL,
                json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p or []}).encode(),
                {"Content-Type": "application/json"},
            )
            v = json.load(urllib.request.urlopen(r, timeout=60))
            if "error" in v:
                raise RuntimeError(v["error"])
            return v["result"]
        except RuntimeError:
            raise
        except Exception:
            time.sleep(1 + k)
    raise RuntimeError("rpc failed " + m)


PAYER = subprocess.run(
    [str(PQ_OPS), "pubkey", str(W / "private/payer.key")],
    capture_output=True, text=True, check=True,
).stdout.strip()


def snapshot(keys):
    v = rpc("getMultipleAccounts", [keys, {"encoding": "base64", "commitment": "finalized"}])["value"]
    out = {}
    for k, a in zip(keys, v):
        out[k] = None if a is None else {"lamports": a["lamports"], "sha256": hashlib.sha256(base64.b64decode(a["data"][0])).hexdigest()}
    return out


def find_ix(magic):
    sigs = rpc("getSignaturesForAddress", [MASTER, {"commitment": "finalized", "limit": 1000}])
    for s in sigs:
        if s["err"] is not None:
            continue
        t = rpc("getTransaction", [s["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
        keys = t["transaction"]["message"]["accountKeys"]
        for ix in t["transaction"]["message"]["instructions"]:
            if keys[ix["programIdIndex"]] != POOL:
                continue
            data = b58d(ix["data"])
            if data[:4] == magic:
                hdr = t["transaction"]["message"]["header"]
                nreq = hdr["numRequiredSignatures"]
                nro_s = hdr["numReadonlySignedAccounts"]
                nro_u = hdr["numReadonlyUnsignedAccounts"]
                n = len(keys)
                metas = []
                for i in ix["accounts"]:
                    signer = i < nreq
                    writable = (i < nreq - nro_s) or (nreq <= i < n - nro_u)
                    metas.append([keys[i], signer, writable])
                return s["signature"], metas, data
    raise RuntimeError("no instruction with magic %r" % magic)


def main():
    rec = json.loads((W / REC_DIR / "demo.json").read_text())
    prot = [MASTER] + rec["lanes"] + [rec["vault"]]
    cases = []
    for name, magic_old, magic_new in (
        ("retired_pool_as8i", b"AS2I", b"AS8I"),
        ("retired_pool_as8c", b"AS2C", b"AS8C"),
        ("retired_pool_as8d", b"AS2D", b"AS8D"),
        ("retired_pool_asq8", b"ASQ2", b"ASQ8"),
    ):
        src_sig, metas, data = find_ix(magic_old)
        metas = [[PAYER if s else k, s, w] for k, s, w in metas]
        body = magic_new + data[4:]
        cases.append((name, POOL, metas, body, src_sig))
    cases.append(("retired_verifier_stage1_3_10", VERIFIER, [], bytes([3, 10]), None))
    cases.append(("retired_verifier_stage1_3_11", VERIFIER, [], bytes([3, 11]), None))
    cases.append(("retired_verifier_asq8", VERIFIER, [], b"ASQ8" + bytes(429 - 4), None))

    rows = []
    spec_f = W / "retired_spec.json"
    res_f = W / "retired_res.json"
    for name, prog, metas, body, src in cases:
        before = snapshot(prot)
        spec_f.write_text(json.dumps({
            "program": prog,
            "accounts": metas,
            "data_hex": body.hex(),
            "cu_limit": 200_000,
            "skip_preflight": True,
        }))
        subprocess.run(
            [str(PQ_OPS), "send-raw", str(RPC_FILE), str(W / "private/payer.key"), str(spec_f), str(res_f)],
            check=True,
        )
        r = json.loads(res_f.read_text())
        after = snapshot(prot)
        rows.append({
            "case": name,
            "program": prog,
            "template_signature": src,
            "body_bytes": len(body),
            "version": r["version"],
            "scheme": r["scheme"],
            "tx_bytes": r["wire_bytes"],
            "signature": r["signature"],
            "err": r["err"],
            "cu": r["cu"],
            "slot": r["slot"],
            "protected_unchanged": before == after,
        })
        print(name, r["err"], r["cu"], r["wire_bytes"], before == after, flush=True)
        OUT.write_text(json.dumps({"label": "V2-PIN-8-EDGENET-PQ2 retired width-8", "rows": rows}, indent=1))


if __name__ == "__main__":
    main()
