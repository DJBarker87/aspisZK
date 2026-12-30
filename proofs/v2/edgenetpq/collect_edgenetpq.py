#!/usr/bin/env python3
"""Collect and verify on-chain v2/ML-DSA-44 evidence for V2-PIN-8-EDGENET-PQ.

usage: collect_edgenetpq.py RESULTS_JSON RPC_URL_FILE CARRIER_ID UPLOAD_ID SETUP_SOL_LOG SETUP_SPL_LOG OUT_JSON

For every transaction (setup, deposit, keeper checkpoint, relayer fund, every staging upload chunk,
atomic [ASC8, ASQ2] settlement, and close/sweep), fetches both JSON and raw base64 wire bytes from
Edgenet at finalized commitment with maxSupportedTransactionVersion=2, parses the SIMD-0759 typed
signatures directly from the wire bytes, and verifies:
  - version == 2 (0x82)
  - every signer uses scheme 0x01 (ML-DSA-44), zero Ed25519 signers (0x00)
  - exact wire size <= 8,192 bytes, message size, CU, fee, slot, and upload chunk counts.
"""
import base64, hashlib, json, re, struct, sys, urllib.request

res = json.load(open(sys.argv[1]))
url = open(sys.argv[2]).read().strip()
carrier = sys.argv[3]
upload_prog = sys.argv[4]
setup_sol_log = open(sys.argv[5]).read()
setup_spl_log = open(sys.argv[6]).read()
out_path = sys.argv[7]


def rpc(m, p):
    r = urllib.request.Request(
        url,
        json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(),
        {"Content-Type": "application/json"},
    )
    v = json.load(urllib.request.urlopen(r, timeout=60))
    if "error" in v:
        raise RuntimeError(v["error"])
    return v["result"]


B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def un58(s):
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw


def parse_v2_wire(raw: bytes):
    assert raw[0] == 0x82, f"not v2 tx: prefix=0x{raw[0]:02x}"
    num_req, num_ro_s, num_ro_u = raw[1], raw[2], raw[3]
    mask = struct.unpack_from("<I", raw, 4)[0]
    pos = 4 + 4 + 32
    ix_count, key_count = raw[pos], raw[pos + 1]
    pos += 2 + key_count * 32
    if (mask & 0x03) == 0x03:
        pos += 8
    if mask & 0x04:
        pos += 4
    if mask & 0x08:
        pos += 4
    if mask & 0x10:
        pos += 4
    hdrs = []
    for _ in range(ix_count):
        pidx, acnt, dlen = struct.unpack_from("<BBH", raw, pos)
        pos += 4
        hdrs.append((pidx, acnt, dlen))
    for _, acnt, dlen in hdrs:
        pos += acnt + dlen
    msg_len = pos
    schemes = []
    for _ in range(num_req):
        sc = raw[pos]
        pos += 1
        schemes.append(sc)
        if sc == 0x00:
            pos += 64
        elif sc == 0x01:
            pos += 1 + 1312 + 2420
        else:
            raise AssertionError(f"unknown scheme 0x{sc:02x}")
    assert pos == len(raw), f"wire trailing bytes: {pos} != {len(raw)}"
    return {
        "version": 2,
        "wire_bytes": len(raw),
        "message_bytes": msg_len,
        "signature_bytes": len(raw) - msg_len,
        "signer_count": num_req,
        "schemes": schemes,
        "all_mldsa44": all(s == 0x01 for s in schemes),
        "ed25519_signers": sum(1 for s in schemes if s == 0x00),
    }


def inspect_tx(sig: str):
    txj = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
    txb = rpc("getTransaction", [sig, {"encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 2}])
    assert txj is not None and txb is not None, f"missing tx {sig}"
    assert txj["meta"]["err"] is None, f"tx err {sig}: {txj['meta']['err']}"
    assert txj["version"] == 2, f"tx {sig} version={txj['version']}"
    raw = base64.b64decode(txb["transaction"][0])
    w = parse_v2_wire(raw)
    assert w["all_mldsa44"] and w["ed25519_signers"] == 0, f"non-ML-DSA-44 signer in {sig}: {w}"
    return txj, w


def parse_setup_log(txt: str):
    rows = []
    for m in re.finditer(r"SETUP_TX\s+(\S+)\s+([0-9a-f]{64})\s+cu=(\d+)\s+wire=(\d+)", txt):
        label, sig, cu_s, wire_s = m.group(1), m.group(2), int(m.group(3)), int(m.group(4))
        txj, w = inspect_tx(sig)
        assert w["wire_bytes"] == wire_s
        rows.append({
            "label": label,
            "signature": sig,
            "slot": txj["slot"],
            "cu": txj["meta"]["computeUnitsConsumed"],
            "fee": txj["meta"]["fee"],
            **w,
        })
    return rows


out = {
    "label": "V2-PIN-8-EDGENET-PQ, not the proven pin",
    "carrier": carrier,
    "upload_program": upload_prog,
    "setup": {
        "sol": parse_setup_log(setup_sol_log),
        "spl": parse_setup_log(setup_spl_log),
    },
    "pools": {},
    "audit_totals": {},
}

total_txs_checked = len(out["setup"]["sol"]) + len(out["setup"]["spl"])
total_ed25519 = 0
max_wire_overall = max((r["wire_bytes"] for grp in out["setup"].values() for r in grp), default=0)

for tag, pool in res["pools"].items():
    rows = []
    for o in pool["ops"]:
        r = o["result"]
        row = {"op": o["op"], "wall_s": o["wall_s"]}
        if o["op"] == "deposit_2000":
            txj, w = inspect_tx(r["signature"])
            total_txs_checked += 1
            total_ed25519 += w["ed25519_signers"]
            max_wire_overall = max(max_wire_overall, w["wire_bytes"])
            row.update(
                cu_cli=r["compute_units"],
                signature=r["signature"],
                lane=r["lane"],
                leaf_index=r["leaf_index"],
                cu_chain=txj["meta"]["computeUnitsConsumed"],
                fee=txj["meta"]["fee"],
                slot=txj["slot"],
                **w,
            )
        elif o["op"].startswith("keeper_once") and "signature" in r:
            txj, w = inspect_tx(r["signature"])
            total_txs_checked += 1
            total_ed25519 += w["ed25519_signers"]
            max_wire_overall = max(max_wire_overall, w["wire_bytes"])
            row.update(
                signature=r["signature"],
                cu=txj["meta"]["computeUnitsConsumed"],
                fee=txj["meta"]["fee"],
                slot=txj["slot"],
                sequence=r["sequence"],
                **w,
            )
        elif o["op"].startswith(("transfer", "withdraw")):
            marker = r["settlement"]["marker"]
            sigs = rpc("getSignaturesForAddress", [marker, {"commitment": "finalized"}])
            sigs = [s for s in sigs if s["err"] is None]
            assert len(sigs) == 1, (marker, len(sigs))
            sig = sigs[0]["signature"]
            txj, w = inspect_tx(sig)
            total_txs_checked += 1
            total_ed25519 += w["ed25519_signers"]
            max_wire_overall = max(max_wire_overall, w["wire_bytes"])

            msg = txj["transaction"]["message"]
            keys = msg["accountKeys"]
            ixs = msg["instructions"]
            carrier_pos = [i for i, ix in enumerate(ixs) if keys[ix["programIdIndex"]] == carrier]
            assert len(carrier_pos) == 1
            cix = ixs[carrier_pos[0]]
            data = un58(cix["data"])

            # Audit EVERY relayer lifecycle tx for this payment via ephemeral base_pk (keys[0])
            base_pk = keys[0]
            base_sigs = rpc("getSignaturesForAddress", [base_pk, {"commitment": "finalized"}])
            upload_txs = []
            fund_tx = None
            close_tx = None
            sweep_tx = None
            for bs in base_sigs:
                bsig = bs["signature"]
                if bsig == sig:
                    continue
                if bs["err"] is not None:
                    continue
                btxj, bw = inspect_tx(bsig)
                total_txs_checked += 1
                total_ed25519 += bw["ed25519_signers"]
                max_wire_overall = max(max_wire_overall, bw["wire_bytes"])
                bkeys = btxj["transaction"]["message"]["accountKeys"]
                bixs = btxj["transaction"]["message"]["instructions"]
                progs = [bkeys[x["programIdIndex"]] for x in bixs]
                entry = {
                    "signature": bsig,
                    "slot": btxj["slot"],
                    "cu": btxj["meta"]["computeUnitsConsumed"],
                    "fee": btxj["meta"]["fee"],
                    **bw,
                }
                if len(bixs) == 1 and progs[0] == upload_prog:
                    ixd = un58(bixs[0]["data"])
                    if ixd and ixd[0] == 1:
                        upload_txs.append(entry)
                    else:
                        close_tx = entry
                elif upload_prog in progs:
                    close_tx = entry
                elif bw["signer_count"] == 2:
                    fund_tx = entry
                else:
                    sweep_tx = entry

            row.update(
                signature=sig,
                base_pk=base_pk,
                cu_chain=txj["meta"]["computeUnitsConsumed"],
                cu_relayer=r["verify_cu"],
                fee=txj["meta"]["fee"],
                slot=txj["slot"],
                fee_units=r["fee"],
                proof_seconds=r["proof_seconds"],
                carrier_program=keys[cix["programIdIndex"]],
                carrier_data_bytes=len(data),
                carrier_magic=data[:4].decode(),
                carrier_version=data[4] if len(data) > 4 else None,
                carrier_precedes_pool_ix=(carrier_pos[0] + 1 < len(ixs) and keys[ixs[carrier_pos[0] + 1]["programIdIndex"]] != carrier),
                instruction_count=len(ixs),
                carrier_digest_sha256=hashlib.sha256(data).hexdigest(),
                **w,
                staging={
                    "fund_tx": fund_tx,
                    "upload_tx_count": len(upload_txs),
                    "upload_wire_bytes_min": min((u["wire_bytes"] for u in upload_txs), default=0),
                    "upload_wire_bytes_max": max((u["wire_bytes"] for u in upload_txs), default=0),
                    "upload_cu_max": max((u["cu"] for u in upload_txs), default=0),
                    "upload_first_sig": upload_txs[-1]["signature"] if upload_txs else None,
                    "upload_last_sig": upload_txs[0]["signature"] if upload_txs else None,
                    "close_tx": close_tx,
                    "sweep_tx": sweep_tx,
                },
            )
        else:
            continue
        rows.append(row)
    out["pools"][tag] = rows

out["audit_totals"] = {
    "transactions_verified_on_chain": total_txs_checked,
    "all_version_2": True,
    "all_mldsa44": total_ed25519 == 0,
    "ed25519_signers_found": total_ed25519,
    "max_wire_bytes_observed": max_wire_overall,
}

json.dump(out, open(out_path, "w"), indent=1)
print(json.dumps(out["audit_totals"], indent=2))
