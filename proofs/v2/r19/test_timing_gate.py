#!/usr/bin/env python3
"""Unit tests for timing_gate.py: rejects serial uploads, blocking close, missing read-back, and slow post-proving."""
from __future__ import annotations

import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "proofs/v2/publicdemo"))
from timing_gate import analyze_and_gate_payment, max_concurrency_and_overlaps


def _make_trace(*, serial: bool, blocking_close: bool, with_readback: bool, extra_settle_s: float = 0.0, n_chunks: int = 19):
    t = 100.0
    reqs = [
        {"phase": "transfer", "rpc_method": "getSlot", "rpc_meta": {}, "start_ts": t, "end_ts": t + 0.1},
        # Pre-proving account lookup (must not be counted as post-proving account_prep)
        {"phase": "transfer", "rpc_method": "getAccountInfo", "rpc_meta": {"account": "Recipient111"}, "start_ts": t + 0.11, "end_ts": t + 0.2},
        {"phase": "transfer", "rpc_method": "aspis/session", "rpc_meta": {}, "start_ts": t + 3.6, "end_ts": t + 3.8},
        {"phase": "transfer", "rpc_method": "getLatestBlockhash", "rpc_meta": {}, "start_ts": t + 3.6, "end_ts": t + 3.75},
        {"phase": "transfer", "rpc_method": "signAndSendTransaction", "rpc_meta": {}, "start_ts": t + 3.8, "end_ts": t + 5.2},
    ]
    for i in range(n_chunks):
        reqs.append({
            "phase": "transfer", "rpc_method": "signTransaction", "rpc_meta": {},
            "start_ts": t + 5.21 + i * 0.002, "end_ts": t + 5.6 + i * 0.005,
        })
    cur = t + 5.7
    for i in range(n_chunks):
        if serial:
            reqs.append({
                "phase": "transfer", "rpc_method": "sendTransaction", "rpc_meta": {"skipPreflight": True},
                "start_ts": cur, "end_ts": cur + 0.2,
            })
            cur += 0.205
        else:
            reqs.append({
                "phase": "transfer", "rpc_method": "sendTransaction", "rpc_meta": {"skipPreflight": True},
                "start_ts": cur + i * 0.002, "end_ts": cur + 0.22 + i * 0.004,
            })
    after_send = cur if serial else (cur + 0.30)
    reqs.append({
        "phase": "transfer", "rpc_method": "getSignatureStatuses", "rpc_meta": {"sig_count": n_chunks},
        "start_ts": after_send + 0.05, "end_ts": after_send + 0.20,
    })
    cur = after_send + 0.22
    if with_readback:
        reqs.append({
            "phase": "transfer", "rpc_method": "getAccountInfo", "rpc_meta": {"account": "ProofPK111"},
            "start_ts": cur, "end_ts": cur + 0.16,
        })
        cur += 0.18
    reqs.append({
        "phase": "transfer", "rpc_method": "signAndSendTransaction", "rpc_meta": {},
        "start_ts": cur, "end_ts": cur + 1.8 + extra_settle_s,
    })
    cur += 1.85 + extra_settle_s
    if blocking_close:
        reqs.append({
            "phase": "transfer", "rpc_method": "signAndSendTransaction", "rpc_meta": {},
            "start_ts": cur, "end_ts": cur + 2.5,
        })
        cur += 2.55
    reqs.append({
        "phase": "transfer", "rpc_method": "flow-receipt", "rpc_meta": {},
        "start_ts": cur + 0.3, "end_ts": cur + 0.35,
    })
    return reqs


def main() -> None:
    assert max_concurrency_and_overlaps([(0.0, 1.0), (1.0, 2.0)]) == (1, 0)
    assert max_concurrency_and_overlaps([(0.0, 1.0), (0.5, 1.5), (0.6, 1.2)]) == (3, 3)

    # 1. Clean concurrent run passes
    ok_res = analyze_and_gate_payment(
        _make_trace(serial=False, blocking_close=False, with_readback=True),
        phase="transfer", wall_ms=8500.0, proof_seconds=3.5, proof_pk="ProofPK111",
        max_post_proving_ms=12000.0, min_upload_txs=19, min_concurrent_sends=4,
    )
    assert ok_res["concurrency"]["max_concurrent_sends"] == 19
    assert ok_res["readback_verified"] is True
    assert ok_res["blocking_close_detected"] is False
    assert ok_res["stages_ms"]["account_prep"] < 500.0
    assert ok_res["post_proving_ms"] < 6000.0

    # 2. Serial upload rejected
    try:
        analyze_and_gate_payment(
            _make_trace(serial=True, blocking_close=False, with_readback=True),
            phase="transfer", wall_ms=12000.0, proof_seconds=3.5, proof_pk="ProofPK111",
            max_post_proving_ms=20000.0, min_upload_txs=19, min_concurrent_sends=4,
        )
        raise SystemExit("expected serial upload failure")
    except AssertionError as e:
        assert "upload sends not concurrent" in str(e), str(e)

    # 3. Blocking Stage 4 close rejected
    try:
        analyze_and_gate_payment(
            _make_trace(serial=False, blocking_close=True, with_readback=True),
            phase="transfer", wall_ms=11000.0, proof_seconds=3.5, proof_pk="ProofPK111",
            max_post_proving_ms=20000.0, min_upload_txs=19, min_concurrent_sends=4,
        )
        raise SystemExit("expected blocking close failure")
    except AssertionError as e:
        assert "Stage 4 close" in str(e), str(e)

    # 4. Missing read-back rejected
    try:
        analyze_and_gate_payment(
            _make_trace(serial=False, blocking_close=False, with_readback=False),
            phase="transfer", wall_ms=8000.0, proof_seconds=3.5, proof_pk="ProofPK111",
            max_post_proving_ms=12000.0, min_upload_txs=19, min_concurrent_sends=4,
        )
        raise SystemExit("expected missing read-back failure")
    except AssertionError as e:
        assert "read-back" in str(e), str(e)

    # 5. Slow post-proving rejected
    try:
        analyze_and_gate_payment(
            _make_trace(serial=False, blocking_close=False, with_readback=True, extra_settle_s=9.0),
            phase="transfer", wall_ms=17500.0, proof_seconds=3.5, proof_pk="ProofPK111",
            max_post_proving_ms=12000.0, min_upload_txs=19, min_concurrent_sends=4,
        )
        raise SystemExit("expected slow post-proving failure")
    except AssertionError as e:
        assert "exceeded threshold" in str(e), str(e)

    print("test_timing_gate: ALL PASS")


if __name__ == "__main__":
    main()
