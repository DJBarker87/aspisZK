#!/usr/bin/env python3
"""Shared CDP network-trace stage breakdown and concurrency/latency gate for V2 demo visitor tests."""
from __future__ import annotations

import json
import urllib.parse


def parse_rpc_post(url: str, post_data: str | None) -> tuple[str | None, dict]:
    path = urllib.parse.urlsplit(url).path
    meta: dict = {}
    if not post_data:
        return None, meta
    meta["post_bytes"] = len(post_data)
    try:
        j = json.loads(post_data)
    except Exception:
        return None, meta
    if not isinstance(j, dict):
        return None, meta
    method = j.get("method")
    if isinstance(method, str):
        params = j.get("params")
        if isinstance(params, list):
            if method == "sendTransaction" and len(params) >= 2 and isinstance(params[1], dict):
                meta["skipPreflight"] = params[1].get("skipPreflight")
            elif method == "getSignatureStatuses" and params and isinstance(params[0], list):
                meta["sig_count"] = len(params[0])
            elif method == "getAccountInfo" and len(params) >= 2 and isinstance(params[1], dict):
                meta["commitment"] = params[1].get("commitment")
                meta["account"] = str(params[0])
            elif method == "getMinimumBalanceForRentExemption" and params:
                meta["space"] = params[0]
        elif isinstance(params, dict):
            if "respond_after" in params:
                meta["respond_after"] = params["respond_after"]
        return method, meta
    if path.endswith("/aspis/session"):
        return "aspis/session", meta
    if path.endswith("/account-facts"):
        return "account-facts", meta
    if path.endswith("/flow-receipt"):
        return "flow-receipt", meta
    return None, meta


def max_concurrency_and_overlaps(intervals: list[tuple[float, float]]) -> tuple[int, int]:
    """Return (max_simultaneous, overlapping_pair_count) for half-open [start, end] intervals."""
    clean = [(s, e) for s, e in intervals if s is not None and e is not None and e >= s]
    if not clean:
        return 0, 0
    events: list[tuple[float, int]] = []
    for s, e in clean:
        events.append((s, 1))
        events.append((e, -1))
    # Process starts (+1) before ends (-1) at equal timestamps only if strictly overlapping;
    # here process ends (-1) before starts (+1) so back-to-back serial calls do not count as concurrent.
    events.sort(key=lambda x: (x[0], x[1]))
    cur = 0
    peak = 0
    for _, delta in events:
        cur += delta
        if cur > peak:
            peak = cur
    overlaps = 0
    for i in range(len(clean)):
        s1, e1 = clean[i]
        for j in range(i + 1, len(clean)):
            s2, e2 = clean[j]
            if s1 < e2 and s2 < e1:
                overlaps += 1
    return peak, overlaps


def _span_ms(recs: list[dict]) -> float:
    starts = [r["start_ts"] for r in recs if r.get("start_ts") is not None]
    ends = [r["end_ts"] for r in recs if r.get("end_ts") is not None]
    if not starts or not ends:
        return 0.0
    return round((max(ends) - min(starts)) * 1000.0, 1)


def analyze_and_gate_payment(
    requests: list[dict],
    *,
    phase: str,
    wall_ms: float,
    proof_seconds: float,
    proof_pk: str | None = None,
    max_post_proving_ms: float,
    min_upload_txs: int = 16,
    min_concurrent_sends: int = 4,
    enforce: bool = True,
) -> dict:
    """Summarize per-stage approval-to-settled latency and enforce concurrency + latency gates."""
    ph = [r for r in requests if r.get("phase") == phase and r.get("start_ts") is not None]
    ph.sort(key=lambda r: r["start_ts"])

    # Locate the first post-proving call: aspis/session or getMinimumBalanceForRentExemption or getLatestBlockhash after getSlot
    sign_and_sends = [r for r in ph if r.get("rpc_method") == "signAndSendTransaction"]
    sign_onlys = [r for r in ph if r.get("rpc_method") == "signTransaction"]
    upload_sends = [
        r for r in ph
        if r.get("rpc_method") == "sendTransaction" and r.get("rpc_meta", {}).get("skipPreflight") is True
    ]
    upload_polls = [
        r for r in ph
        if r.get("rpc_method") == "getSignatureStatuses" and (r.get("rpc_meta", {}).get("sig_count") or 0) >= 1
    ]
    readbacks = [
        r for r in ph
        if r.get("rpc_method") == "getAccountInfo"
        and (
            (proof_pk and r.get("rpc_meta", {}).get("account") == proof_pk)
            or (
                upload_sends
                and len(sign_and_sends) >= 2
                and r["start_ts"] >= min(x["start_ts"] for x in upload_sends)
                and r["start_ts"] <= sign_and_sends[1]["start_ts"]
            )
        )
    ]

    # Identify open (first signAndSend) and settle (second signAndSend) in Kora mode
    open_rec = sign_and_sends[0] if len(sign_and_sends) >= 1 else None
    settle_rec = sign_and_sends[1] if len(sign_and_sends) >= 2 else None

    # First post-proving call: the earliest aspis/session, rent, or blockhash call
    # before open_rec (plus any regV2 getAccountInfo launched in the same parallel batch,
    # excluding pre-proving pool/checkpoint getAccountInfo calls that precede the STARK prover).
    post_prove_start_ts = None
    if open_rec is not None:
        slot_before_open = [
            r for r in ph if r.get("rpc_method") == "getSlot" and r["start_ts"] < open_rec["start_ts"]
        ]
        prove_anchor = slot_before_open[-1]["end_ts"] if slot_before_open and slot_before_open[-1].get("end_ts") else None
        prep_anchors = [
            r for r in ph
            if r["start_ts"] <= open_rec["start_ts"]
            and (prove_anchor is None or r["start_ts"] >= prove_anchor)
            and r.get("rpc_method") in (
                "aspis/session",
                "getMinimumBalanceForRentExemption",
                "getLatestBlockhash",
            )
        ]
        if prep_anchors:
            anchor_ts = min(r["start_ts"] for r in prep_anchors)
            # Include regV2 getAccountInfo launched in the same Promise.all wave (within 50 ms).
            ai_wave = [
                r["start_ts"] for r in ph
                if r.get("rpc_method") == "getAccountInfo"
                and anchor_ts - 0.05 <= r["start_ts"] <= open_rec["start_ts"]
            ]
            post_prove_start_ts = min([anchor_ts, *ai_wave])
        else:
            post_prove_start_ts = open_rec["start_ts"]

    # End of settlement verification: last request in the phase up through flow-receipt (excluding detached bg close)
    receipt_recs = [r for r in ph if r.get("rpc_method") == "flow-receipt"]
    settle_end_ts = None
    if receipt_recs and receipt_recs[-1].get("start_ts") is not None:
        settle_end_ts = receipt_recs[-1]["start_ts"]
    elif ph:
        finished = [r["end_ts"] for r in ph if r.get("end_ts") is not None]
        settle_end_ts = max(finished) if finished else None

    # Detect whether a blocking Stage 4 close ran BEFORE flow-receipt (i.e. >= 3 signAndSend before receipt)
    sas_before_receipt = [
        r for r in sign_and_sends
        if settle_end_ts is None or r["start_ts"] < settle_end_ts
    ]
    blocking_close_detected = len(sas_before_receipt) >= 3

    send_intervals = [(r["start_ts"], r["end_ts"]) for r in upload_sends if r.get("end_ts") is not None]
    max_concurrent_sends, overlapping_send_pairs = max_concurrency_and_overlaps(send_intervals)

    sign_intervals = [(r["start_ts"], r["end_ts"]) for r in sign_onlys if r.get("end_ts") is not None]
    max_concurrent_signs, overlapping_sign_pairs = max_concurrency_and_overlaps(sign_intervals)

    post_proving_ms = (
        round((settle_end_ts - post_prove_start_ts) * 1000.0, 1)
        if post_prove_start_ts is not None and settle_end_ts is not None and settle_end_ts >= post_prove_start_ts
        else round(max(0.0, wall_ms - proof_seconds * 1000.0), 1)
    )
    account_prep_ms = (
        round((open_rec["start_ts"] - post_prove_start_ts) * 1000.0, 1)
        if open_rec is not None and post_prove_start_ts is not None
        else 0.0
    )
    open_ms = round((open_rec["end_ts"] - open_rec["start_ts"]) * 1000.0, 1) if open_rec and open_rec.get("end_ts") else 0.0
    settle_ms = round((settle_rec["end_ts"] - settle_rec["start_ts"]) * 1000.0, 1) if settle_rec and settle_rec.get("end_ts") else 0.0
    post_settle_verify_ms = (
        round((settle_end_ts - settle_rec["end_ts"]) * 1000.0, 1)
        if settle_rec and settle_rec.get("end_ts") and settle_end_ts is not None and settle_end_ts >= settle_rec["end_ts"]
        else 0.0
    )

    summary = {
        "phase": phase,
        "wall_ms": round(wall_ms, 1),
        "prove_ms": round(proof_seconds * 1000.0, 1),
        "post_proving_ms": post_proving_ms,
        "max_post_proving_ms_threshold": max_post_proving_ms,
        "stages_ms": {
            "account_prep": account_prep_ms,
            "open": open_ms,
            "upload_sign": _span_ms(sign_onlys),
            "upload_send": _span_ms(upload_sends),
            "upload_confirm": _span_ms(upload_polls),
            "readback": _span_ms(readbacks),
            "settle": settle_ms,
            "post_settle_verify": post_settle_verify_ms,
        },
        "counts": {
            "sign_only": len(sign_onlys),
            "upload_sends": len(upload_sends),
            "upload_confirm_polls": len(upload_polls),
            "readback_calls": len(readbacks),
            "sign_and_send_before_settled": len(sas_before_receipt),
        },
        "concurrency": {
            "max_concurrent_signs": max_concurrent_signs,
            "overlapping_sign_pairs": overlapping_sign_pairs,
            "max_concurrent_sends": max_concurrent_sends,
            "overlapping_send_pairs": overlapping_send_pairs,
        },
        "blocking_close_detected": blocking_close_detected,
        "readback_verified": len(readbacks) >= 1,
    }

    if enforce:
        failures: list[str] = []
        if len(upload_sends) < min_upload_txs:
            failures.append(f"expected >= {min_upload_txs} upload sendTransaction calls, got {len(upload_sends)}")
        if overlapping_send_pairs == 0 or max_concurrent_sends < min_concurrent_sends:
            failures.append(
                f"upload sends not concurrent: max_concurrent_sends={max_concurrent_sends} (< {min_concurrent_sends}), "
                f"overlapping_send_pairs={overlapping_send_pairs}"
            )
        if len(readbacks) < 1:
            failures.append("missing staged proof getAccountInfo read-back before settlement")
        if blocking_close_detected:
            failures.append("Stage 4 close blocked before settled (found >= 3 signAndSendTransaction before receipt)")
        if post_proving_ms > max_post_proving_ms:
            failures.append(
                f"post_proving_ms {post_proving_ms:.1f} ms exceeded threshold {max_post_proving_ms:.1f} ms"
            )
        if failures:
            raise AssertionError(f"timing gate failed for {phase}: {'; '.join(failures)}; summary={json.dumps(summary)}")

    return summary
