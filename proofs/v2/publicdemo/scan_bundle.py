#!/usr/bin/env python3
"""Scan built static V2 demo bundles for secrets, private paths, and integrity mismatches.

Usage:
  scan_bundle.py --devnet DIR --edgenet DIR [--out REPORT.json]
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import re
import sys
from pathlib import Path

FORBIDDEN_PATTERNS = [
    ("rpc_provider_name", re.compile(b"hel" + b"ius", re.I)),
    ("api_key", re.compile(rb"api[-_]?key\s*[:=]", re.I)),
    ("private_key_pem", re.compile(rb"BEGIN [A-Z ]*PRIVATE KEY")),
    ("home_path", re.compile(b"/(?:ho" + b"me|Us" + b"ers)/[A-Za-z0-9._-]+")),
    ("private_tailnet_ip", re.compile(b"100\\.10" + b"8\\.\\d+\\.\\d+")),
    ("personal_email_domain", re.compile(b"gm" + b"ail\\.com", re.I)),
    ("test_provider", re.compile(rb"test-provider\.json")),
    ("warm_checkpoint", re.compile(rb"warm-checkpoint")),
]

# Detect Solana 64-byte JSON keypair arrays like [12,34,...]
KEYPAIR_ARRAY_RE = re.compile(rb"\[\s*(?:\d{1,3}\s*,\s*){63}\d{1,3}\s*\]")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sri_file(path: Path) -> str:
    return "sha256-" + base64.b64encode(hashlib.sha256(path.read_bytes()).digest()).decode("ascii")


def scan_dir(root: Path, label: str) -> dict:
    files = sorted(p for p in root.rglob("*") if p.is_file())
    hits: list[dict] = []
    manifest: list[dict] = []

    if (root / "provider-test.js").exists():
        hits.append({"file": "provider-test.js", "rule": "test_provider_present"})

    wasm_path = root / "pkg/v2_browser_wallet_bg.wasm"
    fw_path = root / "flow-worker.js"
    if not wasm_path.is_file():
        hits.append({"file": "pkg/v2_browser_wallet_bg.wasm", "rule": "missing_wasm"})
        wasm_sri = None
    else:
        wasm_sri = sri_file(wasm_path)

    sri_ok = False
    if fw_path.is_file() and wasm_sri:
        m = re.search(r"WASM_INTEGRITY='(sha256-[A-Za-z0-9+/=]+)'", fw_path.read_text())
        sri_ok = bool(m and m.group(1) == wasm_sri)
        if not sri_ok:
            hits.append({"file": "flow-worker.js", "rule": "wasm_integrity_mismatch", "expected": wasm_sri, "got": m.group(1) if m else None})

    for p in files:
        rel = p.relative_to(root).as_posix()
        data = p.read_bytes()
        manifest.append({"path": rel, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
        for name, rx in FORBIDDEN_PATTERNS:
            # Skip binary-false-positive check for tiny patterns only if needed; all patterns above are ASCII strings.
            if rx.search(data):
                hits.append({"file": rel, "rule": name})
        if p.suffix != ".wasm" and KEYPAIR_ARRAY_RE.search(data):
            hits.append({"file": rel, "rule": "json_keypair_array"})

    return {
        "bundle": label,
        "file_count": len(files),
        "total_bytes": sum(f["bytes"] for f in manifest),
        "wasm_sha256": sha256_file(wasm_path) if wasm_path.is_file() else None,
        "wasm_bytes": wasm_path.stat().st_size if wasm_path.is_file() else None,
        "wasm_sri": wasm_sri,
        "wasm_sri_verified": sri_ok,
        "forbidden_hits": hits,
        "ok": len(hits) == 0 and sri_ok,
        "files": manifest,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--devnet", required=True, type=Path)
    ap.add_argument("--edgenet", required=True, type=Path)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    report = {
        "devnet": scan_dir(args.devnet.resolve(), "devnet"),
        "edgenet": scan_dir(args.edgenet.resolve(), "edgenet"),
    }
    report["ok"] = report["devnet"]["ok"] and report["edgenet"]["ok"]

    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    print(json.dumps({
        "ok": report["ok"],
        "devnet_files": report["devnet"]["file_count"],
        "devnet_hits": report["devnet"]["forbidden_hits"],
        "devnet_wasm_sha256": report["devnet"]["wasm_sha256"],
        "edgenet_files": report["edgenet"]["file_count"],
        "edgenet_hits": report["edgenet"]["forbidden_hits"],
        "edgenet_wasm_sha256": report["edgenet"]["wasm_sha256"],
    }, indent=2))
    if not report["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
