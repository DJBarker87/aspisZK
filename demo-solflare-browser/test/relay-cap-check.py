#!/usr/bin/env python3
"""Fails if the /relay/ body cap in demo_server.py differs from the relayer's largest canonical body.

58259 = REQUEST_BYTES 388 + PROOF_BYTES 56,503 + RECIPIENT_ENVELOPE_BYTES 1,232 + CHANGE_ENVELOPE_BYTES 136
(aspis_wallet::relayer::MAX_REQUEST_BYTES, a private transfer). The Rust side is pinned by the test
`canonical_body_lengths_and_the_http_cap` in crates/aspis-wallet/src/relayer.rs."""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
EXPECTED = 388 + 56503 + 1232 + 136
assert EXPECTED == 58259
py = (ROOT / "demo-solflare-browser/devnet/demo_server.py").read_text()
caps = []
for m in re.finditer(r"startswith\('/relay/'\):(.*?)(?=\n            if )", py, re.S):
    caps += re.findall(r"self\.body\((\d+)\)", m.group(1))
rs = (ROOT / "crates/aspis-wallet/src/relayer.rs").read_text()
consts = {k: int(v) for k, v in re.findall(r"const (REQUEST_BYTES|PROOF_BYTES): usize = (\d+);", rs)}
if caps != [str(EXPECTED)] or consts != {"REQUEST_BYTES": 388, "PROOF_BYTES": 56503}:
    print(f"FAIL: demo_server /relay/ caps {caps}, Rust constants {consts}, expected [{EXPECTED}]")
    sys.exit(1)
print(f"ok: /relay/ body cap {EXPECTED}")
