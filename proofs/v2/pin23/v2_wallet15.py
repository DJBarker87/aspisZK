#!/usr/bin/env python3
"""Client R15 overlay: end-to-end payment latency optimisations (FASTPAY.md).

R15 applies on top of Client R14 + PIN-7 master v5 (`pin18/v2_pin6.py --mode client`,
`pin20/v2_wallet13.py`, `pin22/v2_wallet14.py`, `vaultbump/client.py`) and replaces
the seven client/relayer orchestration files recorded in `pin23-client-r15.sha256`.
No file of the client-proof closure (`crates/aspis-core`, `aspis-statement`,
`aspis-prover`, `aspis-r1-cost-probe`, root `Cargo.toml`), no program source, and
no wallet Rust/WASM source (`v2-browser-wallet/src/`, `WASM_INTEGRITY`) is touched.

  v2_wallet15.py TREE      TREE is a Client R14 + PIN-7 tree. Every input file in
                           `pin23-client-r14-pin7-pre.sha256` must match before the
                           copy; every output file in `pin23-client-r15.sha256` must
                           match afterwards.
"""
from __future__ import annotations

import hashlib
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rows(p: Path) -> dict[str, str]:
    out = {}
    for line in p.read_text().splitlines():
        if line.strip():
            d, f = line.split(maxsplit=1)
            out[f.strip()] = d
    return out


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    tree = Path(sys.argv[1]).resolve()
    pre = rows(HERE / "pin23-client-r14-pin7-pre.sha256")
    post = rows(HERE / "pin23-client-r15.sha256")
    bad = []
    for f, d in pre.items():
        p = tree / f
        if not p.is_file() or sha(p) != d:
            bad.append(f"R14+PIN7 input {f}: {sha(p) if p.is_file() else 'missing'} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    for f, d in post.items():
        src = HERE / "files" / f
        if sha(src) != d:
            bad.append(f"recorded R15 file {f}: {sha(src)} != {d}")
            continue
        dst = tree / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    for f, d in post.items():
        if sha(tree / f) != d:
            bad.append(f"R15 output {f}: {sha(tree / f)} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    print(f"client R15: {len(post)} files replaced")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
