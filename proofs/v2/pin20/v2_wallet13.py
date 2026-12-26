#!/usr/bin/env python3
"""Client R13 overlay: payment splitting in both wallets and a 900-slot default expiry window.

R13 is client R12 (the base tree with `pin18/v2_pin6.py --mode client --wasm-integrity <SRI>` applied) with
thirteen wallet files replaced by the copies under `pin20/files/`.  No file of the client-proof closure
(`crates/aspis-core`, `aspis-statement`, `aspis-prover`, `aspis-r1-cost-probe`, root `Cargo.toml`) and no
program source is touched.

  v2_wallet13.py TREE      TREE is a client R12 tree.  Every file that exists in R12 must carry the hash in
                           `pin20-client-r12-pre.sha256`; after the copy every file must carry the hash in
                           `pin20-client-r13.sha256`.  Exit status 1 on any mismatch.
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
    pre, post = rows(HERE / "pin20-client-r12-pre.sha256"), rows(HERE / "pin20-client-r13.sha256")
    bad = []
    for f, d in pre.items():
        p = tree / f
        if not p.is_file() or sha(p) != d:
            bad.append(f"R12 input {f}: {sha(p) if p.is_file() else 'missing'} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    for f, d in post.items():
        src = HERE / "files" / f
        if sha(src) != d:
            bad.append(f"recorded R13 file {f}: {sha(src)} != {d}")
            continue
        dst = tree / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    for f, d in post.items():
        if sha(tree / f) != d:
            bad.append(f"R13 output {f}: {sha(tree / f)} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    print(f"client R13: {len(post)} wallet files replaced ({len(pre)} from R12, {len(post) - len(pre)} new)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
