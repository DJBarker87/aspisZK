#!/usr/bin/env python3
"""Client R14 overlay: parallel proof staging and staging read-back verification in relayer_v2.

R14 applies on top of Client R13 (or Client R13 + PIN-7 master v5) and replaces only
`v2-wallet-service/src/bin/relayer_v2.rs` with the copy under `pin22/files/`.
No file of the client-proof closure (`crates/aspis-core`, `aspis-statement`, `aspis-prover`,
`aspis-r1-cost-probe`, root `Cargo.toml`) and no program source is touched.

  v2_wallet14.py TREE      TREE is a Client R13 (or R13 + PIN-7) tree.  Every input file in
                           `pin22-client-r13-pre.sha256` must match before the copy; every
                           output file in `pin22-client-r14.sha256` must match afterwards.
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
    pre = rows(HERE / "pin22-client-r13-pre.sha256")
    post = rows(HERE / "pin22-client-r14.sha256")
    bad = []
    for f, d in pre.items():
        p = tree / f
        if not p.is_file() or sha(p) != d:
            bad.append(f"R13 input {f}: {sha(p) if p.is_file() else 'missing'} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    for f, d in post.items():
        src = HERE / "files" / f
        if sha(src) != d:
            bad.append(f"recorded R14 file {f}: {sha(src)} != {d}")
            continue
        dst = tree / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    for f, d in post.items():
        if sha(tree / f) != d:
            bad.append(f"R14 output {f}: {sha(tree / f)} != {d}")
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    print(f"client R14: {len(post)} relayer file replaced")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
