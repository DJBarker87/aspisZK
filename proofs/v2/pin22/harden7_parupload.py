#!/usr/bin/env python3
"""Parallel proof staging overlay for a hardened H1-H4 (`harden7`) workspace tree.

Applies on top of `docs/v2-128/harden7/overlay.py` in a disposable tree: verifies that
`v2-wallet-service/src/bin/relayer_v2.rs` matches its `harden7` digest, replaces it with
the parallel-staging H1-H4 copy under `pin22/files-harden7/`, and checks the output hash.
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
    pre = rows(HERE / "pin22-harden7-pre.sha256")
    post = rows(HERE / "pin22-harden7-post.sha256")
    for f, d in pre.items():
        p = tree / f
        if not p.is_file() or sha(p) != d:
            raise SystemExit(f"harden7 input {f}: {sha(p) if p.is_file() else 'missing'} != {d}")
    for f, d in post.items():
        src = HERE / "files-harden7" / f
        if sha(src) != d:
            raise SystemExit(f"recorded harden7-parupload file {f}: {sha(src)} != {d}")
        dst = tree / f
        shutil.copyfile(src, dst)
        if sha(dst) != d:
            raise SystemExit(f"output {f}: {sha(dst)} != {d}")
    print(f"harden7 parallel upload: {len(post)} relayer file replaced")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
