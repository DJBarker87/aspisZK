#!/usr/bin/env python3
"""Fast-payment overlay for a hardened H1-H4 (`harden7` + `harden7_parupload`) tree.

Applies on top of `docs/v2-128/harden7/overlay.py` + `docs/v2-128/pin22/harden7_parupload.py`:
verifies that `v2-wallet-service/src/lib.rs` and `v2-wallet-service/src/bin/relayer_v2.rs`
match `pin23-harden7-pre.sha256`, replaces them with the copies under `pin23/files-harden7/`
(keep-alive HTTP pool, cached rent minima and blockhash, 75 ms polling, long-poll /status),
and verifies the output hashes against `pin23-harden7-post.sha256`.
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
    pre = rows(HERE / "pin23-harden7-pre.sha256")
    post = rows(HERE / "pin23-harden7-post.sha256")
    for f, d in pre.items():
        p = tree / f
        if not p.is_file() or sha(p) != d:
            raise SystemExit(f"harden7+parupload input {f}: {sha(p) if p.is_file() else 'missing'} != {d}")
    for f, d in post.items():
        src = HERE / "files-harden7" / f
        if sha(src) != d:
            raise SystemExit(f"recorded harden7-fastpay file {f}: {sha(src)} != {d}")
        dst = tree / f
        shutil.copyfile(src, dst)
        if sha(dst) != d:
            raise SystemExit(f"output {f}: {sha(dst)} != {d}")
    print(f"harden7 fastpay: {len(post)} service files replaced")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
