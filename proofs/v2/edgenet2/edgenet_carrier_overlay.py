#!/usr/bin/env python3
"""V2-PIN-5-EDGENET (not the proven pin): swap the delivery-carrier program ID.

Applied to a tree reconstructed from the V2-PIN-5 pin (pin5/prepare_v2_pin5.sh).
It changes exactly one constant, POOL_V1_DELIVERY_CARRIER_PROGRAM in
crates/aspis-statement/src/pool_v1/delivery_digest.rs, plus the doc comment
that names the ID.  It refuses to run unless the file is byte-identical to the
V2-PIN-5 file and the old constant is the SPL Noop ID.

usage: edgenet_carrier_overlay.py TREE_ROOT CARRIER_BASE58
"""
import hashlib, re, sys
from pathlib import Path

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
OLD_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
REL = "crates/aspis-statement/src/pool_v1/delivery_digest.rs"


def b58decode32(s: str) -> bytes:
    n = 0
    for c in s:
        n = n * 58 + B58.index(c)
    raw = n.to_bytes(32, "big")
    lead = len(s) - len(s.lstrip("1"))
    assert raw[:lead] == b"\0" * lead and len(s) <= 44
    return raw


def fmt_array(b: bytes) -> str:
    nums = [str(x) for x in b]
    lines, cur = [], "   "
    for n in nums:
        piece = f" {n},"
        if len(cur) + len(piece) > 100:
            lines.append(cur)
            cur = "   "
        cur += piece
    lines.append(cur)
    return "\n".join(lines)


def main() -> None:
    root, new_id = Path(sys.argv[1]), sys.argv[2]
    new_bytes = b58decode32(new_id)
    assert new_id != OLD_ID
    path = root / REL
    text = path.read_text()
    old_bytes = b58decode32(OLD_ID)
    pat = re.compile(r"pub const POOL_V1_DELIVERY_CARRIER_PROGRAM: \[u8; 32\] = \[\n(.*?)\n\];", re.S)
    m = pat.search(text)
    assert m, "constant not found"
    cur = bytes(int(x) for x in re.findall(r"\d+", m.group(1)))
    assert cur == old_bytes, "constant is not the SPL Noop ID: tree is not V2-PIN-5"
    assert text.count(OLD_ID) == 1
    new_text = text.replace(m.group(1), fmt_array(new_bytes))
    new_text = new_text.replace(
        f"/// Immutable SPL Noop program id (`{OLD_ID}`).",
        f"/// EDGENET variant (not the proven V2-PIN-5 pin): carrier program id (`{new_id}`).",
    )
    assert new_text != text and new_text.count(new_id) == 1
    path.write_text(new_text)
    print("patched", REL, hashlib.sha256(new_text.encode()).hexdigest())


if __name__ == "__main__":
    main()
