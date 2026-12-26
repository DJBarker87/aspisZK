"""Keep the authenticated paths for the first 256 fibres from each raw run."""
from pathlib import Path
import hashlib
import struct
import sys

N = 1 << 21


def read(f, offset):
    f.seek(offset)
    head = f.read(4)
    n, = struct.unpack("<I", head)
    assert n <= 2598
    raw, answer = f.read(n), f.read(32)
    assert hashlib.sha256(raw).digest() == answer
    return head + raw + answer


def collect(path):
    with path.open("rb") as f:
        result = bytearray()
        for offset, width in [(1407595, 512), (1586857436, 160), (2434126791, 160)]:
            stride = width + 142
            # Each 1,024-leaf C1 or C2 block precedes four 256-leaf reductions.
            # The folded commitment reduces one subtree at a time.
            size = 256 if offset == 2434126791 else 1024
            bottom = offset + size * stride
            top = offset + N * stride + (N - N//256) * 102
            offsets = [offset + 72 + q*stride for q in range(256)]
            offsets += [bottom + 102*i for i in range(255)]
            for h in range(12, -1, -1):
                offsets.append(top)
                top += 102 << h
            events = [read(f, x) for x in offsets]
            lookup = {e[-32:]: e[4:-32] for e in events}
            assert len(lookup) == 524
            for q in range(256):
                d = events[-1][-32:]
                for k in reversed(range(21)):
                    branch = lookup[d]
                    assert branch[:2] == b'\x52\x02'
                    j = 2 + 32*((q >> k) & 1)
                    d = branch[j:j+32]
                assert d == events[q][-32:]
            result.extend(b''.join(events))
        return result


for arg in sys.argv[1:]:
    path = Path(arg)
    data = collect(path)
    path.with_suffix('.paths').write_bytes(data)
    print(path.name, hashlib.sha256(data).hexdigest())
