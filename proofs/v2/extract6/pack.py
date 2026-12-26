"""Encode only the three complete tree runs. Keep other queries verbatim."""
import hashlib
from pathlib import Path
import struct
import sys

N = 1 << 21
U32 = struct.Struct("<I")


def pack(path):
    with path.open("rb") as f, path.with_suffix(".roq").open("wb") as out:
        for tag, size in [(0x71, 512), (0xf1, 160), (0x72, 160)]:
            start = f.tell()
            while True:
                pos = f.tell()
                n, = U32.unpack(f.read(4))
                assert n <= 1 << 20
                msg = f.read(n)
                answer = f.read(32)
                if n == size + 34 and msg[:2] == bytes([16, tag]):
                    break
            # The salt lookup immediately precedes the first leaf.
            pos -= 72
            f.seek(start)
            out.write(U32.pack(pos - start))
            out.write(f.read(pos - start))
            sample = f.read((72 + size + 70) * 256)
            assert sample[:4] == U32.pack(36) and sample[36:40] == bytes(4)
            out.write(sample)
            f.seek(pos + N * (72 + size + 70) + (N - 1) * 102 - 32)
            root = f.read(32)
            print(path.name, hex(tag), pos, root.hex())
            out.write(root)
        out.write(f.read())
    for file in (path, path.with_suffix(".roq")):
        with file.open("rb") as f:
            print(hashlib.file_digest(f, "sha256").hexdigest(), file.name)


for arg in sys.argv[1:]:
    pack(Path(arg))
