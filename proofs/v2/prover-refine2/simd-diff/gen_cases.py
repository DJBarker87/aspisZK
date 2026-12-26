#!/usr/bin/env python3
"""Generate differential cases for the pinned SHA-256 kernels and their FIPS 180-4 reference.

Usage: gen_cases.py SEED SCALE CASES_OUT EXPECTED_OUT

The expected output is computed from the message formats of the scalar prover path
(`private_leaf_hash_with_digest`, `salt_at`, binary/4-ary Merkle nodes) with Python's
hashlib SHA-256, independently of the Rust kernels. The midstate case uses a pure
Python FIPS 180-4 compression function.
"""
import hashlib
import random
import struct
import sys

C1, C2, FOLDED, FOLDED_G = 512, 160, 80, 160
U32 = 1 << 32


def sha(b: bytes) -> bytes:
    return hashlib.sha256(b).digest()


def salt(seed: bytes, u: int) -> bytes:
    return sha(seed + struct.pack("<I", u % U32))


def leaf(tag: int, payload: bytes, s: bytes) -> bytes:
    return sha(bytes([0x10, tag]) + payload + s)


def node(arity: int, children) -> bytes:
    return sha(bytes([0x52, arity]) + b"".join(children))


K = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
    0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
    0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
]
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & 0xFFFFFFFF


def compress(st, block: bytes):
    w = list(struct.unpack(">16I", block))
    for i in range(16, 64):
        s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3)
        s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & 0xFFFFFFFF)
    a, b, c, d, e, f, g, h = st
    for i in range(64):
        t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i]) & 0xFFFFFFFF
        t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & 0xFFFFFFFF
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & 0xFFFFFFFF, c, b, a, (t1 + t2) & 0xFFFFFFFF
    return [(x + y) & 0xFFFFFFFF for x, y in zip(st, [a, b, c, d, e, f, g, h])]


def payload(rng: random.Random, n: int) -> bytes:
    mode = rng.random()
    if mode < 0.05:
        return bytes(n)
    if mode < 0.10:
        return b"\xff" * n
    return rng.randbytes(n)


def start(rng: random.Random, n: int) -> int:
    mode = rng.random()
    if mode < 0.60:
        return rng.randrange(0, 1 << 21)  # prover leaf indices are below 2^21
    if mode < 0.70:
        return 0
    if mode < 0.85:  # carries across byte boundaries of the little-endian counter
        return max(0, rng.choice([1 << 8, 1 << 16, 1 << 24]) - rng.randrange(0, 2 * n + 1))
    return U32 - n - rng.randrange(0, 64) - 1  # top of the u32 range (usize is 32-bit on wasm32)


def main() -> None:
    rng = random.Random(int(sys.argv[1]))
    scale = int(sys.argv[2])
    cases, expected = [], []
    counts = {}

    def add(kind, line, exp):
        cases.append(line)
        expected.append(exp)
        counts[kind] = counts.get(kind, 0) + 1

    def batch_n(big):
        return big if rng.random() < 0.01 else 4 * rng.randrange(1, 17)

    for kind, width, tagged, big in (("c1", C1, True, 1024), ("c2", C2, True, 1024),
                                     ("fa", FOLDED, False, 256), ("ga", FOLDED_G, False, 256)):
        for _ in range(100 * scale):
            n = batch_n(big)
            sd = rng.randbytes(32)
            st = start(rng, n)
            tag = rng.randrange(256) if tagged else 0x72
            data = payload(rng, n * width)
            out = b"".join(leaf(tag, data[u * width:(u + 1) * width], salt(sd, st + u)) for u in range(n))
            head = f"{kind} {tag} " if tagged else f"{kind} "
            add(kind, f"{head}{sd.hex()} {st} {n} {data.hex()}", out.hex())
    for kind, width in (("fi", FOLDED), ("gi", FOLDED_G)):
        for _ in range(100 * scale):
            n = batch_n(256)
            sd = rng.randbytes(32)
            st = start(rng, n)
            out = b"".join(leaf(0x72, bytes(width), salt(sd, st + u)) for u in range(n))
            add(kind, f"{kind} {sd.hex()} {st} {n}", out.hex())
    for kind, arity in (("rb", 2), ("r4", 4)):
        for _ in range(150 * scale):
            nxt = rng.choice([128, 64]) if rng.random() < 0.01 else rng.randrange(1, 41)
            buf = payload(rng, 32 * arity * nxt)
            ch = [buf[32 * i:32 * i + 32] for i in range(arity * nxt)]
            out = b"".join(node(arity, ch[arity * p:arity * p + arity]) for p in range(nxt))
            add(kind, f"{kind} {nxt} {buf.hex()}", out.hex())
    for _ in range(50 * scale):
        arity, keep = (2, 8) if rng.random() < 0.6 else (4, rng.randrange(1, 5))
        level = [rng.randbytes(32) for _ in range(arity ** keep)]
        line = f"rs {arity} {keep} {b''.join(level).hex()}"
        for _ in range(keep):
            level = [node(arity, level[i:i + arity]) for i in range(0, len(level), arity)]
        add("rs", line, level[0].hex())
    blk = bytes([0x10, 0x72]) + bytes(62)
    m1 = compress(IV, blk)
    m2 = compress(m1, bytes(64))
    add("ms", "ms", b"".join(struct.pack(">I", x) for x in m1 + m2).hex())

    with open(sys.argv[3], "w") as f:
        f.write("\n".join(cases) + "\n")
    with open(sys.argv[4], "w") as f:
        f.write("\n".join(expected) + "\n")
    digests = sum(len(e) // 64 for e in expected)
    print("cases", len(cases), "digests", digests, " ".join(f"{k}={v}" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()
