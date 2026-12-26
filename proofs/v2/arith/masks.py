"""Compare the two permutations on the same PIN-5 private draws."""
from hashlib import sha256
from pathlib import Path
import struct
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "prover8"))
from inputs import calls

P = 2**31 - 1
Q = P**5


def physical(j):
    return j%4*64 + (j//4)%4*256 + (j//16)%4*16 + (j//64)%4 + (j//256)%4*4


def rows(round_index, degree):
    # maskIndex and swapDigits, followed by the original take offset in D.
    j = (64 if round_index < 8 else 704) + 32*round_index + degree + 2*(degree//14)
    slot = 270 + round_index if degree == 0 else 27*round_index + degree - 1
    return physical(j), 2366 + slot - 2048


def summed(weights, values):
    return struct.pack("<5I", *(sum(w * (v // P**k % P)
                                    for w, v in zip(weights, values)) % P for k in range(5)))


def main():
    if not __debug__:
        raise RuntimeError("checks require normal Python assertions")
    keys = calls()
    digests = [sha256(x).digest() for x in keys]
    for seed in (10926, 11951, 12976):
        for j in range(1024):
            assert keys[seed+1+j] == digests[seed] + struct.pack("<I", j)
            assert int.from_bytes(digests[seed+1+j], "little") < 2**256 // Q * Q
    assert all(x != bytes(32) for x in (digests[1], digests[3], digests[4]))
    assert all((int.from_bytes(d[:4], "little") & P) < P for d in digests[2680:10926])
    assert all((x & P) < P for d in digests[6:2675] for x in struct.unpack("<8I", d))
    d = [int.from_bytes(v, "little") % Q for v in digests[10927:11951]]
    proof = (root/"b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin").read_bytes()
    assert sha256(proof).hexdigest() == "ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f"
    assert proof[160:165] == bytes([2,20,0,0,0])
    w = [0]*1024
    v = [0]*1024
    different = 0
    for i in range(10):
        for k in range(28):
            a, b = rows(i,k)
            assert w[a] == v[b] == 0
            w[a] = v[b] = 1024 if k == 0 else 512
            different += d[a] != d[b]
    assert rows(0,0) == (1,588)
    assert (w[1], v[1]) == (1024,0)
    assert summed(w,d) == proof[165:185] != summed(v,d)
    print("different selected field values", different, "of 280")
    print("row 16 in recorded proof      ", proof[165:185].hex())
    print("cube sum with physical order  ", summed(w,d).hex())
    print("cube sum with traceOrder      ", summed(v,d).hex())


if __name__ == "__main__":
    main()
