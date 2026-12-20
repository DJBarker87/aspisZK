"""Check Linked on every request in the pinned withdrawal model replay."""
from pathlib import Path
from collections import Counter
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "refine/rev"))
import check_fixture as model


def classify(pub, x, key, prior):
    domain = b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2"
    tag = b"v2-f5h-a2t-gaff-b21-q21"
    header = domain + tag + b"\x00" + len(pub).to_bytes(4, "little")
    if key == header + pub + x[16:48]:
        return "initial"
    if ((len(key) == 546 and key[:2] == b"\x10q")
            or (len(key) == 194 and key[:2] in (b"\x10\xf1", b"\x10r"))):
        return "leaf"
    if len(key) == 66 and key[:2] == b"R\x02":
        return "branch"
    start = 34 if len(key) == 66 else 0
    if len(key) == len(header) + 2037 + 32 or key[start:start+32] not in prior:
        raise ValueError("No recorded parent")
    return "reseed" if start else "child"


def check():
    data = (model.HERE / "withdrawal.bin").read_bytes()
    pub, claims, x = data[:2037], data[2037:2117], data[2117:]
    assert model.digest(data).hex() == "c92ddb71f19aae1c2b77479ff98cda0cf9e5b8687f9324b9ab4ed1a480f10354"
    assert model.digest(x).hex() == "f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923"
    keys, body, draw, queries = model.transcript(pub, x, claims)
    hints = model.openings(x, queries, keys)
    model.semantic(pub, body, draw, model.algebra(claims, x, body, draw, queries, hints))
    digest = model.digest(b"".join(key.hex().encode() + b"\n" for key in keys)).hex()
    assert digest == "b780a12c8619b831d1823ab155645c0e69052359821d4914116a9d6ab98fd314"
    prior, counts = set(), Counter()
    for key in keys:
        counts[classify(pub, x, key, prior)] += 1
        prior.add(model.digest(key))
    assert len(prior) == len(set(keys)) == len(keys) == 1254
    print(digest, dict(counts))
    print("Uniform byte oracle, fixed requests, log2 probability =", -256*len(set(keys)))


if __name__ == "__main__":
    check()
