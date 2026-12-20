"""Check the focused forward refinement receipts without running Lean."""

from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROOF = HERE / "SPL-withdrawal-fee37.bin"
DIGEST = "9de68aead78387d9b37ec697763b181c0c0b497f8272598db0fcaf82776ae49e"
CORE = {"propext", "Classical.choice", "Quot.sound"}
HOST = {"solana_hash.Hash", "solana_hash.Hash.to_bytes", "solana_sha256_hasher.hashv"}
ALLOC = {"alloc.collections.TryReserveError", "alloc.vec.Vec.try_reserve_exact"}


def rows(filename):
    with (HERE / filename).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check():
    if PROOF.stat().st_size != 65372 or sha256(PROOF.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("wrong withdrawal fixture")
    files = {f"fwd8/{p.name}": p for p in HERE.glob("*.lean")}
    runs = rows("runs.tsv")
    if Counter(r["target"] for r in runs) != Counter(files.keys()):
        raise ValueError("expected exactly one receipt per Lean source")
    expected = Counter()
    for row in runs:
        target = row["target"]
        source = files[target].read_bytes()
        if sha256(source).hexdigest() != row["source_sha256"]:
            raise ValueError(f"{target} differs from its compiled source")
        if row["exit"] != "0" or row["swaps"] != "0":
            raise ValueError(f"{target} failed or swapped")
        if not re.fullmatch(r"[a-f0-9]{40}", row["source_revision"]):
            raise ValueError(f"{target} lacks a revision")
        for decl in re.findall(r"^#print axioms (\S+)", source.decode(), re.M):
            expected[target, decl if "." in decl else "V2.Refine.Fwd8." + decl] += 1
    audit = rows("axioms.tsv")
    if Counter((r["target"], r["declaration"]) for r in audit) != expected:
        raise ValueError("axiom audit differs from the requested declarations")
    for row in audit:
        allowed = CORE | HOST | ALLOC
        if row["target"] == "fwd8/Oracle8.lean":
            allowed = CORE | ALLOC
        if row["target"] in {"fwd8/OrderedScaled.lean", "fwd8/Fixture8.lean",
                             "fwd8/RealOrder8.lean", "fwd8/StrictFormat.lean",
                             "fwd8/TraceFromClean.lean"}:
            allowed = CORE
        extra = set(row["axioms"].split(",")) - allowed
        if extra:
            raise ValueError(f"{row['declaration']} has unexpected axioms {extra}")
    print(f"Matched {len(files)} sources, {len(audit)} axiom reports and {PROOF.name}")


if __name__ == "__main__":
    check()
