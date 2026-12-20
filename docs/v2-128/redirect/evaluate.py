"""Compare the two extraction costs and the unconditional redirect cap."""
import argparse
import csv
import io
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
previous = here.parent / "campaign"
sys.path.insert(0, str(previous))
import evaluate as original  # noqa: E402


def rows(exact):
    for row in csv.DictReader((previous / "grid.csv").open()):
        lq, lk = int(row["logQ"]), int(row["logk"])
        Q, k = 2**lq, 2**lk
        s = Q + 1124 * original.n
        d = original.terms(Q, k, int(row["U"]), int(row["h"]))
        A = sum(d[j] for j in ("stark", "birthday", "privacy", "coupling"))
        assert original.bits(A) == row["extraction_bits"]
        assert int(row["s"]) == s and 1369*k <= Q
        extra = F(s*s, original.M)
        p16 = A + extra
        full = min(F(1), A + 1)
        assert full == 1 and (A >= 1) == (p16 >= 1) == (lq == 128)
        out = dict(logQ=lq, logk=lk, n=original.n, s=s)
        for name, x in dict(A=A, extra=extra, p16=p16, extraction=min(F(1), A),
                            hit_cap=F(1), full=full, normalised=full/Q).items():
            ratio = f"{x.numerator:x}/{x.denominator:x}"
            out[name + "_bits"] = original.bits(x)
            if exact:
                out[name + "_hex_ratio"] = ratio
            if name in ("A", "p16"):
                out[name + "_sha256"] = sha256(ratio.encode()).hexdigest()
        yield out


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--exact", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if original.render(False) != (previous / "grid.csv").read_text():
        raise SystemExit("Campaign grid mismatch")
    records = list(rows(args.exact))
    assert len(records) == 9
    buf = io.StringIO()
    csvout = csv.DictWriter(buf, list(records[0]), lineterminator="\n")
    csvout.writeheader()
    csvout.writerows(records)
    if args.check:
        if buf.getvalue() != (here / "grid.csv").read_text():
            raise SystemExit("Redirect grid mismatch")
        print("Verified all nine rows of both grids")
    else:
        print(buf.getvalue(), end="")
