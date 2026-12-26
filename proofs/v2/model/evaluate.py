"""Exact rational evaluation of V2Model.modelBound and its components.

Reuses campaign/evaluate.py and redirect2/evaluate.py directly so every constant is
derived from the refereed Lean definitions with zero hand-entered approximations.
Only the printed base-2 logarithms are rounded (80-digit Decimal precision).
"""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
import io
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "campaign"))
import evaluate as campaign  # noqa: E402

p = campaign.p
n_default = campaign.n  # 2^20


def owner_bound(t: int, h: int, m: int) -> F:
    one = F(1)
    if t >= p**10 or h + 2 * m > t:
        return one
    b = F(p**14, p**24 - t)
    return min(
        one,
        t * (F(h, p**10 - t) + F(h + m, p**14 - t) + F(2 * m, p**24 - t - h - 2 * m) + (h + m) * b),
    )


def cr_bound(t: int) -> F:
    one = F(1)
    if t >= p**10:
        return one
    b = F(p**14, p**24 - t)
    pairs = t * (t - 1) // 2
    return min(one, (2 * pairs + t) * b)


def salt_cr_bound(t: int) -> F:
    one = F(1)
    if t >= p**10:
        return one
    b = F(p**14, p**24 - t)
    pairs = t * (t - 1) // 2
    return min(one, (9 * pairs + 2 * t) * b)


def rows(exact: bool):
    with (here.parent / "redirect2/grid.csv").open() as f:
        r2_rows = list(csv.DictReader(f))
    assert len(r2_rows) == 9
    for base, r2 in zip(campaign.rows(False), r2_rows, strict=True):
        lq, lk = base["logQ"], base["logk"]
        Q, k, n, h, m, U = 2**lq, 2**lk, n_default, n_default, n_default, 3840 * 2**lq
        assert (lq, lk) == (int(r2["logQ"]), int(r2["logk"]))
        t = U + 5912 * (Q + 1124 * n) + 99014419355 * k
        assert t == base["t"] == int(r2["t"])
        parts = campaign.terms(Q, k, U, h)
        privacy = parts["privacy"]
        coupling = parts["coupling"]
        stark = parts["stark"]
        birthday = parts["birthday"]
        A = privacy + coupling + stark + birthday
        owner = owner_bound(t, h, m)
        nf_cr = cr_bound(t)
        salt_cr = salt_cr_bound(t)
        poseidon_sum = owner + nf_cr + salt_cr
        raw = A + poseidon_sum
        capped = min(F(1), raw)
        per_hash = capped / Q
        # Cross-check exact SHA-256 digest of A against redirect2/grid.csv
        a_ratio = f"{A.numerator:x}/{A.denominator:x}"
        assert sha256(a_ratio.encode()).hexdigest() == r2["A_sha256"]

        row = dict(logQ=lq, logk=lk, n=n, h=h, m=m, U=U, t=t)
        for name, val in dict(
            privacy=privacy,
            coupling=coupling,
            stark=stark,
            birthday=birthday,
            overhead=A,
            owner=owner,
            nf_cr=nf_cr,
            salt_cr=salt_cr,
            poseidon_sum=poseidon_sum,
            model_raw=raw,
            model_capped=capped,
            per_hash=per_hash,
        ).items():
            ratio = f"{val.numerator:x}/{val.denominator:x}"
            row[name + "_bits"] = campaign.bits(val)
            if name in ("overhead", "salt_cr", "model_raw", "model_capped"):
                row[name + "_sha256"] = sha256(ratio.encode()).hexdigest()
            if exact:
                row[name + "_hex_ratio"] = ratio
        yield row


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--exact", action="store_true")
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    args = parser.parse_args()

    assert salt_cr_bound(p**10) == F(1)
    assert owner_bound(p**10, n_default, n_default) == F(1)
    data = list(rows(args.exact))
    buf = io.StringIO()
    writer = csv.DictWriter(buf, list(data[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(data)
    grid_path = here / "grid.csv"
    if args.check:
        if buf.getvalue() != grid_path.read_text():
            raise SystemExit("Model grid mismatch")
        print("Verified nine exact V2Model.modelBound rows against redirect2/campaign digests")
    elif args.write:
        grid_path.write_text(buf.getvalue())
        print(f"Wrote {grid_path} ({len(data)} rows)")
    else:
        print(buf.getvalue(), end="")
