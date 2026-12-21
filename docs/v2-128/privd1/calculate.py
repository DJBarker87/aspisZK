"""Check the exact no-extra-allowance formula against the PRIV3 calculator."""
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lean436.Pin3.campaign import campaign, g


def bound():
    # Keep the retry sum symbolic in Lean and evaluate it exactly here.
    constant = Fraction(
        5704349895550894055478731396709780615451578668594827587873912595673069166739337899199096937007818596247,
        24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392,
    )
    value = constant + Fraction(491, 2**140) * g
    if value != campaign(8246, 2**20, 2**96, 0, 0):
        raise ValueError("The exact expression disagrees with the campaign formula")
    if not Fraction(620900, 10**45) < value < Fraction(620901, 10**45) < Fraction(1, 2**130):
        raise ValueError("Outside the proved enclosure")
    return value


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(30000)
    value = bound()
    encoded = str(value).encode("ascii")
    if sys.argv[1:] == ["--fraction"]:
        sys.stdout.buffer.write(encoded)
    elif not sys.argv[1:]:
        print("fraction_sha256", sha256(encoded).hexdigest())
        with localcontext() as ctx:
            ctx.prec = 45
            x = Decimal(value.numerator) / Decimal(value.denominator)
            print("rounded_bound", x)
            print("rounded_negative_log2", -x.ln() / Decimal(2).ln())
    else:
        raise SystemExit("Usage: calculate.py [--fraction]")
