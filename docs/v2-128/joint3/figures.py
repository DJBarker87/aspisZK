"""Recompute all combined JOINT3 campaign bounds using exact Python Fractions.

Covers:
  - Unshifted baseline (W = 0), matching REFEREE-JOINT2 verbatim.
  - HISTEXT-shifted baseline (W = W_hist), matching REFEREE-HISTEXT verbatim
    (M = 128 -> 112.470325 work-normalised bits, M = 155 -> 133.577150 bits).
  - Extended metered extraction work (W = W_ext), adding explicit memory writes
    for the dual byte/Merkle tries and readD1M plus explicit publicBytes
    serialisation in replayByteTranscriptM and both sides of Select.matchesM.
  - Fixed-fallback second-preimage rates for Opening.digest (1/p^10 and 2^20/p^10).
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b3model"))
from grid import allowance, c, digest, h, m, model, n, privacy, terms

if not __debug__:
    raise RuntimeError("Enable assertions")


def dec(x):
    with localcontext() as ctx:
        ctx.prec = 30
        return format(Decimal(x.numerator) / Decimal(x.denominator), ".16e")


def work_bits(x, q):
    return c.bits(x / q)


def q_sat(level, u, w, k, include_history=True):
    """Binary search for the largest log2(Q) keeping the linear bound < 1."""
    def total_at(q):
        t = q + u + w
        s, _, work = terms(q, 0)
        d = privacy(q)
        rec = d + sum(work[nm] for nm in ("coupling", "algebra", "birthday", "marked"))
        key = Fraction(2 * (h + 5 * m) * t + 1 + k * h, c.p ** 6)
        wc = lambda v: min(Fraction(1), Fraction(v, 2 ** level))
        five = 2 * wc(t + 4) + 3 * wc(t + 6)
        hist = (wc(t + 52) + wc(t + 6) + wc(t + 3)) if include_history else Fraction(0)
        return d + min(Fraction(1), rec + key + five + hist)

    lo, hi = 90.0, 140.0
    for _ in range(80):
        mid = (lo + hi) / 2.0
        q_mid = int(2 ** mid)
        if total_at(q_mid) < 1:
            lo = mid
        else:
            hi = mid
    return f"{lo:.6f}"


def figures():
    q, k = 2 ** 96, 2 ** 40
    u = allowance("front", k)
    assert n == h == m == 2 ** 20 and u == 68172904398848
    t0 = q + u
    s, _, work = terms(q, 0)
    assert s == q + 1124 * n and h + 5 * m <= t0
    d = privacy(q)
    names = ("coupling", "algebra", "birthday", "marked")
    recovery = d + sum(work[nm] for nm in names)
    key0 = Fraction(2 * (h + 5 * m) * t0 + 1 + k * h, c.p ** 6)

    # Exact extraction work quantities
    batch_hist = 5912 * s + 99014419355 * k
    w_hist = batch_hist + k * (6112 * n + 2)
    assert batch_hist == 468396896893198269258311244185600
    assert w_hist == 468396896900244925496667316158464

    # Extended extraction work metering memory writes + publicBytes serialisation
    # - indexByteTraceM: 5912 + (2854 trieStep writes + 3 root/len writes = 2857) = 8769 / entry
    # - readD1M: 99014419355 + 6111 (1 publicBytes: 2037 read + 2037 shift/mask + 2037 write)
    #            + (26575309769 trieStep + 16391446244 fieldOps + 1 slot write = 42966756014)
    # - selectExt: 6112 (compareCost) + 2 * 6111 (both publicBytes calls) = 18334 / request, + 3 / offer
    entry_ext = 5912 + 2857
    per_acc_pub = 6111
    per_acc_write = 26575309769 + 16391446244 + 1
    per_acc_ext = 99014419355 + per_acc_pub + per_acc_write
    sel_req_ext = 6112 + 2 * 6111
    w_ext = entry_ext * s + per_acc_ext * k + k * (sel_req_ext * n + 3)
    assert entry_ext == 8769
    assert per_acc_ext == 141981181480
    assert sel_req_ext == 18334
    assert w_ext == 694751757264831599199516970975232

    def row(name, x, wb="", qs=""):
        return f"{name}\t{dec(x)}\t{c.bits(x)}\t{wb}\t{qs}\t{digest(x)}"

    yield "term\tvalue\tnegative_log2\twork_normalised_bits\tlog2_qsat\thex_ratio_sha256"
    for nm in names:
        yield row(nm, work[nm])
    yield row("privacy_D", d)
    yield row("recovery", recovery)
    yield row("key_unshifted", key0)

    # Second-preimage rates for fixed-fallback Opening.digest (codomain p^10)
    sp_single = Fraction(1, c.p ** 10)
    sp_union = Fraction(n, c.p ** 10)
    yield row("default_open_single_key", sp_single)
    yield row("default_open_union_n", sp_union)

    # Joint collision rate for (owner, nf) across n keys
    jc = Fraction(n * (n - 1) // 2, c.p ** 20)
    yield row("joint_col_ideal", jc)

    # Extraction work sizes (stored as ratio w / 1 for exact SHA-256 check)
    yield row("W_hist", Fraction(w_hist, 1))
    yield row("W_ext", Fraction(w_ext, 1))

    # Regimes: unshifted, W_hist, W_ext
    for tag, w, inc_hist in (("unshifted", 0, False), ("hist", w_hist, True), ("ext", w_ext, True)):
        t = t0 + w
        assert t + 52 < 2 ** 128
        key = Fraction(2 * (h + 5 * m) * t + 1 + k * h, c.p ** 6)
        yield row(f"{tag}_key", key)
        for level in (128, 155):
            wc = lambda v: min(Fraction(1), Fraction(v, 2 ** level))
            five = 2 * wc(t + 4) + 3 * wc(t + 6)
            hist = (wc(t + 52) + wc(t + 6) + wc(t + 3)) if inc_hist else Fraction(0)
            total = d + min(Fraction(1), recovery + key + five + hist)
            yield row(f"{tag}_five_{level}", five)
            if inc_hist:
                yield row(f"{tag}_hist_{level}", hist)
            yield row(f"{tag}_joint_{level}", total, work_bits(total, q))

        # p^5 linear curve
        wp5 = lambda v: min(Fraction(1), Fraction(v, c.p ** 5))
        five_p5 = 2 * wp5(t + 4) + 3 * wp5(t + 6)
        hist_p5 = (wp5(t + 52) + wp5(t + 6) + wp5(t + 3)) if inc_hist else Fraction(0)
        tot_p5 = d + min(Fraction(1), recovery + key + five_p5 + hist_p5)
        yield row(f"{tag}_joint_p5", tot_p5, work_bits(tot_p5, q))

        # Ideal curve (crBound / saltCRBound on 5 searches, crBound on node, saltCRBound on pair/zero)
        cr4 = model.cr_bound(t + 4)
        s6 = model.salt_cr_bound(t + 6)
        ideal5 = 2 * cr4 + 3 * s6
        ideal_h = (model.cr_bound(t + 52) + model.salt_cr_bound(t + 6) + model.salt_cr_bound(t + 3)) if inc_hist else Fraction(0)
        tot_ideal = d + min(Fraction(1), recovery + key + ideal5 + ideal_h)
        yield row(f"{tag}_joint_ideal", tot_ideal, work_bits(tot_ideal, q))

    # Exact assertions matching REFEREE-JOINT2 and REFEREE-HISTEXT
    t_hist = t0 + w_hist
    wc128 = lambda v: min(Fraction(1), Fraction(v, 2 ** 128))
    wc155 = lambda v: min(Fraction(1), Fraction(v, 2 ** 155))
    key_hist = Fraction(2 * (h + 5 * m) * t_hist + 1 + k * h, c.p ** 6)
    lh128 = d + min(Fraction(1), recovery + key_hist + 2 * wc128(t_hist + 4) + 3 * wc128(t_hist + 6) + wc128(t_hist + 52) + wc128(t_hist + 6) + wc128(t_hist + 3))
    lh155 = d + min(Fraction(1), recovery + key_hist + 2 * wc155(t_hist + 4) + 3 * wc155(t_hist + 6) + wc155(t_hist + 52) + wc155(t_hist + 6) + wc155(t_hist + 3))
    assert work_bits(lh128, q).startswith("112.470324")
    assert work_bits(lh155, q).startswith("133.577150")
    assert lh128 > Fraction(11013825, 10 ** 12)
    assert lh128 < Fraction(11013826, 10 ** 12)
    assert lh155 < Fraction(48769757, 10 ** 19)

    t_ext = t0 + w_ext
    key_ext = Fraction(2 * (h + 5 * m) * t_ext + 1 + k * h, c.p ** 6)
    le128 = d + min(Fraction(1), recovery + key_ext + 2 * wc128(t_ext + 4) + 3 * wc128(t_ext + 6) + wc128(t_ext + 52) + wc128(t_ext + 6) + wc128(t_ext + 3))
    le155 = d + min(Fraction(1), recovery + key_ext + 2 * wc155(t_ext + 4) + 3 * wc155(t_ext + 6) + wc155(t_ext + 52) + wc155(t_ext + 6) + wc155(t_ext + 3))
    assert work_bits(le128, q).startswith("111.901638")
    assert work_bits(le155, q).startswith("133.565460")
    assert le128 > Fraction(16335402, 10 ** 12)
    assert le128 < Fraction(16335403, 10 ** 12)
    assert le155 < Fraction(49166535, 10 ** 19)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    out = "\n".join(figures()) + "\n"
    if parser.parse_args().check and (HERE / "figures.tsv").read_text() != out:
        raise SystemExit("JOINT3 figures differ")
    print(out, end="")
