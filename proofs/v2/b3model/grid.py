"""Recompose the B3 campaign and FRONT estimates with exact fractions."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model4"))
from work_grid import c, digest, model, pin3, terms

if not __debug__:
    raise RuntimeError("Enable assertions")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)

n = h = m = 2**20
U, N, f = c.M, c.N, c.p**5
assert (U,N,c.n,c.geom) == (2**256,2**21,n,pin3.g)
draws = 21345 + 4*(811-809) + 8246
internal = 8*(9*N-3+2*(draws+3072)+245+64)
assert (draws,internal) == (29599,151520128)


def privacy(r):
    loss = 8*(F(3,U)+F(draws,2**496)) + 24576*F(U % f,U)**2
    secret = n*(internal**2 + 200*(1+r+2**28*n))
    pairs = (n*internal)**2 + (126+491*c.geom)*n*r
    cross = 24*n*((5*N//2)*r*r + (N-1)*r + N*r*n*internal)
    result = n*loss + (secret + pairs)/U + F(cross,U**2)
    assert result == pin3.campaign(draws-21345,n,r,0,0)
    return result


def allowance(name,k):
    setup = 3*8*n + h + (6*n if name == "campaign" else 10*n+14*n)
    t = 3*n
    return 2972*n + setup + 57*k + 2*(t+k) + 3*(k+t)


def rows(name,k,q):
    u = allowance(name,k)
    t = q+u
    d = h+5*m
    assert d <= t and t+6 < 2**128
    s,_,work = terms(q,0)
    assert s == q+1124*n
    ops = 5912*s + 99014419355*k
    priv = privacy(q)
    a = priv + sum(work[j] for j in ("coupling","algebra","birthday","marked"))
    assert a == work["error"] + priv - work["privacy"] and priv > work["privacy"]
    key = F(2*d*t+1+k*h,c.p**6)
    nf, salt = model.cr_bound(t+4), model.salt_cr_bound(t+6)
    base = F(t+6,2**128)
    for scenario, binding in (("B=S",salt),("B128^2",base**2),("B128",base)):
        direct = a+key+nf+salt
        routed = direct+binding
        joint = routed+nf+binding
        assert joint == a+key+2*nf+salt+2*binding
        if q == 2**96 and k == 2**40:
            assert ops == 468396896893198269258311244185600
            assert F(1,2**67) < key < F(1,2**66)
            assert a < F(659000012,10**9*2**37)
            assert nf < F(1,2**117) and salt < F(1,2**115)
            if scenario != "B128":
                cap = 659000014 if scenario == "B=S" else 659000050
                assert joint < F(cap,10**9*2**37) and (joint/q)**5 < F(1,2**668)
        if q == 2**128-u-7:
            assert a >= 1
        def bits(x):
            return c.bits(x) if x < 1 else "saturated"
        def normal(x):
            if not q:
                return "undefined"
            return c.bits(x/q) if x < 1 else "saturated"
        yield [name,k,q,u,s,ops,scenario,*map(bits,(priv,a,key,nf,salt,binding,direct,routed)),
               normal(routed),bits(joint),normal(joint),digest(routed),digest(joint)]


def render():
    buf = StringIO()
    out = csv.writer(buf,lineterminator="\n")
    out.writerow("setup k Q u s extractor_ops scenario D_bits A_bits K_bits N_bits S_bits B_bits "
                 "redirect_bits routed_bits routed_normalised joint_bits joint_normalised "
                 "routed_uncapped_sha256 joint_uncapped_sha256".split())
    for name,k,u in (("campaign",2**40,68172885524480),
                     ("front",n,3248488448),("front",2**40,68172904398848)):
        assert allowance(name,k) == u
        for q in (0,1,2**64,2**96,2**101,2**102,2**120,2**127,2**128-u-7):
            out.writerows(rows(name,k,q))
    return buf.getvalue().encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check",action="store_true")
    mode.add_argument("--write",action="store_true")
    args = parser.parse_args()
    for extra in (0,n):
        x = privacy(2**96+1369*extra+2**28*extra)
        assert F(620900,10**45) < x < F(620901,10**45)
        checksum = sha256(str(x).encode()).hexdigest()
        if extra:
            assert checksum == "2565c0d7beb70a5c69733cefd507388011a7a61fe8c5abe076eece83c4486c55"
        print("privacy",extra,c.bits(x),checksum)
    path = HERE / "grid.csv"
    data = render()
    if args.write:
        path.write_bytes(data)
    if data != path.read_bytes():
        raise SystemExit("B3 grid differs")
    print(len(data.splitlines())-1,"rows",sha256(data).hexdigest())
