"""Check the actual split tables, four numerical ranks and the viewer's predictions."""
import ast
import inspect
import re
from pathlib import Path
from math import comb, log2
from fractions import Fraction as R
from struct import pack, unpack_from

from overlay import schedule, once
from pin5 import zk128_pin5 as rank
from detect.view import derive, observe, encode, sponge, DEPOSIT, owner, AUTH, output, CHANGE, NF


def table(path, name):
    return ast.literal_eval(re.search(r"const "+name+r": .*? = (\[.*?\]);", path.read_text(), re.S)[1])


def ranks():
    sc = schedule()
    root = Path("client/crates")
    pool = root/"aspis-statement/src/pool_v1"
    copy = pool/"f5w24_copy.rs"
    weights = root/"aspis-r1-cost-probe/src/f5w24_weights.rs"
    rank.ACTIVE = table(copy, "ACTIVE_ROW_MASKS_24")
    assert rank.ACTIVE == sc["active_masks"]
    assert rank.B63 == table(pool/"f5w24_trace.rs", "B63_FREE")
    rank.I = [1 - (rank.ACTIVE[rank.row(j)//16] >> (rank.row(j)%16) & 1) for j in rank.J]
    rank.H = [j for j in rank.J if rank.I[j]]
    masks = table(weights, "S2_INACTIVE_MASKS")
    groups = table(weights, "S2_INACTIVE_GROUPS")
    assert [masks[groups[j//16]] >> (j%16) & 1 for j in rank.J] == rank.I
    assert len(rank.H)==809 and all(rank.I[j] for j in rank.J if rank.selected(j))
    assert rank.row(next(j for j in rank.S if rank.I[j])) == 960
    assert sum(rank.free(r,c) for r in range(1023) for c in range(27)) == 8246
    endpoints = re.findall(r"[pc]_row: (\d+), [pc]_slot: \d+, [pc]_pat: (\d+)",copy.read_text())
    assert len(endpoints)==278
    patterns = [(0,24),(0,10),(1,10),(10,10),(10,4),(0,6)]+[(i,1) for i in (0,1,2,6,10,22)]
    for r,pat in endpoints:
        start,size = patterns[int(pat)]
        assert all(not rank.free(int(r), c) for c in range(start,start+size))
    # Reuse only the matrix formulae and optimised eliminator, with new columns.
    rank.PINS = {k:(n,0,"TBD") for k,n in zip(("trace","helper","D","mask"),(119,209,319,91))}
    src = once(inspect.getsource(rank.minors), "        real = list(",
               '        check("mask", indiv, S)\n        real = list(')
    ns = vars(rank).copy()
    exec(src, ns)
    ns["minors"]()
    assert [20+sum(link[1] in (0,k) for link in sc["links"]) for k in (1,2)]==[118,112]


def predictions():
    # All-zero test account and scope. Use only the exported pair to predict spends.
    sk, fvk = derive(bytes(32), bytes(64))
    positions = [(0,0,0),(0,0,1),(1,2,0),(2,3,0)]
    paths = sorted(Path("cache").glob("*.input"))
    assert len(paths)==8
    for path, (i,lane,index) in zip(paths,positions*2):
        data = path.read_bytes()
        salt = sponge(DEPOSIT,[lane,index])[:10]
        label = b":deposit" + pack("<I",i)
        addr, nf = observe(fvk,label,salt)
        assert data[8+124:8+164] == encode(nf)
        def row(r, start=0):
            return [unpack_from("<I",data,2037+4*(1024*c+r))[0] for c in range(start,start+10)]
        assert row(11)==addr==row(28)
        assert row(60)==sk and row(59)==fvk[0]==row(0,10)
        assert row(12)==row(412)
        assert owner(sponge(AUTH,row(12))[:10],row(12)) != addr
        assert observe(fvk,b":issue"+pack("<I",i),salt)[0] != addr
        assert observe(derive(bytes(32),bytes(63)+b"1")[1],label,salt) != (addr,nf)
        state = sponge(NF,row(12)+salt)
        chg = output(state,CHANGE)
        assert chg == row(492,10)[:4] + row(508)[:6]
        assert observe(fvk,b":change"+encode(chg),chg)[1] != nf
    print("8 signed inputs matched from viewing material")


def arithmetic():
    p, u = 2**31-1, 2**256
    a = R((u+p**5-1)//p**5,u)
    copy = 469*((118*24+279+235)*a)**2
    assert copy < 469*(3724*a)**2
    # COUPLING12 envelope, retaining the larger B3 draw and call allowances.
    n, N, m = 2**20, 2**21, 151520128
    r = 2**96+1369*n+2**28*n
    G = sum(R(897443,10**7)**i for i in range(8))
    L = 8*(R(3,u)+R(29599,2**496))+24576*R(u%p**5,u)**2
    B = R(n*(m*m+200*(1+r+2**28*n)),u) + n*L + ((n*m)**2+(126+491*G)*n*r)/u
    B += R(24*n*r*(3*N*r//2+N-1+N*n*m+N*r),u*u)
    assert B < R(620901,10**45)
    W = 2**96
    t = W+2**40
    tree = 2*(R(t,u)+R(1,2**192)+R(comb(t+2,2),u))
    print("copy list bits", -log2(copy), "conditional privacy bits", -log2(B+R(1,2**211)),
          "two HKDF hops log2(W/loss)",log2(W/tree))


if __name__ == "__main__":
    arithmetic()
    predictions()
    ranks()
