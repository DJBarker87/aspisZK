"""Compute the six frames from the two claims, the coins and the final vector."""
from functools import reduce
from hashlib import sha256
from pathlib import Path
import re
import sys

import recording  # Make the pinned PROVER8 helpers available.
from log import fixture, rd

if not __debug__:
    raise RuntimeError("assertions are required")


def powers(mul, one, x, n):
    out = [one]
    for _ in range(n-1):
        out.append(mul(out[-1], x))
    return out


def multilinear(x):
    values = [rd.F1]
    for t in x:
        values = [rd.f_mul(a,b) for a in values for b in (rd.f_sub(rd.F1,t),t)]
    return values


def circle(t):
    square = rd.f_mul(t,t)
    inv = rd.f_inv(rd.f_add(rd.F1,square))
    x = rd.f_mul(rd.f_sub(rd.F1,square),inv)
    y = rd.f_mul(rd.f_add(t,t),inv)
    values = [rd.F1,y]
    for _ in range(9):
        values += [rd.f_mul(x,a) for a in values]
        z = rd.f_mul(x,x)
        x = rd.f_sub(rd.f_add(z,z),rd.F1)
    return values


def weights(src, c):
    def array(name):
        body = src.split("def f5w24_weights.S2_INACTIVE_"+name+" :",1)[1].split("]",1)[0]
        return [int(v) for v in re.findall(r"(\d+)#u(?:8|16)\b",body)]

    masks, groups = array("MASKS"), array("GROUPS")
    assert len(masks)==12 and len(groups)==64
    x = c["masked"]
    succ = x.copy()
    carry = rd.F1
    for i in reversed(range(10)):
        prod = rd.f_mul(x[i], carry)
        succ[i] = rd.f_sub(rd.f_add(x[i],carry),rd.f_add(prod,prod))
        carry = prod
    flip = [rd.f_sub(rd.F1,t) if i in (6,7) else t for i,t in enumerate(x)]
    points = list(map(multilinear,(x,succ,flip)))
    circles = list(map(circle,c["ood"]))
    masks_x = [powers(rd.f_mul,rd.F1,t,28) for t in x]
    for j in range(1024):
        row = j%4*64 + (j//4)%4*256 + (j//16)%4*16 + (j//64)%4 + j//256*4
        z = rd.F0
        if j%16<14 and (64<=j<320 or j>=960):
            coord = (j-64)//32 if j<320 else 8+(j-960)//32
            z = masks_x[coord][j%16+14*(j//16%2)]
        inactive = rd.f_of_m((masks[groups[j//16]] >> (j%16)) & 1)
        yield rd.f_eval([inactive,*(p[row] for p in points),z,*(a[j] for a in circles)],c["kappa"])


def initial(src, f):
    c = f["coins"]
    a,b = [powers(rd.g_mul, rd.G1, c[k], 4) for k in ("fold0","fold1")]
    coeff = [rd.g_mul(a[-(s%4)],b[-(s//4)]) for s in range(16)]
    raw = list(weights(src,c))
    query = [rd.F0]*64
    for q,power in zip(f["ord"], powers(rd.f_mul,rd.F1,c["residual"],21),strict=True):
        x,_ = rd.factored_pt(q//4*4)
        for _ in range(3):
            x = rd.dbl_m(x)
        basis = [1]
        for _ in range(6):
            basis += [x*y%rd.P for y in basis]
            x = rd.dbl_m(x)
        query = [rd.f_add(u,rd.f_mul(power,rd.f_of_m(y))) for u,y in zip(query,basis,strict=True)]
    for j in range(64):
        total = reduce(rd.g_add,(rd.g_mul_f(raw[16*j+s],coeff[s]) for s in range(16)))
        yield rd.g_add(rd.g_div_m(total,16),rd.g_of_f(rd.f_mul(c["finalBatch"],query[j])))


def check(path):
    src = path.read_bytes()
    assert sha256(src).hexdigest()=="16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267"
    f = fixture()
    answers = {q["key"]: q["digest"] for q in f["trans_qs"]}
    state = f["trans_qs"][f["row_adv_idx"][35][-1]]["digest"]
    def draw(i,msg):
        nonlocal state
        key = state + bytes((0,160+i)) + (80).to_bytes(4,"little") + msg
        absorbed = answers[key]
        state = answers[absorbed+b"\x02"]
        return rd.reduce_f5(answers[absorbed+b"\x01"])
    claims = rd.encode_g10(f["second_out"])+rd.encode_g10(f["ordered_query_claim"])
    assert draw(49,claims)==f["coins"]["finalBatch"]
    v,u = f["final_vec"],list(initial(src.decode(),f))
    out = bytearray()
    for i in range(6):
        def pairs(xs):
            return list(zip(xs[::2],xs[1::2],strict=True))
        def diffs(xs):
            return [rd.g_sub(b,a) for a,b in pairs(xs)]
        def dot(xs,ys):
            return reduce(rd.g_add,map(rd.g_mul,xs,ys))
        assert dot(v,u)==f["final_steps"][i]
        msg = rd.encode_g10(dot(v[::2],u[::2])) + rd.encode_g10(dot(diffs(v),diffs(u)))
        r = draw(50+i,msg)
        assert r==f["coins"]["finalRounds"][i]
        out.extend(msg)
        def fold(xs):
            return [rd.g_add(a,rd.g_mul_f(r,d)) for a,d in zip(xs[::2],diffs(xs),strict=True)]
        v,u = fold(v),fold(u)
    assert len(v)==len(u)==1 and rd.g_mul(v[0],u[0])==f["final_steps"][6]
    assert state==f["final_state"]
    assert out==f["proof_bytes"][64472:64952]
    print("Six certificate frames",len(out),sha256(out).hexdigest())


if __name__ == "__main__":
    check(Path(sys.argv[1]))
