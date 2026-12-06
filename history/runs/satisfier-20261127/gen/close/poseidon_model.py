#!/usr/bin/env python3
"""Nat model of the I2 Poseidon row functions (CompilerRowPoseidon*25), used
only to emit intermediate round states for the Lean checker; every emitted
value is re-checked by the Lean kernel. Inputs: Funs.lean (constants) and the
payment columns (JSON, 16 lists of 1024)."""
import re, json, sys
P = 2147483647
def load_consts(funs):
    F = open(funs).read()
    def block(name):
        i = F.index('def aspis_r0_poseidon_copy.' + name)
        j = F.index('\n\n', i)
        return F[i:j]
    def nums(txt):
        return [int(x) for x in re.findall(r'(\d+)#u32', txt)]
    EI = nums(block('EXTERNAL_INITIAL')); EF = nums(block('EXTERNAL_FINAL'))
    IN = nums(block('INTERNAL :')) if 'INTERNAL :' in F else None
    INT = nums(block('INTERNAL :'))
    SH = nums(block('INTERNAL_SHIFTS'))
    assert len(EI) == 64 and len(EF) == 64 and len(INT) == 14 and len(SH) == 15, (len(EI), len(EF), len(INT), len(SH))
    return [EI[16*r:16*r+16] for r in range(4)], [EF[16*r:16*r+16] for r in range(4)], INT, SH
def pow5(x): return ((x*x % P) * (x*x % P) % P * x) % P
def mat4(k, a, b, c, d):
    return [(2*a+3*b+c+d) % P, (a+2*b+3*c+d) % P, (a+b+2*c+3*d) % P, (3*a+b+c+2*d) % P][min(k, 3)]
def extG(s, i): q = 4*(i//4); return mat4(i % 4, s[q], s[q+1], s[q+2], s[q+3])
def extS(s, j): return (extG(s, j)+extG(s, 4+j)+extG(s, 8+j)+extG(s, 12+j)) % P
def extLin(s): return [(extG(s, i)+extS(s, i % 4)) % P for i in range(16)]
def fullRound(s, c): return extLin([pow5((s[j]+c[j]) % P) for j in range(16)])
def intRound(s, c0, sh):
    t = [pow5((s[0]+c0) % P)] + s[1:]
    part = sum(t[1:16]) % P
    full = (part + t[0]) % P
    return [(part + P - t[0]) % P] + [(full + t[i]*2**sh[i-1]) % P for i in range(1, 16)]
def applyRound(s, r, C):
    EI, EF, INT, SH = C
    if r < 4: return fullRound(s, EI[r])
    if r < 18: return intRound(s, INT[r-4], SH)
    return fullRound(s, EF[r-18])
def absIn(pre, ab): return [(pre[j]+ab[j]) % P if j < 8 else pre[j] for j in range(16)]
if __name__ == '__main__':
    C = load_consts(sys.argv[1]); cols = json.load(open(sys.argv[2]))
    row = lambda r: [cols[i][r] for i in range(16)]
    bad = 0
    for n in range(57):
        b = 16*n
        A = extLin(absIn(row(b), row(b+12))); B = fullRound(A, C[0][0]); L = fullRound(B, C[0][1])
        if L != row(b+1): bad += 1; print('lead', n)
        for t in range(1, 11):
            M = applyRound(row(b+t), 2*t, C); N = applyRound(M, 2*t+1, C)
            if N != row(b+t+1): bad += 1; print('pair', n, t)
    print('mismatches', bad)
