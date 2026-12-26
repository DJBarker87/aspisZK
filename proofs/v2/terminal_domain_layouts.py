"""Check generated domain tables, offsets, and multiproof capacities without building Rust."""
from ast import literal_eval
import hashlib, os, re, subprocess, sys
from pathlib import Path
from random import Random
from math import comb
from fractions import Fraction
from terminal_domain_screen import stage
here=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
dest.mkdir()
rng=Random(1300000)
p=(1<<31)-1
def mul(z,w):
    return ((z[0]*w[0]-z[1]*w[1])%p,(z[0]*w[1]+z[1]*w[0])%p)
def point(n):
    z=(1,0)
    for bit in bin(n)[2:]:
        z=mul(z,z)
        if bit=='1':z=mul(z,(2,1268011823))
    return z
assert point(1<<30)==(p-1,0)
def siblings(indices,arities):
    nodes=set(indices)
    total=0
    for a in arities:
        parents={x//a for x in nodes}
        total+=len(parents)*a-len(nodes)
        nodes=parents
    assert nodes=={0}
    return total
def read_const(src,pattern):
    return literal_eval(re.search(pattern,src)[1])
print('queries,depth,slots,folded,proof_bytes,base_word_bytes,lanes_sha256')
for q,plan in [(19,'33333322'),(18,'33333332'),(17,'33333333')]:
    d=sum(map(int,plan))
    N=1<<d
    out=dest/str(q)
    subprocess.run([sys.executable,'-B',here/'terminal_domain_prepare.py',out],
        env=dict(os.environ,COUNT=str(q),PLAN=plan),stdout=subprocess.DEVNULL,check=True)
    root=out/'work/crates/aspis-r1-cost-probe/src'
    fast=(root/'fast_domain.rs').read_text()
    A,B=[read_const(fast,'const TABLE_'+k+r': .*?=(.*);') for k in ['A','B']]
    assert len(A)*len(B)==N
    assert f'index & {len(A)-1}' in fast and f'index >> {d//2}u32' in fast
    # Check both factors exhaustively against independent left-to-right powering.
    for table,step in [(A,1),(B,len(A))]:
        for i,z in enumerate(table):
            rev=int(bin(i*step)[2:].zfill(d)[::-1],2)
            assert z==point(((1 if step==1 else 0)+4*rev)<<(28-d))
    t=(root/'transcript.rs').read_text()
    assert f'QUERY_BOUND: u32 = 1 << {d};' in t and f'QUERY_COUNT: usize = {q};' in t
    lanes=(out/'work/domain/terminal_domain_lanes.py.rs').read_text()
    a,b,c=read_const(lanes,r'pub const SLOT_NODES: .*?= (\[.*?\]);')
    assert a==b
    arities=[1<<int(bit) for bit in plan]
    assert str(arities)+'[depth]' in (root/'multiproof.rs').read_text()
    assert str(list(map(int,plan)))+'[level]' in lanes
    # Spread leaves across distinct parents until all remaining parents are occupied.
    for depth,cap in [(d,a),(d-2,c)]:
        M=1<<depth
        spread=[int(bin(i)[2:].zfill(depth)[::-1],2) for i in range(q)]
        assert siblings(spread,arities)==cap
        for n in range(1,q+1):
            assert siblings(spread[:n],arities)<=cap
        for _ in range(256):
            queries=rng.sample(range(N),q)
            assert siblings([x>>(d-depth) for x in queries],arities)<=cap
    size=10055+832*q+32*(a+b+c)+384+20*q
    assert f'PROOF_BYTES == {size}' in lanes
    assert 'let mut acc' in lanes and 'fn line_sums' in lanes
    t0,_=stage(4*N,1024,1024,5)
    t1,_=stage(N,255,256,5)
    bad=max((t0+3)//4,t1)-1
    assert 2*Fraction(comb(bad,q),comb(N,q))<Fraction(1,2**128)
    print(q,d,a,c,size,4*N*4,hashlib.sha256(lanes.encode()).hexdigest(),sep=',')
