"""Larger evaluation domain on a scratch copy of the mixed tree."""
from pathlib import Path
import re, os
import terminal_fused as fused
root=fused.p.parent
q=int(os.getenv("COUNT","19"))
plan=os.getenv("PLAN","33333322")
bits=list(map(int,plan))
d=sum(bits)
assert 17<=q<=22 and 20<=d<=24 and len(bits)==8 and set(bits)<={1,2,3}
def cap(depth,n):
    h=0
    slots=1-n
    for b in bits:
        h+=b
        slots+=((1<<b)-1)*min(n,1<<max(0,depth-h))
    return slots
a,c=[max(cap(depth,n) for n in range(1,q+1)) for depth in [d,d-2]]
size=10055+832*q+32*(2*a+c)
if (d,q) not in {(22,19),(23,18),(24,17)}:
    raise ValueError('Use one of the three screened domain/count pairs')
print('depth',d,'queries',q,'slots',a,c,'packed',size+384+20*q)
def orig(p):
    backup=Path('clean')/('domain_'+p.name)
    if not backup.exists(): backup.write_bytes(p.read_bytes())
    return backup.read_text()
def counts(s):
    return re.sub(r'\b25\b',str(q),s)
for name in ['candidate','verifier','transcript','one_tx','compact','multiproof','prover']:
    p=root/(name+'.rs')
    s=p.read_text() if name=='one_tx' else orig(p)
    if name=='prover':
        s=Path('prover.orig').read_text()
        i=s.index("queries:&'a [u32;25]")
        j=s.index('fn sorted_unique_indices',i)
        j=s.index('\n}',j)
        s=s[:i]+counts(s[i:j])+s[j:]
        s=s.replace('1usize<<19u32',f'1usize<<{d}u32').replace('1usize<<17u32',f'1usize<<{d-2}u32')
        s=s.replace('let guard_q:[u32;22]=queries[..22].try_into().unwrap();','''let mut guard_q=[0u32;22];
        guard_q[..queries.len()].copy_from_slice(&queries);
        let mut next=0;
        for i in queries.len()..22 {
            while guard_q[..i].iter().any(|u|u/4==next/4) {next+=4;}
            guard_q[i]=next;
        }
        ''')
        assert 'guard_q[..queries.len()]' in s
    elif name=='compact':
        s=s.replace('SPLIT: usize = 12;',f'SPLIT: usize = {q//2};').replace('QUERIES: usize = 25;',f'QUERIES: usize = {q};').replace('= 1662;',f'= {2*a+c};').replace('30855',str(10055+832*q))
    elif name=='multiproof':
        s=s.replace('MAX_MERGED: usize = 25;',f'MAX_MERGED: usize = {q};').replace('LEAF_BITS: u32 = 19',f'LEAF_BITS: u32 = {d}').replace('[4, 4, 4, 4, 4, 8, 8, 8]',str([1<<b for b in bits]))
    elif name=='transcript':
        s=counts(s).replace('QUERY_BOUND: u32 = 1 << 19',f'QUERY_BOUND: u32 = 1 << {d}')
        s=''.join(line for line in s.splitlines(True) if not any(f'let u=q[{i}]' in line for i in range(q,22)))
    elif name=='verifier':
        s=counts(s).replace('q>=1<<19',f'q>=1<<{d}').replace('SPLIT==12',f'SPLIT=={q//2}')
        i=s.index('    ];\n    validate_checkpoint_queries(&queries)?;')
        j=s.rindex('let queries',0,i)
        k=s.index('[\n',j,i)
        assert s[k:i].count('u32::from_le_bytes')==25
        s=s[:k]+'[\n'+'        u32::from_le_bytes(r.raw()),\n'*q+s[i:]
    elif name=='one_tx':
        s=re.sub(r'(?<!\+)\b25\b',str(q),s)
        s=s.replace('84923',str(size+384+20*q)).replace('[2, 2, 2, 2, 2, 3, 3, 3]',str(bits))
    else: s=counts(s)
    s=s.replace('589, 589, 484',f'{a}, {a}, {c}').replace('84039',str(size))
    p.write_text(s)
p=Path('programs/r1-cost-probe/src/lib.rs')
p.write_text(orig(p).replace('84039',str(size)).replace('SPLIT==12',f'SPLIT=={q//2}'))
core=Path('crates/aspis-core/src/r0')
p=core/'mod.rs'
p.write_text(orig(p).replace('WORD_LEN: usize = 1 << 21',f'WORD_LEN: usize = 1 << {d+2}').replace('FIBRE_COUNT: usize = 1 << 19',f'FIBRE_COUNT: usize = 1 << {d}'))
start,step=1<<(28-d),1<<(30-d)
p=core/'domain.rs'
p.write_text(orig(p).replace('>> 13u32',f'>> {32-d}u32').replace('512 + 2048 * rev18',f'{start} + {step} * rev18'))
P=2**31-1
def mul(x,y):
    a,b=x;c,d=y
    return ((a*c-b*d)%P,(a*d+b*c)%P)
def power(i):
    x=(1,0);y=(2,1268011823)
    while i:
        if i&1:x=mul(x,y)
        y=mul(y,y);i>>=1
    return x
def rev(i,w):return int(format(i,'0%db'%w)[::-1],2)
lo=d//2
hi=d-lo
A=[power(start+step*(rev(i,lo)<<hi)) for i in range(1<<lo)]
B=[power(step*rev(i,hi)) for i in range(1<<hi)]
assert all(mul(A[i%(1<<lo)],B[i>>lo])==power(start+step*rev(i,d)) for i in (0,1,2,3,511,512,(1<<d)-1,1<<(d-1)))
p=root/'fast_domain.rs'
s=orig(p)
s=s[:s.index('const TABLE_A')]+f'const TABLE_A: [(u32,u32);{len(A)}]={A};\nconst TABLE_B: [(u32,u32);{len(B)}]={B};\n'+s[s.index('#[inline]\nfn table_value'):]
p.write_text(s.replace('index & 511',f'index & {len(A)-1}').replace('index >> 9u32',f'index >> {lo}u32'))
