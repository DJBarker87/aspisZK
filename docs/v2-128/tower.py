#!/usr/bin/env python3
"""Reproducible arithmetic-only diagnostic; never modifies protocol code locally."""
from pathlib import Path
import argparse,json,hashlib
P=2**31-1

def trim(a):
    while a and a[-1]==0:a.pop()
    return a

def rem(a,f):
    a=trim([x%P for x in a]); n=len(f)-1
    while len(a)>n:
        t=a[-1];k=len(a)-len(f)
        for i,b in enumerate(f): a[i+k]=(a[i+k]-t*b)%P
        trim(a)
    return a

def mul(a,b,f):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return rem(c,f)

def power(a,k,f):
    b=[1]
    while k:
        if k&1:b=mul(b,a,f)
        a=mul(a,a,f);k//=2
    return b

def gcd(a,b):
    while b:
        inv=pow(b[-1],P-2,P);bm=[x*inv%P for x in b]
        a,b=b,rem(a,bm)
    return a

def irreducible(f):
    n=len(f)-1; a=[0,1];steps=[]
    # Rabin criterion, checking all i<=n/2 is stronger than necessary.
    for i in range(1,n+1):
        a=power(a,P,f);d=a+[0]*max(0,2-len(a));d[1]=(d[1]-1)%P;trim(d)
        if i<=n//2:
            g=gcd(f,d);steps.append([i,len(g)-1])
            if len(g)>1:return False,steps
    return not d,steps

def kernel(n):
    # CM31[t]/(t^n-(2+i)), for n=1 use ordinary i^2=-1 instead.
    d=2*n;lines=[f'#[inline(always)] fn mul{d}(a:[u32;{d}],b:[u32;{d}])->[u32;{d}] {{', 'let a=a.map(u64::from); let b=b.map(u64::from);']
    for j in range(1,n):
        lines += [f'let r{j}=red(2*b[{2*j}]+P-b[{2*j+1}]) as u64;',f'let s{j}=red(b[{2*j}]+2*b[{2*j+1}]) as u64;']
    outs=[]
    for k in range(d):
        terms=[]
        for l in range(n):
            t=k//2-l;j=t%n
            r,s=(f'b[{2*j}]',f'b[{2*j+1}]') if t>=0 else (f'r{j}',f's{j}')
            terms += [f'a[{2*l}]*'+(s if k%2 else r),f'a[{2*l+1}]*'+(r if k%2 else f'(P-{s})')]
        sums=['fold('+ '+'.join(terms[i:i+4])+')' for i in range(0,len(terms),4)]
        outs.append('red('+'+'.join(sums)+')')
    return '\n'.join(lines+['['+','.join(outs)+']','}'])

def quintic(f):
    lines=['#[inline(always)] fn mul5(a:[u32;5],b:[u32;5])->[u32;5] {','let a=a.map(u64::from);let b=b.map(u64::from);']
    for k in range(9):
        ts=[f'a[{i}]*b[{k-i}]' for i in range(5) if 0<=k-i<5]
        lines.append(f'let c{k}='+ '+'.join('fold('+ '+'.join(ts[i:i+4])+')' for i in range(0,len(ts),4))+';')
    coeff=[rem([0]*k+[1],f) for k in range(9)]
    outs=[]
    for j in range(5):
        terms=[f'{c[j]}*c{k}' for k,c in enumerate(coeff) if len(c)>j and c[j]]
        outs.append('red('+ '+'.join(terms)+')')
    return '\n'.join(lines+['['+','.join(outs)+']','}'])

HEADER='''const P:u64=2147483647;
#[inline(always)] fn fold(x:u64)->u64 {(x&P)+(x>>31)}
#[inline(always)] fn red(x:u64)->u32 {let x=fold(fold(x));(if x>=P{x-P}else{x}) as u32}
'''

def generate(out):
    out.mkdir(parents=True,exist_ok=True)
    # x^5-x-c is sparse; search positive c and use exact Rabin tests.
    for c in range(1,100):
        f=[P-c,P-1,0,0,0,1];ok,steps=irreducible(f)
        if ok:break
    # Eliminate i from t^n=2+i: (t^n-2)^2+1.
    receipts={'p':P,'criterion':'x^(p^n)=x mod f and gcd(f,x^(p^i)-x)=1 for every 1<=i<=floor(n/2)','quintic':{'polynomial':f,'rabin':steps,'irreducible':True},'binomial5':{'valid':False,'reason':'gcd(5,p-1)=1; every c has a fifth root'}}
    for n in (2,3,4,6):
        g=[0]*(2*n+1);g[0]=5;g[n]=P-4;g[2*n]=1
        ok,steps=irreducible(g);assert ok,(n,g)
        receipts[str(2*n)]={'polynomial':g,'rabin':steps,'irreducible':ok}
    s=HEADER+kernel(1)+kernel(3)+kernel(6)+quintic(f)
    (out/'kernels.rs').write_text(s)
    (out/'irreducibility.json').write_text(json.dumps(receipts,indent=2)+'\n')
    # Generic signed convolution in the power basis, independent of the tuned kernels.
    test=s+'''fn generic(a:&[u32],b:&[u32],f:&[i128])->Vec<u32>{
let n=a.len();let mut c=vec![0i128;2*n-1];
for i in 0..n {for j in 0..n {c[i+j]+=a[i] as i128*b[j] as i128;}}
for k in (n..c.len()).rev(){let t=c[k];for j in 0..n{c[k-n+j]-=t*f[j];}}
c[..n].iter().map(|x|x.rem_euclid(P as i128) as u32).collect()}
fn main(){assert!(!cfg!(debug_assertions));let mut seed=17u64;
let mut next=||{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;(seed%P) as u32};
'''
    for d,poly in [(2,[1,0,1]),(5,[-c,-1,0,0,0,1]),(6,[5,0,0,-4,0,0,1]),(12,[5,0,0,0,0,0,-4,0,0,0,0,0,1])]:
        # Degree6 kernels are in paired t basis: convert to power basis by i=t^3-2.
        conv='a.to_vec()' if d not in (6,12) else f'(0..{d}).map(|j|if j<{d//2}{{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}}else{{a[2*(j-{d//2})+1]}}).collect::<Vec<_>>()'
        convb=conv.replace('a[','b[').replace('a.to_vec','b.to_vec')
        convo=conv.replace('a[','z[').replace('a.to_vec','z.to_vec')
        test+=f'for case in 0..10000 {{let a:[u32;{d}]=core::array::from_fn(|_|if case==0{{0}}else if case==1{{P as u32-1}}else{{next()}});let b:[u32;{d}]=core::array::from_fn(|_|if case==0{{0}}else if case==1{{P as u32-1}}else{{next()}});let z=mul{d}(a,b);assert_eq!({convo},generic(&{conv},&{convb},&{poly}));let z=mul{d}(a,a);assert_eq!({convo},generic(&{conv},&{conv},&{poly}));let z:[u32;{d}]=core::array::from_fn(|j|{{let z=a[j]+b[j];if z>=P as u32{{z-P as u32}}else{{z}}}});assert_eq!(z.to_vec(),(0..{d}).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());for j in 0..{d}{{let raw=a[j] as u64*b[j] as u64;assert_eq!(red(raw),(raw%P) as u32);}}}}\nprintln!("degree {d}: 10000 products, squares, additions and reductions passed");\n'
    test+='}\n';(out/'differential.rs').write_text(test)
    return s

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('out',type=Path);args=ap.parse_args();generate(args.out)
