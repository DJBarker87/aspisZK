"""Check the generated K tensor reduction against direct field multiplication."""
from random import Random
from pathlib import Path
import re
p=(1<<31)-1
rng=Random(14019)
def mul(a,b):
    def cm(x,y):
        return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
    r,i=cm(a[:2],b[:2])
    u,v=cm(a[2:],b[2:])
    c,d=cm(a[:2],b[2:])
    e,f=cm(a[2:],b[:2])
    return r+2*u-v,i+u+2*v,c+e,d+f

def fold(x):
    assert 0<=x<1<<64
    return (x&p)+(x>>31)

source=Path(__file__).with_name('terminal_domain_reduce.py').read_text()
expressions=re.search(r'let low=k_of\(\[(.*?)\]\);',source,re.S)[1]
formulas=compile('['+expressions.replace('P64','p')+']','<generated contraction>','eval')
for case in range(2048):
    acc=[[0]*4 for _ in range(4)]
    result=[0]*4
    def draw():
        if case<2:return (p-1)*case
        if case<1024:return rng.choice([0,1,p-2,p-1])
        return rng.randrange(p)
    for i in range(19):
        a,b,c,d=([draw() for _ in range(4)] for _ in range(4))
        signed=([a[j]+b[j]+c[j]+d[j],
                 a[j]+p-b[j]+d[j]+p-c[j],
                 a[j]+b[j]+2*p-c[j]-d[j],
                 a[j]+p-b[j]+2*p-(d[j]+p-c[j])][case%4] for j in range(4))
        row=list(map(fold,signed))
        weight=[draw() for _ in range(4)]
        term=mul(row,weight)
        for t in range(4):
            result[t]+=term[t]
            for k in range(4):
                acc[t][k]+=row[t]*weight[k]
                assert acc[t][k]<1<<64
                if i%3==2: acc[t][k]=fold(acc[t][k])
    def x(i,j):return fold(acc[i][j])
    u=x(2,2)+9*p-x(3,3)
    v=x(2,3)+x(3,2)
    got=eval(formulas,{'__builtins__':{},'x':x,'p':p,'u':u,'v':v})
    assert all(0<=z<1<<64 for z in got)
    assert [z%p for z in got]==[z%p for z in result]
print('2048 contractions matched, each with 19 terms')
