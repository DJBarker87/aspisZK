"""Conditional PIN-5 error budgets, fixed wire sizes and component-based CU estimates."""
from fractions import Fraction as R
from math import comb, isqrt, log2
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
P, U = 2**31-1, 2**256
a = R(-(-U//P**5),U)
c = a/(1-P*a)


def bits(x):
    return log2(x.denominator)-log2(x.numerator)


def sound(n, q, k, links):
    # PROOF128, one intersection. Reserve up to 40 batched residuals in new AIRs.
    rounds = k.bit_length()-1
    scale = 107 if q == 18 else 110
    t = isqrt(scale**2*4*n*k)//100 + 1
    caps = []
    lists = []
    thresholds = []
    for j, degree in enumerate((1,3,3)):
        size = 4*n//4**j
        d = k//4**j - int(j>0)
        lists.append(size*(t-d)//(t*t-size*d))
        thresholds.append(t)
        m = 3
        while (t*m)**2 < (m+1)**2*size*d:
            m += 1
        h = R(2*m+1,2)
        rho, gamma = R(d,size), 1-R(t,size)
        x = (2*h**5+3*h*gamma*rho)*size/(3*rho)+h
        y = degree**2*x**2/rho
        caps.append(isqrt(y.numerator//y.denominator))
        t = (t+3)//4
    ell = lists[0]
    t0,t1,t2 = thresholds
    support = max((t0+3)//4, t1, 4*(t2-1)+1)-1
    hit = R(comb(support,q),comb(n,q))
    theta = 32 if links==138 else 39
    terms = [ell*(28*links*a)**2, ell*(theta+rounds+4+1+27*rounds+7)*a,
             comb(ell,2)*(k*c)**3, (29*caps[0]+sum(caps[1:])+14*ell)*a*a,
             (2*(q-1)+1+2*(rounds-4))*a,hit]
    return bits(sum(terms)), bits(hit), ell, support


def privacy(n, q, k):
    # Sufficient budgets for extending MULTIRHO. These caps require a new proof.
    count = 2**20
    m = 8*(9*n+500000)
    r = 2**96 + (2048+2**32)*count
    g = R(15,100)
    assert m+8*6*n < 2**32
    loss = 8*(R(3,U)+R(200000,2**496))+100000*R(U%P**5,U)**2
    live = 2*(245+9*int(k>1024))+1
    per = R(m*m + 200*(1+r+2**32*count),U) + loss
    frontier = R((count*m)**2 + 6*q*count*r,U)
    transcript = live*sum(g**i for i in range(8))*count*r/U
    deep = R(24*count*r*(3*(n//2)*r+n-1+n*count*m+n*r),U**2)
    return bits(count*per+frontier+transcript+deep)


def slots(plan, q, folded):
    # Number of distinct children at a level is largest when the indices
    # occupy as many different prefixes as possible.
    d = sum(plan)-2*folded
    children = q
    siblings = parents = 0
    for b in plan:
        d = max(0,d-b)
        now = min(q,1<<d)
        siblings += (1<<b)*now-children
        parents += now
        children = now
    return siblings, parents


def timings():
    lines = (HERE/'measured.txt').read_text()
    values = [int(x) for x in re.findall(r'consumption: (\d+)',lines)]
    overhead = values[0]-values[1]
    groups = {mode: values[i]-values[i+2]-2*overhead
              for mode,i in zip(('base','pay','merge','near'),(2,5,8,11))}
    final = values[-3]-values[-1]-(values[-5]-values[-3])
    parent, lengths = {}, {}
    text = (HERE/'parents.txt').read_text()
    for name,start,end,used in re.findall(
            r'Program log: (\w+)\nProgram consumption: (\d+) units remaining\n'
            r'Program log: end\nProgram consumption: (\d+) units remaining\nProgram log: (0x\w+)', text):
        parent[name] = parent.get(name,0)+int(start)-int(end)-overhead
        lengths.setdefault(name,[]).append(int(used,16))
    fold_values = [int(x) for x in re.findall(r'consumption: (\d+)',(HERE/'folds.txt').read_text())]
    bracket = fold_values[0]-fold_values[1]
    folds = {q:fold_values[i]-fold_values[i+3]-3*bracket for q,i in [(21,2),(18,6),(17,10)]}
    return groups,final,parent,lengths,folds


def run():
    groups,final,parent,lengths,folds = timings()
    print('selector+copy',groups,'final delta',final,'parents',parent,'folds',folds)
    print('mode plan q slots1 slots3 parents bytes sound hit L0 support privacy low central high')
    for mode,name,q,plan in [
            ('base','base',21,[1]*21), ('near','base',21,[1]*21),
            ('near','near8',21,[1,2]+[3]*6), ('merge','wide',21,[1]*22),
            ('pay','wide',21,[1]*22), ('pay','wide8',21,[1]+[3]*7),
            ('pay','large',18,[1]*24), ('pay','mixed',18,[1,2]+[3]*7),
            ('pay','long8',17,[1]+[3]*8)]:
        n = 1<<sum(plan)
        wide = mode in ('merge','pay')
        k = 2048 if wide else 1024
        links = dict(base=138,near=155,pay=220,merge=214)[mode]
        s,p = slots(plan,q,False)
        f,g = slots(plan,q,True)
        assert lengths[name] == [s,f], (name,s,f)
        wire = 16+8024+1800+40+2*240+32+2560+480+948*q+32*(2*s+f)+wide*(545+2560+80)
        sb,hb,L,support = sound(n,q,k,links)
        assert sb > 133 and privacy(n,q,k) > 130
        if mode == 'base':
            assert round(sb,6)==133.546341 and wire==65372
        delta = groups[mode]-groups['base'] + wide*final + parent[name]-parent['base']
        cu = []
        for i in range(3):
            # TWOIN component ranges, replacing selector, copy, final and hash deltas.
            common = [2000,4000,8000][i]+[2000,3200,4500][i]+[3000,5000,8500][i]+2946
            extra = [7513+1700+6000+400,8046+1930+10000+900,8520+2200+16000+1500][i]
            saving = folds[21]-folds[q]+(21-q)*[3000,1500,0][i]
            cu.append(1280171+delta+(mode!='base')*common+wide*extra-saving)
        print(mode,name,q,s,f,2*p+g,wire,f'{sb:.6f}',f'{hb:.6f}',L,support,
              f'{privacy(n,q,k):.6f}',*cu)


if __name__ == '__main__':
    if len(sys.argv) == 2:
        HERE = Path(sys.argv[1])
    run()
