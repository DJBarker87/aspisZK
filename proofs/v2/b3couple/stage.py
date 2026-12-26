"""Specialise the sampled prover on the B3 rank and payment modules."""
import re
from pathlib import Path
import sys
from hashlib import sha256
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'priv3'), str(ROOT/'d1sound'), str(ROOT)]
import generate
import wire

def modules():
    cached = {s.split('\t')[0].replace("Rank5.","Priv3.") for s in (ROOT/"b3rank/checks.tsv").read_text().splitlines()[1:]}
    data = dict(generate.sources())
    jobs = {}
    def visit(m):
        if m in jobs or (m in cached and m != "Priv3.Privacy") or not m.startswith('Priv3.'):
            return
        s = wire.specialise(m,data[m])
        for name in re.findall(r'^import ([\w.]+)',s,re.M):
            visit(name)
        jobs[m] = s
    visit('Priv3.RunningPrivacy')
    return jobs

def source(m,s, jobs):
    def dep(a):
        name=a[1]
        if name == "priv3.Payment":
            return "import Couple.Payment"
        if name.startswith("Priv3."):
            return "import "+("Couple" if name in jobs else "Rank5")+name[5:]
        return a[0]
    s=re.sub(r'^import ([\w.]+)',dep,s,flags=re.M)
    for a,b in [('ZK3','ZK5'),('MultiRho3','MultiRho5'),('Stopping3','Stopping5'),('Helper3','Helper5'),
                ('Link3','Link5'),('ASPIS5F4','ASPIS5F5'),('q21-fg4','q21-fg5')]:
        s=s.replace(a,b)
    s=re.sub(r'Payment.Pin3\.(relation|edge|edges|lanes|pattern|payment|enabled|allZero)\b',
        lambda a:'Payment.'+{'relation':'base','allZero':'difference'}.get(a[1],a[1])+'B3',s)
    s=s.replace('Payment.Pin3','Payment.B3Copy')
    if m.endswith(".Transcript"):
        s=s.replace("def initialKey", """def b3Header : Bytes :=
  "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg5".toUTF8.data.toList ++
    [0,245,7,0,0]

def initialKey""").replace(":= header ++",":= b3Header ++")
        s=s.replace("rw [initialKey,List.length_append,List.length_ofFn]","rw [initialKey,List.length_append,List.length_ofFn]; rfl")
    dims = {813:811,2370:2366,1626:1622,422:426,21345:21353,29591:29599,151520000:151520128,
            525080:525208,65326:65342,522608:522736,523760:523888,2640:2636}
    if m.endswith(('Offset','Batch','RealArith','HelperRows','FreeDisjoint')):
        dims[211]=213
    s=re.sub(r'\b\d{3,9}\b', lambda a:str(dims.get(int(a[0]),a[0])) if not a[0].startswith('0') else a[0],s)
    if m.endswith('.Numerics'):
        from fractions import Fraction
        n,u,r=2**20,151520128,2**256
        limit=2**96+1369*n+2**28*(n+n)
        f=(2**31-1)**5
        loss=8*(Fraction(3,r)+Fraction(29599,2**496))+24576*Fraction(r%f,r)**2
        if 'P10' in m:
            loss+=2176*Fraction(-(-r//f),r)
        total=n*(Fraction(u*u+200*(1+limit),r)+loss)
        s=re.sub(r'\d{100,} /\n      \(\d{100,}',f'{total.numerator} /\n      ({total.denominator}',s)
    if m.endswith(".Layout"):
        wire9=(ROOT/"lean436/P9/Wire.lean").read_text()
        fmt=wire9[wire9.index("def format (x"):wire9.index("theorem offsets")].replace("ASPIS5BG","ASPIS5F5").replace("def format ","def formatB3 ")
        s=s.replace("theorem wellFormed",fmt+"theorem wellFormed").replace("Sequential.format ","formatB3 ")
    if m.endswith(".Result"):
        s=s.replace("=> format b","=> formatB3 b")
    if m.endswith(".HelperRows"):
        s=s.replace("Payment.B3Copy.difference Payment.B3Copy.links at hdi","Payment.B3Copy.difference at hdi")
    if m.endswith(".FreeDisjoint"):
        s=s.replace("139 copy","138 copy").replace("Payment.initial","Payment.initialB3").replace("Payment.fixed","Payment.fixedB3")
        s=s[:s.index("  split\n  · subst r\n    simp only [Payment.B3Copy.sentinel")]+s[s.index("  by_cases hi24 : i < 24"):]
        s=s[:s.index("    by_cases hocc")] + """    by_cases hocc : r = 1017
    · subst r
      simp only [ite_true, Payment.occB3, hcell 1017 0 (by decide) (by decide) (by decide),
        hcell 1017 1 (by decide) (by decide) (by decide)]
""" +s[s.index("    · rw [if_neg hocc"):]
        s=s[:s.index("          by_cases hmid : 10 ≤ i")]+"          rw [hz]\n"+s[s.index("        · rw [if_neg hn, if_neg hn]",s.index("          by_cases hmid : 10 ≤ i")):]
        s=s.replace("        exact hcell r (i - 24)", "        apply congrArg (· - _)\n        exact hcell r (i - 24)")
    return s

def stage(work,check):
    jobs=modules()
    out={"Couple.Payment":(ROOT/"b3couple/Payment.lean").read_text()}
    for m,s in jobs.items():
        out["Couple"+m[5:]]=source(m,s,jobs)
    from trace import files
    out.update({"Couple."+k:s for k,s in files()})
    out["Couple.Legacy"]=(ROOT/"b3couple/Legacy.lean").read_text()
    out["Couple.Order"]=(ROOT/"b3couple/Order.lean").read_text()
    out["Couple.Campaign"]=(ROOT/"b3couple/Campaign.lean").read_text()
    out["Couple.Coupled"]=(ROOT/"b3couple/Coupled.lean").read_text()
    monitor=(ROOT/"multirho/Aborts.lean").read_text()
    monitor=monitor[:monitor.index("variable (w :")].replace("import RunningPrivacy","import Couple.RunningPrivacy").replace("import Priv.P12.Result","import Couple.Priv.P12.Result")
    out["Couple.Monitor"]=monitor.replace("ZK","ZK5").replace("MultiRho","MultiRho5")+"""
#print axioms simMonitor
#print axioms replaceFailure
end V2.MultiRho5
"""
    out["Couple.Retry"]=(ROOT/"b3couple/Retry.lean").read_text()
    out["Couple.Running"]=(ROOT/"b3couple/Running.lean").read_text()
    out["Couple.Interface"]=(ROOT/"b3couple/Interface.lean").read_text()
    out["Couple.Scope"]=(ROOT/"b3couple/Scope.lean").read_text()
    out["Couple.Noise"]=(ROOT/"b3couple/Noise.lean").read_text()
    hashes=""
    for m,s in out.items():
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s),m
        p=Path("src")/(m.replace(".","/")+".lean")
        hashes+=sha256(s.encode()).hexdigest()+"  "+str(p)+"\n"
        if check:
            assert (work/p).read_text()==s,p
        else:
            (work/p).parent.mkdir(parents=True,exist_ok=True)
            (work/p).write_text(s)
    if check:
        assert (work/"sources.sha256").read_text()==hashes
    else:
        (work/"sources.sha256").write_text(hashes)
    print(len(out),sha256(hashes.encode()).hexdigest())

if __name__=="__main__":
    stage(Path(sys.argv[1]),"--check" in sys.argv)
