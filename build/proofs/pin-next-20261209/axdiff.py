import pathlib, re, sys, collections
# per theorem: axioms set from "#print axioms" outputs ("'T' depends on axioms: [a, b]")
R=re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
def load(d):
    m={}
    for f in pathlib.Path(d).glob("*.out"):
        for t,a in R.findall(f.read_text(errors="replace")): m[t]=frozenset(x.strip() for x in a.replace("\n"," ").split(",") if x.strip())
    return m
old,new=load(sys.argv[1]),load(sys.argv[2]); c=collections.Counter(); allnew=set()
print("theorem\tstatus\tadded\tremoved")
for t in sorted(set(old)|set(new)):
    if t not in new: s="archived"; ad=rm=""
    elif t not in old: s="new"; ad=",".join(sorted(new[t])); rm=""
    elif old[t]==new[t]: s="identical"; ad=rm=""
    else: s="changed"; ad=",".join(sorted(new[t]-old[t])); rm=",".join(sorted(old[t]-new[t]))
    if t in new: allnew|=new[t]
    c[s]+=1; print(f"{t}\t{s}\t{ad}\t{rm}")
std={"propext","Classical.choice","Quot.sound"}
print("axioms in new outputs not standard:", ",".join(sorted(allnew-std)), file=sys.stderr)
print(dict(c), "sorryAx" in allnew and "SORRY PRESENT" or "no sorryAx", file=sys.stderr)
