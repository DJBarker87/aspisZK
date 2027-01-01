import sys
mods=[l.rstrip("\n").split("\t") for l in open(sys.argv[1])]
s10={}
for l in open(sys.argv[2]):
    pkg,mod,sha,root=l.rstrip("\n").split("\t"); s10.setdefault(mod,[]).append((sha,root,pkg))
ok=bad=0; roots=set()
for m,pkg,sha in mods:
    c=s10.get(m,[])
    hit=[r for r in c if r[0]==sha]
    if hit: ok+=1; roots.add(hit[0][1])
    else: bad+=1; print("NOMATCH",m,pkg,[(r[0][:8],r[1]) for r in c])
print("match",ok,"nomatch",bad); print("roots",sorted(roots))
