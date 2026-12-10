import json,os,sys
H=os.path.expanduser("~/project-offloads"); W=H+"/hvzk3-20261210"
plan=json.load(open(H+"/hvzk2-20261209/cone-root/plan.json"))["modules"]
extra=json.load(open(W+"/extra_deps.json"))
mods=[l.strip() for l in open(W+"/mods_all.txt") if l.strip()]
S=set(mods)
mt={m:os.stat(f"{W}/objects/{m}.olean").st_mtime for m in mods if os.path.exists(f"{W}/objects/{m}.olean")}
missing=[m for m in mods if m not in mt]
bad=[]
for m in mods:
    if m not in mt: continue
    ds=extra[m] if m in extra else plan[m]["deps"]
    for d in ds:
        if d in S and d in mt and mt[d]>mt[m]: bad.append((m,d))
print("modules",len(mods),"missing",len(missing),"incoherent pairs",len(bad)); print(sorted({m for m,d in bad})[:40])
