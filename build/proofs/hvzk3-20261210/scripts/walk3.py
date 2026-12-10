#!/usr/bin/env python3
"""hvzk3 overlay walker: compiles listed modules (flat names) from ~/project-offloads/hvzk3-20261210/src
into overlay objects; deps among the listed set are honoured; failures block dependents.
usage: walk3.py TAG WORKERS mod1 mod2 ...   (or @file with module names)"""
import sys,os,json,subprocess,threading,time,pathlib,re,shutil,collections
H=pathlib.Path.home(); OFF=H/"project-offloads"
W=OFF/"hvzk3-20261210"; SRC=W/"src"; OBJ=W/"objects"; RC=W/"receipts"
CONE=OFF/"hvzk2-20261209/cone-root"
BASE=OFF/"base-20261125/work2"; LEAN=BASE/"toolchain/bin/lean"
plan=json.load(open(CONE/"plan.json"))["modules"]
extra=json.load(open(W/"extra_deps.json")) if (W/"extra_deps.json").exists() else {}
tag=sys.argv[1]; workers=int(sys.argv[2]); assert 1<=workers<=2
mods=[]
for a in sys.argv[3:]:
    if a.startswith("@"): mods+= [l.strip() for l in open(a[1:]) if l.strip()]
    else: mods.append(a)
S=set(mods)
def deps(m):
    d=extra.get(m) or plan[m]["deps"]
    return [x for x in d if x in S]
pk=sorted(p for p in (BASE/"aeneas/backends/lean/.lake/packages").glob("*/.lake/build/lib/lean") if p.is_dir())
lp=[OBJ,CONE/"objects",BASE/"aeneas-direct"]+pk
env={k:v for k,v in os.environ.items() if not k.startswith(("ELAN","LEAN","LAKE"))}
env["LEAN_PATH"]=":".join(map(str,lp)); env["PATH"]=str(BASE/"toolchain/bin")+":"+env["PATH"]
state={m:"pending" for m in mods}; lock=threading.Lock(); out=RC/tag; out.mkdir(parents=True,exist_ok=True)
rows=[]
def free_gib(): return shutil.disk_usage(W).free/2**30
import hashlib
STAMP=W/"stamps"; STAMP.mkdir(exist_ok=True)
def shaof(m): return hashlib.sha256((SRC/(m+".lean")).read_bytes()).hexdigest()
def can_skip(m):
    st=STAMP/m
    return st.exists() and st.read_text()==shaof(m) and (OBJ/(m+".olean")).exists() and all(state[d]=="skipped" for d in deps(m))
def run(m):
    if can_skip(m): return "skip",0,0.0,0,0
    src=SRC/(m+".lean"); o=OBJ/(m+".olean"); o.parent.mkdir(parents=True,exist_ok=True)
    if o.exists(): o.unlink()
    r=out/m; r.mkdir(exist_ok=True)
    cmd=[str(LEAN),f"--root={SRC}","-j1","-M7000","-DElab.async=false","-o",str(o),str(src)]
    inner=('R="$1"; shift; /usr/bin/time -v -o "$R/time.log" timeout 1800 "$@" > "$R/stdout.log" 2> "$R/stderr.log"; rc=$?; echo $rc > "$R/exit"; '
           'cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); [ -r "$cg/memory.peak" ] && cat "$cg/memory.peak" > "$R/cgpeak"; exit $rc')
    t=time.time()
    p=subprocess.run(["systemd-run","--user","--scope","--unit",f"hv3-{tag}-{m}-{os.getpid()}.scope","-p","MemoryAccounting=yes","-p","MemoryHigh=6G","-p","MemoryMax=8G","-p","MemorySwapMax=0","-p","TasksMax=256","bash","-c",inner,"_",str(r)]+cmd,cwd=SRC,env=env,capture_output=True,text=True)
    wall=time.time()-t
    tl=(r/"time.log").read_text(errors="replace") if (r/"time.log").exists() else ""
    mm=re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)",tl); sw=re.search(r"Swaps:\s*(\d+)",tl)
    ok=p.returncode==0 and o.exists()
    if not ok and o.exists(): o.unlink()
    if ok: (STAMP/m).write_text(shaof(m))
    elif (STAMP/m).exists(): (STAMP/m).unlink()
    return ok,p.returncode,wall,int(mm.group(1)) if mm else 0,int(sw.group(1)) if sw else -1
def worker():
    while True:
        with lock:
            if free_gib()<60:
                for m in mods:
                    if state[m]=="pending": state[m]="blocked-disk"
                return
            pick=None
            for m in mods:
                if state[m]!="pending": continue
                ds=deps(m)
                if any(state[d] in("failed","blocked","blocked-disk") for d in ds): state[m]="blocked"; continue
                if all(state[d] in ("done","skipped") for d in ds): pick=m; break
            if pick is None:
                if all(v in("done","skipped","failed","blocked","blocked-disk") for v in state.values()) or not any(v=="running" for v in state.values()): return
                pick=None
            else: state[pick]="running"
        if pick is None: time.sleep(2); continue
        ok,rc,wall,rss,sw=run(pick)
        with lock:
            if ok=="skip":
                state[pick]="skipped"; continue
            state[pick]="done" if ok else "failed"
            rows.append((pick,"ok" if ok else "FAIL",rc,f"{wall:.1f}",rss,sw))
            print(pick,"ok" if ok else "FAIL",rc,f"{wall:.1f}s",f"rss={rss}KiB",f"swap={sw}",flush=True)
ts=[threading.Thread(target=worker) for _ in range(workers)]
[t.start() for t in ts]; [t.join() for t in ts]
with open(out/"RECEIPTS.tsv","a") as f:
    for r in rows: f.write("\t".join(map(str,r))+"\n")
c=collections.Counter(state.values()); print("SUMMARY",dict(c),"free_GiB=%.1f"%free_gib(),flush=True)
