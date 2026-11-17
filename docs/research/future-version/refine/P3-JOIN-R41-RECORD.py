"""Collect exact focused receipts and select the final checked source hashes."""
from pathlib import Path
import subprocess,json,re,hashlib,sys
rec=Path(__file__).resolve().parent;root=rec.parent/'lean/refine'
w='/home/dombarker/project-offloads/future-version-20261111';lane=w+'/p0/parse'
raw=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','cat '+lane+'/r41-x20-compiles.json'],text=True))
mb=subprocess.check_output(['git','merge-base','HEAD','origin/future-version'],text=True).strip()
files=[Path(p) for p in subprocess.check_output(['git','diff','--diff-filter=AM','--name-only',mb,'HEAD','--','*.lean'],text=True).splitlines()]
byname={p.stem:p for p in files};hist={}
def git(*a):return subprocess.check_output(['git',*a],stderr=subprocess.DEVNULL)
def revision(file,sha,started):
 if file not in hist:
  hist[file]=[]
  for line in git('log','--format=%H %ct','HEAD','--',str(file)).decode().splitlines():
   h,t=line.split();b=git('show',h+':'+str(file));hist[file].append((h,int(t),hashlib.sha256(b).hexdigest()))
 return next((h for h,t,s in hist[file] if s==sha and t<=started),None)
def elapsed(v):
 a=list(map(float,v.strip().split(':')))
 return sum(n*60**i for i,n in enumerate(reversed(a)))
resources=[];metrics=[]
for row in raw:
 f=row['receipt_files'];tl=f.get('time.log','');times=list(map(float,f.get('scope_wall','0 0').split()))
 start,end=times if len(times)==2 else (0,0)
 n=Path(row['target']).stem
 row['source_revision_recorded']=row.get('source_revision')
 if n in byname:
  r=revision(byname[n],row['sha256'],start)
  assert r,(n,row['attempt'],row['sha256'],start)
  row['source_revision']=r;row['source_kind']='committed proof source'
 else:row['source_kind']='untrusted extraction diagnostic; exact content identified by sha256'
 m=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(\S+)',tl)
 rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',tl)
 swap=re.search(r'Swaps:\s*(\d+)',tl)
 metrics.append(dict(attempt=row['attempt'],target=row['target'],source_revision=row['source_revision'],sha256=row['sha256'],exit=row['exit'],wall_seconds=elapsed(m[1]) if m else None,peak_rss_kib=int(rss[1]) if rss else None,swap=int(swap[1]) if swap else None))
 caps=dict(x.split(maxsplit=1) for x in f.get('limits.txt','').splitlines())
 events=dict(x.split() for x in f.get('memory_events','').splitlines())
 resources.append(dict(attempt=row['attempt'],start=start,end=end,caps=caps,events=events,cgroup_memory_peak=f.get('cgroup_memory_peak','').strip(),admission=f.get('admission.log','')))
final=[];pending=[];axioms={}
for name,file in sorted(byname.items()):
 sha=hashlib.sha256(file.read_bytes()).hexdigest()
 rs=[r for r in raw if Path(r['target']).stem==name and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r)]
 if not rs:pending.append(name);continue
 r=rs[-1]
 final.append(dict(module=name,file=str(file),sha256=sha,source_revision=r['source_revision'],successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH']))
 output=r['receipt_files'].get('stdout.log','')
 for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output):
  axioms[m[1]]=[x.strip() for x in m[2].split(',') if x.strip()]
 for m in re.finditer(r"'([^']+)' does not depend on any axioms",output):axioms[m[1]]=[]
assert all(set(a)<=set(['propext','Classical.choice','Quot.sound']) for a in axioms.values())
assert all(m['swap']==0 for m in metrics if m['swap'] is not None)
ordered=sorted(resources,key=lambda a:a['start'])
assert all(a['end']<=b['start'] for a,b in zip(ordered,ordered[1:])), 'overlapping lane scopes'
for fn,data in [('P3-JOIN-R41-COMPILES.json',raw),('P3-JOIN-R41-FINAL.json',final),('P3-JOIN-R41-METRICS.json',metrics),('P3-JOIN-R41-RESOURCE.json',resources),('P3-JOIN-R41-AXIOMS.json',axioms)]:
 (rec/fn).write_text(json.dumps(data,indent=2)+'\n')
print('final source compiles',len(final),'pending',pending,'accepted declaration audits',len(axioms))
if '--final' in sys.argv:assert not pending,pending
# Exact source-level statements, including let-bindings before the proof.
statement_file=rec/'P3-JOIN-R41-STATEMENTS.md'
header=statement_file.read_text().split('\n## ',1)[0]
statements=[header.rstrip()+'\n'];count=0
for file in sorted(files):
 text=file.read_text()
 for match in re.finditer(r'^theorem (\w+)',text,re.M):
  stop=text.index(':= by',match.end())
  line=text[:match.start()].count('\n')+1
  statements.append(f'\n## {file.name}:{line}\n\n```lean\n{text[match.start():stop].rstrip()}\n```\n')
  count+=1
statement_file.write_text(''.join(statements))
print('Exact theorem statements',count)
