"""Collect focused receipts, source provenance, resource metrics and statements."""
from pathlib import Path
import subprocess,json,re,hashlib,sys
rec=Path(__file__).resolve().parent;root=rec.parent/'lean/refine'
w='/home/dombarker/project-offloads/future-version-20261111';lane=w+'/p0/parse'
raw=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','cat '+lane+'/r42-x20-compiles.json'],text=True))
mods=json.loads((rec/'P3-JOIN-R42-ALL-MODULES.json').read_text());files=[root/(m+'.lean') for m in mods]
byname={p.stem:p for p in files};hist={}
def git(*a):return subprocess.check_output(['git',*a],stderr=subprocess.DEVNULL)
def revision(file,sha,started):
 if file not in hist:
  hist[file]=[]
  for line in git('log','--format=%H %ct','HEAD','--',str(file)).decode().splitlines():
   h,t=line.split();b=git('show',h+':'+str(file.relative_to(rec.parents[3])));hist[file].append((h,int(t),hashlib.sha256(b).hexdigest()))
 return next((h for h,t,s in hist[file] if s==sha and t<=started),None)
def elapsed(v):return sum(float(n)*60**i for i,n in enumerate(reversed(v.strip().split(':'))))
resources=[];metrics=[]
for row in raw:
 row['scope_command']=['env','FV_CAP_G=8','bash',w+'/fv_slot.sh',row['attempt'],'180']+row['command']
 f=row['receipt_files'];tl=f.get('time.log','');times=list(map(float,f.get('scope_wall','0 0').split()));start,end=times if len(times)==2 else (0,0)
 n=Path(row['target']).stem
 row['source_revision_recorded']=row.get('source_revision')
 r=revision(byname[n],row['sha256'],start)
 assert r,(n,row['attempt'],row['sha256'],start)
 row['source_revision']=r;row['source_kind']='committed proof source'
 m=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(\S+)',tl)
 rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',tl);swap=re.search(r'Swaps:\s*(\d+)',tl)
 metrics.append(dict(attempt=row['attempt'],target=row['target'],source_revision=r,sha256=row['sha256'],exit=row['exit'],wall_seconds=elapsed(m[1]) if m else None,peak_rss_kib=int(rss[1]) if rss else None,swap=int(swap[1]) if swap else None))
 caps=dict(x.split(maxsplit=1) for x in f.get('limits.txt','').splitlines());events=dict(x.split() for x in f.get('memory_events','').splitlines())
 resources.append(dict(attempt=row['attempt'],start=start,end=end,caps=caps,events=events,cgroup_memory_peak=f.get('cgroup_memory_peak','').strip(),admission=f.get('admission.log','')))
final=[];pending=[];axioms={}
for name,file in sorted(byname.items()):
 sha=hashlib.sha256(file.read_bytes()).hexdigest();rs=[r for r in raw if Path(r['target']).stem==name and r['sha256']==sha and r['exit']==0 and 'sorryAx' not in json.dumps(r)]
 if not rs:pending.append(name);continue
 r=rs[-1];final.append(dict(module=name,file=str(file.relative_to(rec.parents[3])),sha256=sha,source_revision=r['source_revision'],successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH']))
 output=r['receipt_files'].get('stdout.log','')
 for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output):axioms[m[1]]=[x.strip() for x in m[2].split(',') if x.strip()]
 for m in re.finditer(r"'([^']+)' does not depend on any axioms",output):axioms[m[1]]=[]
assert all(set(a)<=set(['propext','Classical.choice','Quot.sound']) for a in axioms.values())
assert all(m['swap']==0 for m in metrics if m['swap'] is not None)
ordered=sorted(resources,key=lambda a:a['start']);assert all(a['end']<=b['start'] for a,b in zip(ordered,ordered[1:])), 'overlapping lane scopes'
for fn,data in [('P3-JOIN-R42-COMPILES.json',raw),('P3-JOIN-R42-FINAL.json',final),('P3-JOIN-R42-METRICS.json',metrics),('P3-JOIN-R42-RESOURCE.json',resources),('P3-JOIN-R42-AXIOMS.json',axioms)]:
 text=json.dumps(data,indent=2)+'\n';assert len(text.encode())<20_000_000,(fn,len(text));(rec/fn).write_text(text)
print('Final compiles',len(final),'of',len(mods),'pending',pending,'accepted declaration audits',len(axioms))
if '--final' in sys.argv:assert not pending,pending
statements=['# Round 42 exact theorem statements\n\nAll statements are in namespace `AspisRefine.PinnedArithmetic`, in a noncomputable section. These are local source/codec helpers and recorded-input mathematical-model certificates. They do not prove emitted acceptance, F1B, the final product, FinalPartR33, or ModelAccepts. Generic field/cell/reader hypotheses are displayed in full and discharged in concrete consumers. The experiment top theorems have only RecordedAgreement H; D and E are arbitrary parameters.\n']
def scope(name):
 if name.startswith('pinned_input_first'):
  return 'Recorded-input mathematical model theorem, under RecordedAgreement H only. It does not prove emitted-verifier acceptance, F1B, the final product, FinalPartR33, or ModelAccepts.'
 if name=='pinned_payload_first_residuals':
  return 'Model residual certificate on selected payload data, conditional on the displayed word-representation equality. The actual-reader theorem discharges that equality; this helper alone is not a source refinement.'
 if name=='pinned_first_fold_values' or re.match(r'First\d+FoldActual$',name):
  return 'Mathematical first-fold equality at the recorded values. It is not alone the actual-reader attachment or an emitted execution theorem.'
 if re.search(r'(Decode|EncodeSlot|Selected|Packed|Word[0-3]$)',name):
  return 'Local selected-byte/strict-codec/word-representation helper, with exactly the displayed premises. It does not by itself prove a residual or emitted acceptance.'
 if name.startswith(('CirclePower','FirstGeometry')) or name.startswith('first_circle_'):
  return 'Mathematical stored-domain coordinate or bounded binary-power certificate. It does not evaluate or refine emitted verifier execution.'
 if 'Cell' in name or name in ['first_muladd_cells','first_muladd_remainders','first_cell_preflight','first_integer_preflight','first_scalar_preflight']:
  return 'One bounded mathematical arithmetic cell or its generic scalar interface; every displayed scalar premise is discharged at concrete uses. This is not a residual-batch or acceptance assumption.'
 if 'Horner' in name or 'Spine' in name:
  return 'Mathematical Horner/list representation certificate using named predecessors. It does not alone attach the actual reader or prove emitted acceptance.'
 return 'Local symbolic mathematical/reader interface with all hypotheses shown explicitly. Its concrete premises are discharged by generated or existing reader certificates; it is not a complete source-to-model security refinement.'
count=0
for file in files:
 text=file.read_text()
 for match in re.finditer(r'^theorem (\w+)',text,re.M):
  stop=text.index(':= by',match.end());line=text[:match.start()].count('\n')+1
  statements.append(f'\n## {file.name}:{line}\n\n{scope(match[1])}\n\n```lean\n{text[match.start():stop].rstrip()}\n```\n');count+=1
text=''.join(statements);assert len(text.encode())<20_000_000
(rec/'P3-JOIN-R42-STATEMENTS.md').write_text(text)
print('Exact statements',count)
