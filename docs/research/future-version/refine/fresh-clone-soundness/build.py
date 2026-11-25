#!/usr/bin/env python3
"""Run the manifest sources in a single capped shared host slot, with durable receipts."""
import argparse,csv,hashlib,json,os,pathlib,re,shutil,subprocess,sys,time,uuid
p=argparse.ArgumentParser()
for x in ('source-commit','base-root','work','lean','slot-wrapper','slot-receipts'): p.add_argument('--'+x,required=True)
p.add_argument('--mode',choices=['smoke','all'],required=True); a=p.parse_args()
w=pathlib.Path(a.work).resolve(); base=pathlib.Path(a.base_root).resolve(); out=w/'objs'; src=w/'src'
meta=json.loads((w/'metadata.json').read_text()); report=json.loads((w/'order-report.json').read_text())
if not meta['commit'].startswith(a.source_commit) or meta['diagnostic'] or report['unresolved'] or report['cycles'] or json.loads((w/'stage-errors.json').read_text()) or json.loads((w/'disagreements.json').read_text()): sys.exit('STOP: invalid staging')
rows=list(csv.DictReader((w/'ORDER.tsv').open(),delimiter='\t')); by={r['module']:r for r in rows}
if len(rows)!=3120 or len(by)!=3120: sys.exit('STOP: invalid module count')
paths=[out,base/'.lake/build/lib/lean']+[base/'.lake/packages'/x/'.lake/build/lib/lean' for x in ['mathlib','batteries','aesop','Qq','plausible','proofwidgets','importGraph','LeanSearchClient']]
if any(not x.is_dir() for x in paths[1:]): sys.exit('STOP: missing base object directory')
version=subprocess.check_output([a.lean,'--version'],text=True).strip()
if 'version 4.36.0-rc2' not in version: sys.exit('STOP: wrong Lean version')
env=os.environ.copy(); env['LEAN_PATH']=':'.join(map(str,paths)); env['FV_CAP_G']='8'; env.pop('LEAN_SRC_PATH',None)
identity={'commit':meta['commit'],'lean':str(pathlib.Path(a.lean).resolve()),'version':version,'base':str(base),'paths':list(map(str,paths)),'order_sha256':hashlib.sha256((w/'ORDER.tsv').read_bytes()).hexdigest()}
idfile=w/'identity.json'
if idfile.exists() and json.loads(idfile.read_text())!=identity: sys.exit('STOP: environment identity changed')
idfile.write_text(json.dumps(identity,indent=2)+'\n')
for r in rows:
 f=src/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')
 if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest()!=r['sha256']: sys.exit('STOP: staged source hash '+r['module'])
# Smoke uses the first 25 and the complete project dependency cone of Types.
need={r['module'] for r in rows[:25]}; need.add('AspisX1.Types'); todo=list(need)
while todo:
 n=todo.pop(); f=src/pathlib.Path(*n.split('.')).with_suffix('.lean')
 for line in f.read_text().splitlines():
  m=re.match(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w. ]+)',line)
  if m:
   for dep in m.group(1).split():
    if dep in by and dep not in need: need.add(dep); todo.append(dep)
selected=[r for r in rows if a.mode=='all' or r['module'] in need]
ledger=w/'receipts.jsonl'; done={}
if ledger.exists():
 for line in ledger.read_text().splitlines():
  q=json.loads(line)
  if q['exit']!=0: sys.exit('STOP: prior failure '+q['module'])
  done[q['module']]=q
out.mkdir(exist_ok=True); start=time.time()
for r in selected:
 n=r['module']; output=out/pathlib.Path(*n.split('.')).with_suffix('.olean'); source=src/pathlib.Path(*n.split('.')).with_suffix('.lean')
 if n in done:
  q=done[n]
  if q['sha256']!=r['sha256'] or not output.is_file() or hashlib.sha256(output.read_bytes()).hexdigest()!=q['object_sha256']: sys.exit('STOP: invalid resume '+n)
  continue
 count=len(done)
 if count%200==0 or count==25:
  free=shutil.disk_usage(w).free
  with (w/'disk.jsonl').open('a') as f: f.write(json.dumps({'completed':count,'free_bytes':free,'time':time.time()})+'\n')
  if free<64*1024**3: sys.exit('STOP: free space below 64 GiB')
 if (pathlib.Path(a.slot_wrapper).parent/'p0/HOLD').exists(): sys.exit('STOP: host HOLD')
 output.parent.mkdir(parents=True,exist_ok=True); attempt='fresh-soundness-'+uuid.uuid4().hex
 cmd=['bash',a.slot_wrapper,attempt,'600',a.lean,'-j1','-M7000','-DElab.async=false','-o',str(output),str(source.relative_to(src))]
 t=time.monotonic(); proc=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True); elapsed=time.monotonic()-t
 receipt=pathlib.Path(a.slot_receipts)/attempt
 def rd(name):
  f=receipt/name
  return f.read_text(errors='replace') if f.exists() else ''
 log=rd('stdout.log')+'\n'+rd('stderr.log'); timing=rd('time.log')
 def metric(label):
  m=re.search(r'^\s*'+re.escape(label)+r':\s*(\d+)',timing,re.M); return int(m.group(1)) if m else None
 limits=rd('limits.txt'); wall=rd('scope_wall').split(); scopewall=float(wall[1])-float(wall[0]) if len(wall)==2 else elapsed
 q={'module':n,'sha256':r['sha256'],'exit':proc.returncode,'wall_seconds':round(scopewall,3),'peak_rss_kib':metric('Maximum resident set size (kbytes)'),'swap':metric('Swaps'),'attempt':attempt,'object_sha256':hashlib.sha256(output.read_bytes()).hexdigest() if output.exists() and proc.returncode==0 else None}
 (w/'logs').mkdir(exist_ok=True); (w/'logs'/(attempt+'.log')).write_text(log); (w/'logs'/(attempt+'.limits')).write_text(limits)
 if proc.returncode==0 and (q['peak_rss_kib'] is None or q['swap']!=0 or not output.is_file() or 'memory.max 8589934592' not in limits or 'memory.swap.max 0' not in limits or 'memory.high 6442450944' not in limits): q['exit']=125; log+='\nSTOP: missing receipt, object or required scope limits'
 with ledger.open('a') as f: f.write(json.dumps(q)+'\n'); f.flush(); os.fsync(f.fileno())
 print(json.dumps(q),flush=True)
 if q['exit']:
  (w/'failure.txt').write_text(log); print(log,flush=True); sys.exit(q['exit'])
 done[n]=q
print('COMPLETE',a.mode,'modules',len(done),'elapsed',round(time.time()-start,2),flush=True)
if a.mode=='all':
 names=['single_pass_final','campaign_D4_final','campaign_bound_final','campaign_count_final','campaign_split_final']
 audit=w/'audit.lean'; audit.write_text('import AspisRRKSC5Final\n'+''.join('#check AspisRR.RoundKSC5.'+n+'\n#print axioms AspisRR.RoundKSC5.'+n+'\n' for n in names))
 attempt='fresh-soundness-audit-'+uuid.uuid4().hex
 proc=subprocess.run(['bash',a.slot_wrapper,attempt,'600',a.lean,'-j1','-M7000','-DElab.async=false',str(audit)],cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 receipt=pathlib.Path(a.slot_receipts)/attempt
 log=''.join((receipt/x).read_text(errors='replace') if (receipt/x).exists() else '' for x in ('stdout.log','stderr.log'))
 (w/'audit-output.txt').write_text(log); (w/'audit-receipt.json').write_text(json.dumps({'exit':proc.returncode,'attempt':attempt,'time':(receipt/'time.log').read_text() if (receipt/'time.log').exists() else '', 'limits':(receipt/'limits.txt').read_text() if (receipt/'limits.txt').exists() else ''},indent=2)+'\n')
 print(log,flush=True)
 if proc.returncode or sum('depends on axioms:' in s for s in log.splitlines())!=5: sys.exit('STOP: audit failed')
