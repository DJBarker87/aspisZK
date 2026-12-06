#!/usr/bin/env python3
"""Serialized focused host walk. Run in the new overlay with a branch-source payload.
All Lean work goes through the shared slot wrapper with an 8 GiB cap and no swap.
"""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,time
w=Path.home()/'project-offloads/future-version-20261111';base=Path(__file__).resolve().parent
plan=json.loads((base/'plan.json').read_text());out=base/'out';out.mkdir(exist_ok=True);src=base/'src';exp=w/'p0/root-switch-exp'
paths=[out,exp/'E-S2-objs',exp/'E-S3-objs',exp/'objs-x20']+[w/x for x in ['p0/rr-final/objs-x20','p0/rr/objs-x20','p0/rebuild-x20/round8/out','p0/rebuild-x20/round7/bound/out','p0/rebuild-x20/round6/bound/out','x20/joint/out','x20/aeneas-objs']]+[w/('x3/aeneas-src/backends/lean/.lake/packages/'+x+'/.lake/build/lib/lean') for x in ['LeanSearchClient','Qq','aesop','batteries','importGraph','mathlib','plausible','proofwidgets']]
env=os.environ.copy();env.update(LEAN_PATH=':'.join(map(str,paths)),FV_CAP_G='8')
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
def clean(s):return re.sub(r'/home/[^\s\"\']+','[host-path]',s.replace(str(base),'[new-overlay]').replace(str(exp),'[experiment]').replace(str(w),'W'))
state=json.loads((base/'RESULTS.json').read_text()) if (base/'RESULTS.json').exists() else {'revision':plan['revision'],'search_path':[clean(str(p)) for p in paths],'attempts':[],'status':'starting','started':time.time()}
def save(): (base/'RESULTS.json').write_text(json.dumps(state,indent=2))
def compile_one(n,final=False):
    free=shutil.disk_usage(base).free
    if free<64*2**30:state.update(status='DISK-STOP',free_bytes=free);save();raise SystemExit(3)
    if (w/'p0/HOLD').exists():state.update(status='HOLD');save();raise SystemExit(4)
    source=src/(n.replace('.','/')+'.lean');original=source.read_bytes();assert hashlib.sha256(original).hexdigest()==plan['sha256'][n]
    if final:source.write_bytes(original+b'\n'+plan['audit'].encode())
    attempt='root-switch-source-'+('final' if final else '%03d'%(len(state['attempts'])+1))+'-'+str(int(time.time()))
    output=out/(n.replace('.','/')+'.olean');output.parent.mkdir(parents=True,exist_ok=True)
    state.update(status='compiling',module=n);save();start=time.time()
    run=subprocess.run(['bash',str(w/'fv_slot.sh'),attempt,'600',str(lean),'-j1','-M7000','-DElab.async=false','-o',str(output),source.name],cwd=source.parent,env=env,capture_output=True,text=True)
    rec=w/'receipts'/attempt
    def rd(name):return clean((rec/name).read_text(errors='replace')) if (rec/name).exists() else ''
    stdout=rd('stdout.log');stderr=rd('stderr.log');text=stdout+'\n'+stderr
    classification='COMPILED' if run.returncode==0 else 'ENV-OTHER' if re.search(r'unknown module prefix|object file .* does not exist|unknown package',text,re.I) else 'HAND-BACK'
    row={'module':n,'source_path':plan['mapping'][n],'sha256':hashlib.sha256(original).hexdigest(),'attempt':attempt,'exit':run.returncode,'class':classification,'wall_seconds':time.time()-start,'free_bytes':free,'stdout':stdout,'stderr':stderr,'time':rd('time.log'),'limits':rd('limits.txt'),'cgroup_peak':rd('cgroup_memory_peak'),'admission':rd('admission.log'),'memory_events':rd('memory_events'),'revision':plan['revision'],'axioms':[line for line in stdout.splitlines() if 'depends on axioms:' in line]}
    if 'sorryAx' in text and run.returncode==0:row.update(exit=97,**{'class':'HAND-BACK'})
    if final:source.write_bytes(original)
    if row['exit']!=0 and output.exists():output.rename(output.with_suffix('.failed-olean'))
    state['attempts'].append(row);state['status']='running';save()
    if run.returncode in [124,137,-9]:state['status']='RESOURCE-REVIEW';save();raise SystemExit(5)
last={r['module']:r for r in state['attempts']}
targets=sys.argv[1:] or plan['targets']
pending={n for n in targets if n not in last or last[n]['sha256']!=plan['sha256'][n] or n in plan.get('retry_modules',[])};done=set()
while pending:
    ready=sorted(n for n in pending if not (set(plan['graph'][n])&pending))
    if not ready:raise RuntimeError('cycle')
    n=ready[0];compile_one(n);pending.remove(n);done.add(n)
if not sys.argv[1:]:
    assert not any(r['module']=='AspisRRKSC5Final' for r in state['attempts'])
    compile_one('AspisRRKSC5Final',True)
state.update(status='complete',wall_seconds=time.time()-state['started']);save()
