from pathlib import Path
import fcntl,json,hashlib,time
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rekey'
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
P=json.load(open(D/'r4b-plan.json'));g=P['graph'];lp=str(D/'objs-x21')+':'+(D/'lean_path_joint.txt').read_text().strip()
program=[]
for f,h in json.load(open(D/'program-objects.json')).items():
 p=W/'x21env/joint/out'/f;assert sha(p)==h;program.append(dict(path=str(p),sha256=h))
rows={}
for name in ['results.json','r2-results.json','r4-results.json','r4b-results.json','r4c-results.json']:
 for r in json.load(open(D/name)):rows[r['module']]=r
checked=[]
for m,r in rows.items():
 p=D/'objs-x21'/(m.replace('.','/')+'.olean')
 if r['exit']==0:
  assert sha(p)==r['object_sha256'],m
  src=D/'src'/(m.replace('.','/')+'.lean');assert sha(src)==r['source_sha256'],m
  checked.append(dict(module=m,source_sha256=sha(src),object_sha256=sha(p),attempt=r['attempt']))
 else:assert not p.exists(),m
for r in json.load(open(D/'r2-reuse.json')):
 for ref in r['references']:
  src=Path(ref['source']);dest=Path(ref['destination']);assert src.stat().st_ino==dest.stat().st_ino==ref['inode'];assert src.stat().st_dev==dest.stat().st_dev==ref['device'];assert sha(dest)==ref['sha256']
seeds={'AspisPaymentCommonAgreement','AspisPaymentPublicAgreement'};reverse=set(seeds)
while True:
 nxt=reverse|{m for m,v in g.items() if reverse.intersection(v)}
 if nxt==reverse:break
 reverse=nxt
assert reverse==set(json.load(open(D/'r4-plan.json'))['order'])
closure=set()
def visit(m):
 if m in closure:return
 closure.add(m)
 for dep in g.get(m,[]):visit(dep)
visit('AspisPaymentRound18Audit')
missing=sorted(m for m in closure if not any((Path(root)/(m.replace('.','/')+'.olean')).exists() for root in lp.split(':')))
# Missing leaves are the actual unavailable prerequisites, rather than modules masked by them.
leaves=sorted(m for m in missing if not set(g.get(m,[])).intersection(missing))
assert leaves==['AspisPoolFixedIds'],leaves
assert not any(m.startswith('AspisState') for m in closure)
r=dict(source_revision=P['revision'],LEAN_PATH=lp,program_objects_verified=program,successful_overlay_objects_and_sources_verified=checked,all_failed_and_STATE_overlay_objects_absent=True,round2_reuse_references_verified=True,reverse_import_closure=sorted(reverse),Round18Audit_transitive_import_closure=sorted(closure),Round18Audit_missing_objects=missing,Round18Audit_only_missing_leaf=leaves,scope='compile-free integrity and import-graph check; not a clean Round18Audit compile',finished_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
for m in json.load(open(D/'plan.json'))['excluded']:assert not (D/'objs-x21'/(m+'.olean')).exists()
q=D/'r4-final-guard.json.new';q.write_text(json.dumps(r,indent=2)+'\n');q.replace(D/'r4-final-guard.json');print('FINAL GUARD PASS',leaves,missing,flush=True)
