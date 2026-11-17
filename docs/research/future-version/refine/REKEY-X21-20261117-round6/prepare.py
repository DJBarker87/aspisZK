from pathlib import Path
import json,re,hashlib,subprocess,tarfile
R=Path('docs/research/future-version/refine/REKEY-X21-20261117-round6');L=Path('docs/research/future-version/lean/refine')
a=json.load(open(R.parent/'REKEY-X21-20261117-round3/FAILURE-DEPENDENCIES.json'))
selected={r['module'] for r in a if r['only_remaining_blocker_fixed_ids'] or r['other_excluded_state_dependencies']}|{'AspisPaymentRound18Audit'}
assert len(selected)==39,len(selected)
g={str(p.relative_to(L))[:-5].replace('/','.'):re.findall(r'^import\s+(\S+)',p.read_text(),re.M) for p in L.rglob('*.lean')}
def closure(m):
 seen=set();todo=[m]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo+=g.get(n,[])
 return seen
blocked={m: 'BLOCKED-ON-STATE: other lead must recompile AspisStateTerminalBounds9 against repaired FixedIds first' for m in sorted(selected) if 'AspisStateTerminalBounds9' in closure(m)}
order=[];todo=selected-set(blocked)
while todo:
 ready=sorted(m for m in todo if not set(g[m])&todo);assert ready
 n=ready[0];order.append(n);todo.remove(n)
mods={m:{'source_sha256':hashlib.sha256((L/(m.replace('.','/')+'.lean')).read_bytes()).hexdigest(),'imports':g[m]} for m in selected}
p=dict(revision=subprocess.check_output(['git','rev-parse','HEAD']).decode().strip(),order=order,blocked=blocked,modules=mods,graph=g,selected=sorted(selected),rationale='Explicit Round 6 replay of 13 STATE-waiting modules plus 25 FixedIds-only dependants and Round18Audit; previous passing Round5b receipts remain historical')
(R/'PLAN.json').write_text(json.dumps(p,indent=2)+'\n')
with tarfile.open('/tmp/rekey-r6-sources.tar.gz','w:gz') as tar:
 for m in selected:tar.add(L/(m.replace('.','/')+'.lean'),arcname=m.replace('.','/')+'.lean')
s=Path('docs/research/future-version/refine/REKEY-X21-20261117-round5b/r5l-RUNNER.py').read_text().replace('r5l','r6')
s=s.replace("lp=str(out)+':'+str(W/'state-rekey/objs-x21')+':'+base", "lp=str(W/'state-rekey/objs-x21')+':'+str(out)+':'+base")
s=s.replace("r5l", "r6")
s=s.replace("dest.parent.mkdir(parents=True,exist_ok=True)","dest.parent.mkdir(parents=True,exist_ok=True)\n # Retain previous outputs in unique quarantine before replacement.\n old=Q/('r6-previous-'+str(i)+'-'+str(time.time_ns()));old.mkdir()\n for f in dest.parent.glob(dest.name+'*'):f.rename(old/f.name)")
(R/'RUNNER.py').write_text(s)
print('selected',len(selected),'compile',len(order),'blocked',blocked,'order',order)
