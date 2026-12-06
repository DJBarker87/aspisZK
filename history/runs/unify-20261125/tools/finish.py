#!/usr/bin/env python3
"""Finish evidence once a named retained-object walk has compiled every source."""
import argparse,csv,hashlib,json,pathlib,re,shlex,subprocess,tempfile,time
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('checker');p.add_argument('mirror');p.add_argument('--label',default='u1-resume');a=p.parse_args()
assert re.fullmatch(r'[A-Za-z0-9_-]+',a.label)
e=pathlib.Path('evidence/unify-20261125');lane='project-offloads/codex-pv-unify-20261125'
def local(*args):return subprocess.check_output(list(args),text=True)
def table(name):return list(csv.DictReader((e/name).open(),delimiter='\t'))
def ssh(command,input=None):
 return subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,command],input=input,stderr=subprocess.DEVNULL)
def scope(command):
 return 'export W="$HOME/'+lane+'"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '+command
def portable(paths):
 for path in paths:
  s=pathlib.Path(path).read_text()
  assert not any(x in s for x in [a.endpoint,*a.endpoint.split('@'),'/'+'home/','/'+'Users/']),path
def commit(message):
 subprocess.run(['git','add',str(e)],check=True)
 paths=local('git','diff','--cached','--name-only').splitlines();portable(paths)
 if paths:subprocess.run(['git','commit','-m','Unify: '+message+'; Tool record, nothing proved'],check=True)
def record_unmeasured_audits():
 forks=table('FORKS.tsv');before={r['headline']:r for r in table('HEADLINES-BEFORE.tsv')};failures={r['module']:r for r in table('FAILURES.tsv')}
 for r in table('HEADLINES-AFTER.tsv'):
  if r['status']=='measured':continue
  target='UnifyAudit_'+r['module'].replace('.','_');failure=failures.get(target)
  diagnostic=failure['diagnostic'] if failure else 'No successful individual audit receipt; inspect retained controller state.'
  status='FORK; headline audit unmeasured; '+target
  if not any(x['module']==r['module'] and x['declaration']==r['headline'] and x['status']==status for x in forks):
   forks.append(dict(module=r['module'],environment=r['environment'],declaration=r['headline'],privacy_text=before[r['headline']]['header'],selected_text=diagnostic,status=status))
 with (e/'FORKS.tsv').open('w') as f:
  writer=csv.DictWriter(f,list(forks[0]),delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(forks)
subprocess.run(['python3',str(e/'tools/stop_collector.py')],check=True)
status=json.loads(ssh(scope('python3 "$W/tools/status.py" DONE-'+a.label)))
assert status['done'] and not status['pending'],'walk is not finished/fully acknowledged; resume the existing collector'
manifest={r['module']:r for r in table('MANIFEST.tsv')};latest={r['target']:r for r in table('LEDGER.tsv')}
assert all(m in latest and latest[m]['exit']=='0' and latest[m]['source_sha256']==r['sha256'] for m,r in manifest.items()),'some project sources failed or remain blocked; inspect and process authorized repairs first'
assert not local('git','status','--porcelain').strip(),'commit pending source/evidence before finalization'
revision=local('git','rev-parse','HEAD').strip()
paths=[str(e/'tools'/f) for f in ['deps_delta.py','deps_delta.sh','resume_metadata.py','deps_query.py']]+[str(e/'CODEC-DEPENDENCIES.tsv')]
archive=subprocess.check_output(['git','archive',revision,*paths])
ssh(scope('tar -xf - -C "$W" --strip-components=2'),archive)
baseline={r['module']:r for r in table('CODEC-DEPENDENCIES.tsv') if r['environment']=='selected'}
changed=[m for m,r in manifest.items() if m not in baseline or baseline[m]['sha256']!=r['sha256']]
with tempfile.TemporaryDirectory(prefix='pv-unify-finish-') as tmp:
 tmp=pathlib.Path(tmp)
 if changed:
  run='final-deps-'+revision[:12]
  env='export W="$HOME/'+lane+'" LIB_ROOT="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean" QUERY_RUN='+run+' QUERY_REVISION='+revision+'; '
  ssh(env+'nohup bash "$W/tools/deps_delta.sh" > "$W/'+run+'-launcher" 2>&1 < /dev/null &')
  while True:
   status=json.loads(ssh(scope('python3 "$W/tools/status.py" DONE-'+a.label)))
   result=next((r for r in status['pending'] if r['run']==run),None)
   if result:break
   time.sleep(5)
  subprocess.run(['python3',str(e/'tools/stop_collector.py'),'--clear'],check=True)
  subprocess.run(['python3',str(e/'tools/collect.py'),a.endpoint,'--once','--target','CODEC_SELECTED_DEPS','--done-marker','DONE-'+a.label],check=True)
  subprocess.run(['python3',str(e/'tools/stop_collector.py')],check=True)
  assert result['exit']==0,('changed-source dependency query failed',run)
  data=tmp/'delta.json';data.write_bytes(ssh(scope('cat "$W/receipts/'+run+'/imports.json"')))
  subprocess.run(['python3',str(e/'tools/deps_delta.py'),'merge',str(data)],check=True)
 metadata=json.loads(ssh('export RESUME_LABEL='+a.label+' METADATA_REVISION='+revision+'; '+scope('python3 "$W/tools/resume_metadata.py"')))
 ledger=table('LEDGER.tsv');runs={r['run'] for r in ledger};fields=list(ledger[0])
 for key in ['controller','receipt']:
  if metadata[key]['run'] not in runs:ledger.append({k:metadata[key][k] for k in fields})
 with (e/'LEDGER.tsv').open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(ledger)
 subprocess.run(['python3',str(e/'tools/fetch_audits.py'),a.endpoint,str(tmp/'audits')],check=True)
 subprocess.run(['python3',str(e/'tools/after.py'),str(tmp/'audits'),'--partial'],check=True)
 record_unmeasured_audits()
 subprocess.run(['python3',str(e/'tools/continuation_tables.py')],check=True)
 subprocess.run(['python3',str(e/'tools/repair_invariants.py')],check=True)
 commit('record complete walk resources and headline measurements')
 revision=local('git','rev-parse','HEAD').strip();closure=table('CLOSURE.tsv')[0]
 if local('git','diff','--name-only',closure['source_revision'],revision,'--','*.lean').strip():
  subprocess.run(['python3',str(e/'tools/closure_record.py'),a.checker,'--revision',revision],check=True)
  commit('record final repaired-source closure check')
 revision=local('git','rev-parse','HEAD').strip()
 subprocess.run(['python3',str(e/'tools/ruled_result.py'),'--revision',revision,'--final','--mirror',a.mirror],check=True)
 with (e/'PROGRESS.md').open('a') as f:
  measured=sum(r['status']=='measured' for r in table('HEADLINES-AFTER.tsv'))
  f.write('\nFinal ruled continuation source walk complete: all manifest modules have accepted, committed receipts; '+str(measured)+'/21 headlines have a measured audit; remaining rows, if any, are explicit forks;  the final repaired-source closure check and selection actions are recorded. Three codec theorem-name forks remain under U4. No unchanged successful compile or unchanged closure check was repeated. Final report and its mirror match. All host objects and keys are retained.\n')
 commit('deliver unified build and final headline comparisons')
 print('Final report committed; retained objects:',metadata['objects'],'free bytes:',metadata['free_bytes'])
