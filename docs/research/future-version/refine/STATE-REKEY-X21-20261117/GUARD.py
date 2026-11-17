from pathlib import Path
import json,subprocess,os,time,hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'state-rekey';p=json.load(open(D/'PREFLIGHT.json'));lp=p['LEAN_PATH']
assert (D/'FINAL.json').exists()
sealed=json.load(open(D/'SEALED-PROGRAMS.json'))
for r in sealed['objects']:
 assert hashlib.sha256(Path(r['path']).read_bytes()).hexdigest()==r['sha256'],r['path']
assert hashlib.sha256((D/'lean_path_pool_bind.txt').read_bytes()).hexdigest()=='f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d'
a=D/'StaleGuard.lean';a.write_text('import AspisPoolFixedIds\n')
attempt='STATEREKEY-stale-excluded-'+str(time.time_ns())
cmd=['/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false',str(a)]
scope=['bash',str(W/'fv_slot.sh'),attempt,'80',*cmd]
rc=subprocess.call(scope,env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});r={p.name:p.read_text() for p in (W/'receipts'/attempt).iterdir() if p.is_file()}
assert rc!=0 and "unknown module prefix 'AspisPoolFixedIds'" in r['stdout.log']
(D/'GUARD.json').write_text(json.dumps({'status':'Status: target not yet established','LEAN_PATH':lp,'attempt':attempt,'command':cmd,'scope_command':scope,'exit':rc,'expected_missing_module':'AspisPoolFixedIds','stale_object_guard_effective':True,'sealed_program_artifacts_verified':len(sealed['objects']),'receipt':r},indent=2)+'\n')
