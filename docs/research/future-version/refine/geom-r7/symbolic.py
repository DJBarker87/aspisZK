import pathlib,json,hashlib,subprocess,os,time,collections
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'p0/geom'; R=D/'r7'
m=json.loads((R/'manifest.json').read_text());env=os.environ.copy();env['LEAN_PATH']=str(D/'objs')+':'+(W/'p0/lead/lean_path_verifier_bind.txt').read_text().strip();env['FV_CAP_G']='8'
def run(n,source,output):
 attempt='GEOM-r7-'+n.lower()+'-'+str(time.time_ns())
 while (W/'p0/HOLD').exists():
  print('HOLD '+n,flush=True);time.sleep(180)
 h=hashlib.sha256(source.read_bytes()).hexdigest()
 argv=['bash',str(W/'fv_slot.sh'),attempt,'180','/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-M7000','-DElab.async=false','-o',str(output)+'.new',str(source)]
 print('START '+n+' '+attempt,flush=True)
 rc=subprocess.call(argv,env=env)
 receipt=W/'receipts'/attempt
 for name,val in [('source-sha256',h+'\n'),('source-revision',m['source_revision']+'\n'),('lean-path',env['LEAN_PATH']+'\n')]:
  (receipt/name).write_text(val)
 with (R/'attempts.jsonl').open('a') as f:f.write(json.dumps({'module':n,'attempt':attempt,'source_sha256':h,'source_revision':m['source_revision'],'lean_path':env['LEAN_PATH'],'driver_exit':rc})+'\n')
 if rc==75:return run(n,source,output)
 if rc:raise SystemExit(rc)
 if output.exists() or output.is_symlink():output.rename(D/'quarantine'/(output.name+'-'+attempt))
 pathlib.Path(str(output)+'.new').rename(output)

m['source_revision']='a50327f9e2f8db76f9c750c001ae66635dfb5118'
run('AspisSecondCoefficientsArithmetic-symbolic',D/"src/AspisSecondCoefficientsArithmetic.lean",D/"objs/AspisSecondCoefficientsArithmetic.olean")
run('AspisSecondCoefficientsStep-symbolic',D/"src/AspisSecondCoefficientsStep.lean",D/"objs/AspisSecondCoefficientsStep.olean")
run('AspisGeomRound6Audit-symbolic',D/"src/AspisGeomRound6Audit.lean",D/"objs/AspisGeomRound6Audit.olean")
(R/"DONE-symbolic").write_text("success\n")
