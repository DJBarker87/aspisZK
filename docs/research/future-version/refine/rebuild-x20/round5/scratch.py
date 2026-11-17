#!/usr/bin/env python3
"""Explicit post-replay jobs; one admitted scope at a time, no proof adaptation.
Run on the host after the replay finishes. --only accepts external, candidate,
or zerocheck for an independently requested reproduction in a new attempt.
"""
from pathlib import Path
import os,time,json,subprocess,hashlib,argparse
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round5';T=Path('/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean')
p=argparse.ArgumentParser();p.add_argument('--wait',action='store_true');p.add_argument('--only',choices=['external','candidate','zerocheck']);p.add_argument('--defer-candidate',action='store_true');args=p.parse_args()
plan=json.loads((D/'plan.json').read_text());expected=sum(map(len,plan['orders'].values()))
while True:
 data=json.loads((D/'results.json').read_text())
 if len(data['results'])==expected:break
 if not args.wait:raise RuntimeError('replay is incomplete; no concurrent compile permitted')
 print('WAIT_REPLAY',len(data['results']),expected,flush=True);time.sleep(60)
while (D/'delta/plan.json').exists():
 delta=json.loads((D/'delta/plan.json').read_text())
 if (D/'delta/results.json').exists() and len(json.loads((D/'delta/results.json').read_text())['results'])==len(delta['delta_order']):break
 if not args.wait:raise RuntimeError('delta replay is incomplete; no concurrent compile permitted')
 print('WAIT_DELTA',flush=True);time.sleep(60)
accepted=(W/'x20/joint-lean-path.txt').read_text().strip();S=D/'scratch';(S/'src').mkdir(parents=True,exist_ok=True);(S/'out').mkdir(exist_ok=True)
results=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def atomic(p,b):q=p.with_name(p.name+'.new');q.write_bytes(b);q.replace(p)
def compile_one(name,src,out,lp,kind):
 while (W/'p0/HOLD').exists():print('HOLD',name,flush=True);time.sleep(180)
 attempt='REBUILD-X20-R5-'+kind+'-'+str(time.time_ns());cmd=[str(T),'-j1','-M7000','-DElab.async=false','-R',str(src.parents[1] if name.startswith('R0P.') else S/'src'),'-o',str(out),str(src)]
 out.parent.mkdir(parents=True,exist_ok=True)
 r=dict(module=name,source=str(src),source_sha256=sha(src.read_bytes()),source_revision=plan['revision'],output=str(out),LEAN_PATH=lp,command=cmd,attempt=attempt,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
 print('START',name,attempt,flush=True)
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp})
 receipt=W/'receipts'/attempt;r.update(exit=rc,receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()})
 if rc==0:r['object_sha256']=sha(out.read_bytes())
 results.append(r);atomic(S/('results-'+kind+'-'+str(time.time_ns())+'.json'),(json.dumps(r,indent=2)+'\n').encode());print('END',name,rc,flush=True)
 return r
if args.only in [None,'zerocheck']:
 # Recover the old pure-object axiom baseline before replacing its reference.
 old=D/'bound/out/R0P/Zerocheck.olean'
 assert old.is_symlink() and sha(old.read_bytes())=='cab3051fbda1a159f07c9a8dc2aae2aac418548e9440592a727e5a4d4cfe36ba'
 code='''import R0P.Zerocheck
import Lean.Util.CollectAxioms
open Lean Elab Command
#print axioms R0P.Sumcheck.bsum_eq_bsumB
#print axioms R0P.Sumcheck.bsumB_eqw
#print axioms R0P.Sumcheck.compose
run_cmd do
  for n in [`R0P.Sumcheck.bsum_eq_bsumB, `R0P.Sumcheck.bsumB_eqw, `R0P.Sumcheck.compose] do
    let axes ← collectAxioms n
    logInfo m!"OLD_ZEROCHECK_AXIOMS {Json.compress (Json.mkObj [("name", toJson n.toString), ("axioms", toJson (axes.toList.map Name.toString))])}"
'''
 src=S/'src/OldZerocheckAxioms.lean';atomic(src,code.encode())
 r=compile_one('OldZerocheckAxioms',src,S/'out/OldZerocheckAxioms.olean',str(S/'out')+':'+(D/'bound/lean_path_model.txt').read_text().strip(),'old-zerocheck-axioms')
 r['input_object_sha256']=sha(old.read_bytes())
 r['baseline_provenance']='Retained x6 Aeneas-free object; hash equals the committed x6 object manifest. Newly recovered audit, not a historical environment receipt.'
 # Explicit requested rerun, replacing only this job's read-only reference link.
 out=D/'bound/out/R0P/Zerocheck.olean';assert out.is_symlink(),str(out)
 q=D/'quarantine';q.mkdir(exist_ok=True);out.rename(q/('Zerocheck.reference-'+str(time.time_ns())+'.olean'))
 compile_one('R0P.Zerocheck',D/'bound/src/R0P/Zerocheck.lean',out,(D/'bound/lean_path_model.txt').read_text().strip(),'zerocheck')
if args.only in [None,'external']:
 b=(D/'ExternalTypeAudit.lean.txt').read_bytes();src=S/'src/ExternalTypeAudit.lean';atomic(src,b)
 compile_one('ExternalTypeAudit',src,S/'out/ExternalTypeAudit.olean',str(S/'out')+':'+accepted,'external')
if args.only in [None,'candidate'] and not args.defer_candidate:
 b=(D/'CoreArraySliceOps_sliceArrayEq_x20.lean.txt').read_bytes();assert sha(b)=='1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56'
 src=S/'src/CoreArraySliceOps_sliceArrayEq_x20.lean';atomic(src,b)
 compile_one('CoreArraySliceOps_sliceArrayEq_x20',src,S/'out/CoreArraySliceOps_sliceArrayEq_x20.olean',str(S/'out')+':'+accepted,'candidate')
atomic(S/('batch-'+str(time.time_ns())+'.json'),(json.dumps(results,indent=2)+'\n').encode());print('DONE',flush=True)
