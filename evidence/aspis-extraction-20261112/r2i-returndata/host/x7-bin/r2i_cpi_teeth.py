#!/usr/bin/env python3
"""Status: target not yet established. Plant a missing new CPI before gate (v)'s
real Pool run. The frozen reference and accepted sequences are unchanged.
"""
import os,shutil,subprocess,sys,tempfile
from pathlib import Path
b=Path(__file__).resolve().parent;raw,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
plant=out/'missing-new-cpi';plant.mkdir()
for f in raw.glob('*.lean'):shutil.copyfile(f,plant/f.name)
p=plant/'Funs.lean';s=p.read_text();token='PairForestVerifierRuntimeV1Inst.invoke_for_return_data_v1';assert s.count(token)==1
new=plant/'Funs.lean.new';new.write_text(s.replace(token,'PairForestVerifierRuntimeV1Inst.r2i_planted_missing_cpi'));os.replace(new,p)
cmd=[sys.executable,'-I',str(b/'fv_emit_gate_writeorder_seq.py'),str(b/'fv_emit_cfg_pool.json'),str(plant),str(b/'fv_emit_writeorder_ref_pool_3d700effcab.json')]
r=subprocess.run(cmd,capture_output=True,text=True);(out/'missing-new-cpi.txt').write_text(r.stdout+r.stderr)
assert r.returncode==1 and 'gate (v)' in r.stdout and ': FAIL' in r.stdout and 'CALL program=selected_verifier data0=request_bytes writes=[]' in r.stdout and 'Traceback' not in r.stderr,(r.returncode,r.stdout[-1000:],r.stderr)
print('Status: target not yet established');print('new combined CPI removed: rejected by unchanged frozen CALL sequence')
print('gate (R2I-CPI teeth): pass')
