# Status: target not yet established
import subprocess,os,json,hashlib
from pathlib import Path
w=Path('/home/dombarker/project-offloads/future-version-20261111'); f=w/'f3f'; r=f/'runs'; r.mkdir(exist_ok=True)
env=dict(os.environ,ASPIS_SOURCE_REVISION='d634ff96a62d499a5d9553e1fef4983efbc4b9ef')
def run(a,stdout=None,expected=0):
 print('COMMAND',*map(str,a),flush=True)
 v=subprocess.run(list(map(str,a)),env=env,stdout=stdout); assert v.returncode==expected,(a,v.returncode,expected)
def elf(a,n):return f/'out'/a/'artifacts'/n
def compare(label,cmp,tag):
 d=r/label
 run(['python3',f/'bin/plant_records.py',d/'host.txt',d/'plant',tag])
 for mode in ['flip','drop']:
  run(['python3',f/'bin'/cmp,d/'sbf/runs.json',d/f'plant-{mode}.txt',d/f'report-{mode}.json'],expected=1)
 run(['python3',f/'bin'/cmp,d/'sbf/runs.json',d/'host.txt',d/'report.json'])
v=elf('F3F-vdep-2','aspis_r1_cost_probe_program.so'); vi=elf('F3F-vins-1','aspis_r1_cost_probe_program.so');p=elf('F3F-pdep-1','aspis_pool.so'); pi=elf('F3F-pins-1','aspis_pool.so')
d=r/'verifier';d.mkdir();run([f/'out/F3F-tools-1/f3_sbf',w/'devnet/PIN2_TRANSACTIONS.json',p,vi,v,w/'f3/runs/4/sample.tsv',d/'sbf'])
with (d/'host.txt').open('w') as out:run([f/'out/F3F-vhost-1/f3_host',d/'sbf/inputs.txt'],out)
compare('verifier','f3_compare.py','F3D')
d=r/'pool';d.mkdir();run([f/'out/F3F-ptools-1/f3_pool_sbf',w/'f3/inputs/aspis',w/'devnet/PIN2_TRANSACTIONS.json',pi,p,w/'out/PL-frz-a/artifacts/aspis_pool.so',v,d/'sbf'])
with (d/'host.txt').open('w') as out:run([f/'out/F3F-phost-1/f3_pool_host',d/'sbf/inputs.txt'],out)
compare('pool','f3_pool_compare.py','F3N')
