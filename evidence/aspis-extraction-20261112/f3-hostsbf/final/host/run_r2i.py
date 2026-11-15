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
env['F3_POOL_INS']=str(elf('F3F-pins-1','aspis_pool.so'))
run(['python3',f/'bin/recover_r2i.py'])
for group,dep,ins,host in [('aspis','F3F-vaspis-dep-1','F3F-vaspis-ins-1','F3F-vaspis-host-1'),('pin2','F3F-vdep-2','F3F-vins-1','F3F-vhost-1')]:
 manifest=f/'specs-r2i'/(group+'.json')
 if not json.loads(manifest.read_text()): continue
 d=r/('replay-r2i-'+group);d.mkdir()
 run([f/'out/F3F-ptools-1/f3_specs',manifest,elf('F3F-pdep-1','aspis_pool.so'),elf(ins,'aspis_r1_cost_probe_program.so'),elf(dep,'aspis_r1_cost_probe_program.so'),'unused',d/'sbf'])
 with (d/'host.txt').open('w') as out:run([f/'out'/host/'f3_host',d/'sbf/inputs.txt'],out)
 compare('replay-r2i-'+group,'f3_compare.py','F3D')
