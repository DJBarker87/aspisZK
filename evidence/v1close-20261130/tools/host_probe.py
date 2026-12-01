#!/usr/bin/env python3
"""Serialized focused host target; raw output stays in the host lane."""
import csv, hashlib, json, os, pathlib, re, shutil, subprocess, sys
H=pathlib.Path.home()
W=H/'project-offloads/codex-pv-v1close'
revision,label,module=sys.argv[1:4]
T=W/revision/'tree'
E=T/'evidence/v1close-20261130'
receipt=W/'receipts'/label
receipt.mkdir(parents=True)
objects=W/'objects'; objects.mkdir(exist_ok=True)
LIB=H/'project-offloads/future-version-20261111/x3/aeneas-src/backends/lean'
env=dict(os.environ,PATH=str(H/'.elan/bin')+':'+os.environ['PATH'],ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2',STREAMB_CAP_G='6')
paths=[objects,H/'project-offloads/codex-pv-audit/objects',H/'project-offloads/unified-20261126/objects']
paths[2:2] = [H/r['host_relative']/'receipts' for r in json.loads((E/'CARRIERS-REUSED-LEDGER.json').read_text())]
paths += [q for p in ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib') if (q := LIB/'.lake/packages'/p/'.lake/build/lib/lean').is_dir()]
paths += [H/'project-offloads/future-version-20261111/x20/aeneas-objs']
try:
 if any(not p.is_dir() for p in paths): raise RuntimeError('object directory unavailable: '+','.join(str(p.relative_to(H)) for p in paths if not p.is_dir()))
 if shutil.disk_usage(W).free < 64*1024**3: raise RuntimeError('free disk below 64 GiB')
 subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,check=True,stdout=(receipt/'admission').open('w'),stderr=subprocess.STDOUT)
 if shutil.disk_usage(W).free < 64*1024**3: raise RuntimeError('free disk below 64 GiB after admission')
 # The shared admission script permits overcommit; repository policy does not.
 reserved=0
 for mode in ([],['--user']):
  units=subprocess.check_output(['systemctl',*mode,'list-units','--type=scope','--state=running','--no-legend'],text=True)
  for line in units.splitlines():
   unit=line.split()[0]
   if unit.startswith(('session-','init.scope','docker-','machine-')): continue
   value=subprocess.check_output(['systemctl',*mode,'show','-p','MemoryMax','--value',unit],text=True).strip()
   reserved += int(value) if value.isdecimal() else 8*1024**3
 memtotal=int(re.search(r'MemTotal:\s+(\d+)',pathlib.Path('/proc/meminfo').read_text())[1])*1024
 (receipt/'reservation').write_text(json.dumps({'reserved_bytes':reserved,'memtotal_bytes':memtotal,'requested_bytes':6*1024**3})+'\n')
 if reserved+6*1024**3 > memtotal-12*1024**3:
  raise RuntimeError('aggregate MemoryMax reservations would leave less than 12 GiB for OS/control')

 source=E/'lean'/(module+'.lean')
 digest=hashlib.sha256(source.read_bytes()).hexdigest()
 cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=5G','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(receipt/'time'),'timeout','-k','5s','120s','lake','env','env','LEAN_PATH='+os.pathsep.join(map(str,paths)),'lean','--root='+str(E/'lean'),'-j1','-M5000','-DElab.async=false','-o',str(objects/(module+'.olean')),str(source)]
 with (receipt/'output').open('w') as f: rc=subprocess.run(cmd,cwd=LIB,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 stats=(receipt/'time').read_text().strip().splitlines()[-1].split('\t')
 with (receipt/'ledger.tsv').open('w') as f:
  writer=csv.writer(f,delimiter='\t',lineterminator='\n')
  writer.writerow(('run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'))
  writer.writerow((label,'evidence/v1close-20261130/lean/'+module+'.lean',rc,*stats,revision,digest))
 (receipt/'exit').write_text(str(rc)+'\n')
except Exception as ex:
 (receipt/'failure').write_text(str(ex)+'\n')
 (receipt/'exit').write_text('94\n')
finally: (receipt/'DONE').touch()
