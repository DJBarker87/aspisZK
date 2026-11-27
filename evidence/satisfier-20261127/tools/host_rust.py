#!/usr/bin/env python3
"""Optimized, capped fixture export; raw output stays in this host lane."""
import csv,hashlib,os,pathlib,shutil,subprocess,sys
H=pathlib.Path.home();W=H/'project-offloads/satisfier-20261127'
rev,label,mode=sys.argv[1:4]
assert mode in ('export','proof','check')
T=W/rev/'tree'; E=T/'evidence/satisfier-20261127'; R=W/'receipts'/label
R.mkdir(parents=True)
env=dict(os.environ,PATH=str(H/'.cargo/bin')+':'+os.environ['PATH'],STREAMB_CAP_G='4',CARGO_TARGET_DIR=str(W/'rust-target'),RUSTUP_TOOLCHAIN='1.94.1')
try:
 if shutil.disk_usage(W).free<62*1024**3: raise RuntimeError('free disk below 62 GiB')
 with (R/'admission').open('w') as f: subprocess.run([str(H/'streamb-slots/turn.sh')],env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 if shutil.disk_usage(W).free<62*1024**3: raise RuntimeError('free disk below 62 GiB after admission')
 # This label is immutable; no old export or key is removed.
 base_rev=(E/'RUST-DEPS-REV.txt').read_text().strip()
 B=W/base_rev/'tree'; BE=B/'evidence/satisfier-20261127'
 for row in csv.DictReader((E/'RUST-SOURCES.tsv').open(),delimiter='\t'):
  if hashlib.sha256((B/row['source_path']).read_bytes()).hexdigest()!=row['sha256']:
   raise RuntimeError('pinned dependency source mismatch: '+row['source_path'])
 for row in csv.DictReader((E/'RUST-VENDOR.tsv').open(),delimiter='\t'):
  if hashlib.sha256((B/row['build_path']).read_bytes()).hexdigest()!=row['sha256']:
   raise RuntimeError('pinned recovered dependency mismatch: '+row['build_path'])
 # Reuse compiled dependencies at their original package paths. Only this
 # lane's authored generator files change; pinned workspace crates stay read-only.
 for part in ('Cargo.toml','src/main.rs'):
  dest=BE/'gen'/part
  dest.write_bytes((E/'gen'/part).read_bytes())
 if (E/'gen/Cargo.lock').exists():
  (BE/'gen/Cargo.lock').write_bytes((E/'gen/Cargo.lock').read_bytes())
 out=W/'exports'/label
 args=['--check',str(W/'exports'/sys.argv[4])] if mode=='check' else [str(out),rev]+(['--proof'] if mode=='proof' else [])
 cmd=['systemd-run','--user','--scope','--expand-environment=no','-p','MemoryHigh=3G','-p','MemoryMax=4G','-p','MemorySwapMax=0','/usr/bin/time','-f','%e\t%M\t%W','-o',str(R/'time'),'timeout','-k','5s','1800s','cargo','run','--release','--locked','--offline','-j','1','--manifest-path',str(BE/'gen/Cargo.toml'),'--',*args]
 with (R/'output').open('w') as f: rc=subprocess.run(cmd,cwd=B,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 stats=(R/'time').read_text().strip().splitlines()[-1].split('\t')
 sources=sorted((E/'gen').rglob('*.rs'))+[E/'gen/Cargo.toml']
 digest=hashlib.sha256(b''.join(str(p.relative_to(T)).encode()+b'\0'+p.read_bytes()+b'\0' for p in sources)).hexdigest()
 with (R/'ledger.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'));w.writerow((label,'cargo run --release '+mode,rc,*stats,rev,digest))
 (R/'exit').write_text(str(rc)+'\n')
except Exception as ex:
 (R/'failure').write_text(str(ex).replace(str(H),'$BUILD_HOME')+'\n');(R/'exit').write_text('94\n')
finally:(R/'DONE').touch()
