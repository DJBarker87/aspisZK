#!/usr/bin/env python3
"""Read selected focused receipts; redact host paths before displaying."""
import os,re,subprocess,sys
labels=sys.argv[1:]
assert labels and all(re.fullmatch(r"j[0-9]+",x) for x in labels)
remote="""import pathlib,json,sys
w=pathlib.Path.home()/'project-offloads/codex-pv-v1close'
for label in sys.argv[1:]:
 r=w/'receipts'/label
 print(label, 'DONE' if (r/'DONE').exists() else 'PENDING')
 for name in ('ledger.tsv','failure','output'):
  if (r/name).exists():
   s=(r/name).read_text().replace(str(pathlib.Path.home()),'BUILD_HOME')
   print(s[-20000:])
"""
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
cmd='export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 - '+ ' '.join(labels)
p=subprocess.run(ssh+[cmd],input=remote,capture_output=True,text=True)
print(p.stdout)
raise SystemExit(p.returncode)
