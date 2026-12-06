#!/usr/bin/env python3
"""Inspect the pinned development object sizes in one admitted 2G scope."""
import os, subprocess
remote = '''import pathlib
h=pathlib.Path.home()
for root in ('project-offloads/codex-pv-v1close/objects','project-offloads/unified-20261126/objects'):
 for module in ('V1FieldCard','ComposeCheckZeroSampler','ComposeCheckZeroSparse','ComposeCheckZeroWitness','ComposeFinal52cP'):
  p=h/root/(module+'.olean')
  print(root,module,p.stat().st_size if p.exists() else 'missing')
'''
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
cmd='export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -'
p=subprocess.run(ssh+[cmd],input=remote,capture_output=True,text=True)
print(p.stdout)
print('metadata inspection exit',p.returncode)
