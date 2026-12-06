#!/usr/bin/env python3
"""Upload committed lane sources and launch one receipt-producing focused job.
The remote identity is supplied only by BUILD_SSH, never recorded in files.
"""
import os, pathlib, re, subprocess, sys
label, module = sys.argv[1:3]
assert re.fullmatch(r'j[0-9]+',label) and re.fullmatch(r'[A-Za-z0-9_]+',module)
root=pathlib.Path(__file__).resolve().parents[3]
os.chdir(root)
revision=subprocess.check_output(['git','rev-parse','--short=11','HEAD'],text=True).strip()
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
archive=subprocess.check_output(['git','archive','HEAD','evidence/v1close-20261130'])
setup=f"""export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c 'mkdir -p "$HOME/project-offloads/codex-pv-v1close/{revision}/tree"; tar -xf - -C "$HOME/project-offloads/codex-pv-v1close/{revision}/tree"'"""
p=subprocess.run(ssh+[setup],input=archive,capture_output=True)
print('archive setup exit',p.returncode)
if p.returncode: raise SystemExit(p.returncode)
launch=f'W="$HOME/project-offloads/codex-pv-v1close"; nohup python3 "$W/{revision}/tree/evidence/v1close-20261130/tools/host_probe.py" {revision} {label} {module} >"$W/{label}-launch" 2>&1 < /dev/null &'
p=subprocess.run(ssh+[launch],capture_output=True)
print('launch exit',p.returncode,'revision',revision,'label',label,'target',module)
raise SystemExit(p.returncode)
