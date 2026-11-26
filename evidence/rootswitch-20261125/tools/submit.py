#!/usr/bin/env python3
"""Export committed source and reconstruct the scratch overlay before launch."""
import argparse, csv, hashlib, pathlib, shlex, shutil, subprocess, tempfile
p=argparse.ArgumentParser();p.add_argument('endpoint');a=p.parse_args()
E=pathlib.Path('evidence/rootswitch-20261125')
assert subprocess.check_output(['git','branch','--show-current'],text=True).strip()=='codex/pv-rootswitch-20261125'
assert not subprocess.check_output(['git','diff','HEAD','--',str(E),*['lean/'+m+'.lean' for m in ['ComposeWidths35P','ComposeSeparation34P','AspisPrivacyCertificate56aP']],
    'evidence/pv-pmodel-20261118/lean/HonestPreludeJoin.lean']), 'commit sources/tools first'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
stage=pathlib.Path(tempfile.mkdtemp(prefix='rootswitch-export-'))/'lane'
subprocess.run(['python3',str(E/'tools/prepare.py'),'--revision',rev,'--stage',str(stage)],check=True)
for n in ['tools','lean']:
    (stage/n).mkdir()
    names=subprocess.check_output(['git','ls-tree','-r','--name-only',rev,'--',str(E/n)],text=True).splitlines()
    for name in names:
        dest=stage/n/pathlib.Path(name).name
        dest.write_bytes(subprocess.check_output(['git','show',rev+':'+name]))
for n in ['MANIFEST.tsv','ORDER.tsv','HEADLINES-BEFORE.tsv']:
    (stage/n).write_bytes(subprocess.check_output(['git','show',rev+':'+str(E/n)]))
for n in ['MANIFEST.tsv','ORDER.tsv']:
    assert (stage/n).read_bytes()==(E/n).read_bytes(), 'preparation metadata drift'
(stage/'receipts').mkdir();(stage/'objects').mkdir()
(stage/'SOURCE_REVISION').write_text(rev+'\n')
# Every non-cone object is used by reference. Check its accepted source receipt
# at submission; no cache is copied or modified.
cmd='''export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c 'set -eu; test ! -e "$W"; test "$(df -Pk "$HOME/project-offloads" | awk "NR==2 {print \\$4}")" -ge 67108864; mkdir "$W"; tar -xf - -C "$W"; python3 "$W/tools/preflight.py"; nohup bash "$W/tools/launch.sh" > "$W/initial-launcher" 2>&1 < /dev/null &' '''
tar=subprocess.Popen(['tar','-cf','-','-C',str(stage),'.'],stdout=subprocess.PIPE)
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stdin=tar.stdout,capture_output=True,text=True)
tar.stdout.close();rc=tar.wait()
out=r.stdout+r.stderr
for part in [a.endpoint,*a.endpoint.split('@')]:out=out.replace(part,'BUILD_ID')
assert r.returncode==0 and rc==0,(r.returncode,rc,out)
print('submitted committed source',rev,flush=True)
