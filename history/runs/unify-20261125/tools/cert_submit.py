#!/usr/bin/env python3
"""Submit only committed source through git archive; no object copying."""
import argparse,csv,pathlib,shlex,subprocess
p=argparse.ArgumentParser();p.add_argument('endpoint');a=p.parse_args();e=pathlib.Path('evidence/unify-20261125')
assert subprocess.check_output(['git','branch','--show-current'],text=True).strip()=='codex/pv-unify-20261125'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
paths=[str(e/'tools'),str(e/'lean'),str(e/'MANIFEST-cert.tsv'),str(e/'MANIFEST-cert-prereqs.tsv'),str(e/'ORDER-cert.tsv'),str(e/'ROOTS-cert.tsv'),str(e/'VALIDATION-cert.json')]
for name in ['MANIFEST-cert.tsv','MANIFEST-cert-prereqs.tsv']:
 paths.extend(r['source_path'] for r in csv.DictReader((e/name).open(),delimiter='\t'))
assert not subprocess.check_output(['git','diff','HEAD','--',*paths]),'commit sources first'
cmd='''export W="$HOME/project-offloads/codex-pv-unify-cert-20261125"; export BASE_OBJECTS="$HOME/project-offloads/codex-pv-unify-20261125/objects"; export CERT_REVISION=@REV@; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c 'set -eu; test ! -e "$W"; test "$(df -Pk "$BASE_OBJECTS" | awk "NR==2 {print \\$4}")" -ge 65011712; mkdir "$W"; tar -xf - -C "$W"; python3 "$W/repo/evidence/unify-20261125/tools/cert_host_stage.py"; nohup bash "$W/tools/cert_launch.sh" > "$W/cert-launcher" 2>&1 < /dev/null &'
'''.replace('@REV@',shlex.quote(rev))
archive=subprocess.Popen(['git','archive','--format=tar','--prefix=repo/',rev,*dict.fromkeys(paths)],stdout=subprocess.PIPE)
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stdin=archive.stdout,capture_output=True,text=True);archive.stdout.close();rc=archive.wait()
out=(r.stdout+r.stderr).replace(a.endpoint,'BUILD_USER@BUILD_HOST')
for part in a.endpoint.split('@'):out=out.replace(part,'BUILD_ID')
assert r.returncode==0 and rc==0,(r.returncode,rc,out)
print(out.strip());print('submitted source revision',rev)
