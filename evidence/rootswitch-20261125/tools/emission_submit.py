#!/usr/bin/env python3
"""Install committed emission sources only after the completed layout walk."""
import argparse,csv,hashlib,pathlib,shlex,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--round',default='emission-initial');a=p.parse_args()
assert a.round.replace('-','').replace('_','').isalnum()
E=pathlib.Path('evidence/rootswitch-20261125')
assert pathlib.Path('/tmp/rootswitch-collector-stop').exists(),'stop local collection before changing the phase'
assert subprocess.check_output(['git','branch','--show-current'],text=True).strip()=='codex/pv-rootswitch-20261125'
assert not subprocess.check_output(['git','diff','HEAD','--',str(E)]),'commit evidence/tools first'
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
def blob(path):return subprocess.check_output(['git','show',rev+':'+str(path)])
stage=pathlib.Path(tempfile.mkdtemp(prefix='rootswitch-emission-export-'))
for name in subprocess.check_output(['git','ls-tree','-r','--name-only',rev,'--',str(E/'tools')],text=True).splitlines():
    dest=stage/'tools'/pathlib.Path(name).name;dest.parent.mkdir(exist_ok=True);dest.write_bytes(blob(name))
for name in ['EMISSION-MANIFEST.tsv','EMISSION-ORDER.tsv','EMISSION-HEADLINES.tsv']:(stage/name).write_bytes(blob(E/name))
rows=list(csv.DictReader((stage/'EMISSION-MANIFEST.tsv').open(),delimiter='\t'))
for r in rows:
    if not r['module'].startswith('ProverAspis.'):continue
    b=blob(r['tip_path']);assert hashlib.sha256(b).hexdigest()==r['sha256']
    dest=stage/r['host_source'];dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
(stage/'EMISSION_SOURCE_REVISION').write_text(rev+'\n')
remote='''import csv,hashlib,json,os,pathlib
w=pathlib.Path(os.environ['W']);revision=os.environ['REV'];s=w/'emission-revisions'/revision
assert (w/'DONE').exists(),'layout first pass not complete'
assert not (w/'DONE-emission').exists(),'emission walk already complete'
for d in pathlib.Path('/proc').iterdir():
 if not d.name.isdigit():continue
 try:cmd=[x.decode() for x in (d/'cmdline').read_bytes().split(b'\\0') if x]
 except (FileNotFoundError,PermissionError):continue
 assert not any(x==str(w/'tools'/n) for n in ['controller.py','emission_controller.py'] for x in cmd),'controller active'
 assert not any(x in ['--root='+str(w/'src'),'--root='+str(w/'emission-src')] for x in cmd),'lane Lean active'
rows=list(csv.DictReader((s/'EMISSION-MANIFEST.tsv').open(),delimiter='\\t'))
for r in rows:
 p=s/r['host_source'] if r['module'].startswith('ProverAspis.') else w/r['host_source']
 assert hashlib.sha256(p.read_bytes()).hexdigest()==r['sha256'],('source drift',r['module'])
assert not (w/'emission-src').exists(),'emission source already installed; use a barrier continuation'
(w/'emission-src').mkdir();(w/'objects-emission').mkdir()
for p in s.rglob('*'):
 if p.is_file():
  rel=p.relative_to(s);dest=w/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(p.read_bytes())
(w/'EMISSION-RUN-STATUS').write_text('active'+chr(10))
'''
prefix='export W="$HOME/project-offloads/rootswitch"; export REV='+shlex.quote(rev)+'; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '
script='set -eu; test "$(df -Pk "$W" | awk \'NR==2 {print $4}\')" -ge 67108864; mkdir -p "$W/emission-revisions/$REV"; tar -xf - -C "$W/emission-revisions/$REV"; python3 -c '+shlex.quote(remote)+'; nohup env ROOTSWITCH_EMISSION_ROUND='+shlex.quote(a.round)+' bash "$W/tools/emission_launch.sh" > "$W/'+a.round+'-launcher" 2>&1 < /dev/null &'
tar=subprocess.Popen(['tar','-cf','-','-C',str(stage),'.'],stdout=subprocess.PIPE)
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,prefix+'bash -c '+shlex.quote(script)],stdin=tar.stdout,capture_output=True,text=True)
tar.stdout.close();rc=tar.wait()
out=r.stdout+r.stderr
for part in [a.endpoint,*a.endpoint.split('@')]:out=out.replace(part,'BUILD_ID')
assert r.returncode==0 and rc==0,(r.returncode,rc,out)
print('submitted committed item-29 emission overlay',rev)
