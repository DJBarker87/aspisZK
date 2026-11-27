#!/usr/bin/env python3
"""Install a committed privacy repair at a stopped emission receipt barrier."""
import argparse, csv, hashlib, io, pathlib, shlex, subprocess, tarfile
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--module',required=True);p.add_argument('--old-sha',required=True);p.add_argument('--round',required=True);a=p.parse_args()
assert pathlib.Path('/tmp/rootswitch-collector-stop').exists()
assert a.module.replace('_','').isalnum() and a.round.replace('-','').isalnum()
E=pathlib.Path('evidence/rootswitch-20261125'); rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert not subprocess.check_output(['git','diff','HEAD','--',str(E)])
manifest=subprocess.check_output(['git','show',rev+':'+str(E/'EMISSION-MANIFEST.tsv')])
rows=list(csv.DictReader(io.StringIO(manifest.decode()),delimiter='\t')); row=next(r for r in rows if r['module']==a.module)
assert row['rule']=='privacy-only' and row['layout_cone']=='0' and row['host_source']=='src/'+a.module+'.lean'
source=subprocess.check_output(['git','show',rev+':'+row['tip_path']]); assert hashlib.sha256(source).hexdigest()==row['sha256']
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
 for name,data in [('source.lean',source),('EMISSION-MANIFEST.tsv',manifest)]:
  info=tarfile.TarInfo(name);info.size=len(data);t.addfile(info,io.BytesIO(data))
remote='''import hashlib,json,os,pathlib
w=pathlib.Path(os.environ['W']); rev=os.environ['REV']; mod=os.environ['MODULE']; old=os.environ['OLD']; new=os.environ['NEW']; s=w/'repair-revisions'/rev
assert not (w/'DONE-emission').exists()
for d in pathlib.Path('/proc').iterdir():
 if not d.name.isdigit():continue
 try:cmd=[x.decode() for x in (d/'cmdline').read_bytes().split(b'\\0') if x]
 except (FileNotFoundError,PermissionError):continue
 assert not any(x==str(w/'tools'/n) for n in ['controller.py','emission_controller.py'] for x in cmd)
 assert not any(x in ['--root='+str(w/'src'),'--root='+str(w/'emission-src')] for x in cmd)
p=w/'src'/(mod+'.lean'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(p)==old and sha(s/'source.lean')==new
assert len([x for x in (w/'receipts').glob('*/result.json') if not (x.parent/'ACK').exists()])==1
os.link(p,s/'previous.lean'); os.replace(s/'source.lean',p); os.replace(s/'EMISSION-MANIFEST.tsv',w/'EMISSION-MANIFEST.tsv')
(w/'EMISSION_SOURCE_REVISION').write_text(rev+'\\n'); (w/'EMISSION-RUN-STATUS').write_text('active\\n')
'''
prefix='export W="$HOME/project-offloads/rootswitch"; export REV='+shlex.quote(rev)+' MODULE='+shlex.quote(a.module)+' OLD='+shlex.quote(a.old_sha)+' NEW='+shlex.quote(row['sha256'])+'; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 '
script='set -eu; test "$(df -Pk "$W" | awk \'NR==2 {print $4}\')" -ge 67108864; mkdir -p "$W/repair-revisions/$REV"; tar -xf - -C "$W/repair-revisions/$REV"; python3 -c '+shlex.quote(remote)+'; nohup env ROOTSWITCH_EMISSION_ROUND='+shlex.quote(a.round)+' bash "$W/tools/emission_launch.sh" > "$W/'+a.round+'-launcher" 2>&1 < /dev/null &'
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,prefix+'bash -c '+shlex.quote(script)],input=buf.getvalue(),capture_output=True)
assert r.returncode==0,('repair install failed',r.returncode)
print('installed committed repair',rev,a.module)
