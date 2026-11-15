#!/usr/bin/env python3
"""Status: target not yet established. Plants first, followed by form-6 unit self-tests."""
from pathlib import Path
import subprocess,os,sys
W=Path.home()/'project-offloads/future-version-20261111'; D=W/'f2/r2i'
mode=sys.argv[1]
if mode=='plants':
 out=D/'plants';out.mkdir(exist_ok=True)
 for setname, name, fxdir in [('full','transfer-settle',D/'full/fx'),('adversarial','standin-mismatch',D/'adversarial-v2/fx')]:
  if len(sys.argv)>2 and setname!=sys.argv[2]: continue
  original=(fxdir/f'{name}.fixture').read_text()
  for plant in ('byte','stale','error'):
   s=original
   if plant=='byte':
    lines=s.splitlines(); i=next(i for i,l in enumerate(lines) if l.startswith('return_data '));f=lines[i].split();b=bytearray.fromhex(f[2]);b[8]^=1;f[2]=b.hex();lines[i]=' '.join(f);s='\n'.join(lines)+'\n'
   elif plant=='error':
    lines=s.splitlines();i=next(i for i,l in enumerate(lines) if l.startswith('verifier ')); f=lines[i].split();f[2]='Custom(4243)';lines[i]=' '.join(f);s='\n'.join(lines)+'\n'
   path=out/f'{setname}-{plant}.fixture';path.write_text(s)
   exe=D/('build-stale' if plant=='stale' else 'build')/'f2run'
   with (out/f'{setname}-{plant}.lean').open('w') as f: subprocess.run([str(exe)],env={**os.environ,'F2_FIXTURE':str(path)},stdout=f,check=True)
   r=subprocess.run(['python3','-I',str(W/'f2/bin/f2_compare.py'),f'{setname}-{plant}',str(out/f'{setname}-{plant}.lean'),str(fxdir/f'{name}.rust')],capture_output=True,text=True)
   (out/f'{setname}-{plant}.compare').write_text(r.stdout+r.stderr); print(r.stdout,end='');assert r.returncode==1
elif mode=='units':
 out=D/'return-units';out.mkdir()
 p='11'*32;v='22'*32;owner='00'*32
 for name,result,ret,expected in [('set','ok',f'return_data {v} 010203\n',f'boundary-return {v} 010203'),('no-set','ok','','boundary-return none'),('empty-set','ok',f'return_data {v}\n','boundary-return none'),('invoke-error','Custom(4242)','','program-error Custom(4242)'),('invoke-error-invalid','InvalidInstructionData','','program-error InvalidInstructionData')]:
  text=f'name {name}\nprogram_id {p}\nverifier {v} {result}\n{ret}ix_account {v} 0 0\naccount {v} 1 {owner} 1 0 -\nunit_boundary invoke_for_return_data_v1\nunit_callee {v} -\n'
  path=out/f'{name}.fixture';path.write_text(text)
  r=subprocess.run([str(D/'build/f2run'),'--unit'],env={**os.environ,'F2_FIXTURE':str(path)},capture_output=True,text=True,check=True)
  (out/f'{name}.lean').write_text(r.stdout);assert expected in r.stdout,(name,r.stdout); print(name,expected,'PASS')
