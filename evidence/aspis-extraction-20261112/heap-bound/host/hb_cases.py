# Status: target not yet established
from pathlib import Path
import json,sys,copy,hashlib,csv
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'hb';O=D/'specs';O.mkdir(exist_ok=True)
V=str(D/'elf/verifier/aspis_r1_cost_probe_program.so');P=str(D/'elf/pool/aspis_pool.so')
def b58(b):
 n=int.from_bytes(b,'big');s='';a='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
 while n:n,r=divmod(n,58);s=a[r]+s
 return '1'*(len(b)-len(b.lstrip(b'\0')))+s
sources={p.name:p for p in (W/'r2i/results/litesvm-final-1/specs/round').glob('*.spec.json')}
for folder in ['f2/gen-1/fx','f2/gen-1/specs-worst']:
 for p in (W/folder).glob('*.spec.json'):sources.setdefault(p.name,p)
with (D/'case-sources.tsv').open('w') as f:
 f.write('status\tname\tpath\tsha256\n')
 for name,p in sorted(sources.items()):
  s=json.loads(p.read_text());s['status']='Status: target not yet established'
  key=s.get('verifier',{}).get('program')
  for prog in s.get('programs',[]):
   if prog['key']==key:prog['elf']=V
  (O/name).write_text(json.dumps(s)+'\n');f.write('\t'.join(['Status: target not yet established',name,str(p),hashlib.sha256(p.read_bytes()).hexdigest()])+'\n')
N=D/'native-specs';N.mkdir(exist_ok=True)
payer=b58(bytes([249])*32);system='11111111111111111111111111111111'
for typ in ['transfer','withdrawal']:
 fields=[l.split() for l in (D/f'src-d634/programs/r1-cost-probe/src/r2i_real_fixtures/{typ}.txt').read_text().splitlines() if l and not l.startswith('#')]
 program=next(x[1] for x in fields if x[0]=='program');program=b58(bytes.fromhex(program));slot=int(next(x[1] for x in fields if x[0]=='slot'));request=bytes.fromhex(next(x[1] for x in fields if x[0]=='request'))
 accounts=[dict(key=b58(bytes.fromhex(x[1])),owner=b58(bytes.fromhex(x[3])),lamports=int(x[2]),data_hex='' if x[5]=='-' else x[5],executable=False) for x in fields if x[0]=='account']
 seed=0x7232697265616c
 for m in range(129):
  a=copy.deepcopy(accounts);data=bytearray(request)
  if m:
   seed^=(seed<<13)&((1<<64)-1);seed^=seed>>7;seed^=(seed<<17)&((1<<64)-1)
   if m%8==0:data[seed%len(data)]^=1<<(seed%8)
   else:
    at=seed%len(a);b=bytearray.fromhex(a[at]['data_hex'])
    if b:b[(seed>>8)%len(b)]^=1<<(seed%8);a[at]['data_hex']=b.hex()
  s=dict(status='Status: target not yet established',name=f'native-{typ}-{m:03}',pool_program=program,payer=payer,slot=slot,heap_frame=262144,instruction=dict(data_hex=data.hex(),accounts=[dict(key=x['key'],is_signer=False,is_writable=False) for x in a]),accounts=a+[dict(key=payer,owner=system,lamports=1000000000,data_hex='',executable=False)],programs=[])
  (N/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
# Successful checkpoint close. Public test addresses only, no wallet keys created.
for n in [0,9,32]:
 program=b58(bytes.fromhex(next(x[1] for x in fields if x[0]=='program')));base=bytes([248])*32;seed=b'h'*n;owner=bytes.fromhex(next(x[1] for x in fields if x[0]=='program'));ck=b58(hashlib.sha256(base+seed+owner).digest());base=b58(base)
 s=dict(status='Status: target not yet established',name=f'close-seed{n}',pool_program=program,payer=payer,slot=slot,heap_frame=262144,instruction=dict(data_hex=(bytes([7,n])+seed).hex(),accounts=[dict(key=ck,is_signer=False,is_writable=True),dict(key=base,is_signer=True,is_writable=True)]),accounts=[dict(key=ck,owner=program,lamports=12345,data_hex='5a'*1768,executable=False),dict(key=base,owner=system,lamports=67890,data_hex='',executable=False),dict(key=payer,owner=system,lamports=1000000000,data_hex='',executable=False)],programs=[])
 (N/(s['name']+'.spec.json')).write_text(json.dumps(s)+'\n')
print('Status: target not yet established',len(sources),'replay specs, 258 native mutant specs, 3 closes')
