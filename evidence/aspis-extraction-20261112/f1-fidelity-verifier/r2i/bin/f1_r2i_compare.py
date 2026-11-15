"""Status: target not yet established. Plants precede each corresponding real comparison."""
from pathlib import Path
import sys,json,copy,hashlib,importlib.util,contextlib,io
w=Path(sys.argv[1]);mode=sys.argv[2];d=w/'f1/r2i';out=d/'results'/mode;out.mkdir(parents=True,exist_ok=True)
spec=importlib.util.spec_from_file_location('prior',d/'bin/f1_compare.py');prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
def j(p):return json.loads(p.read_text())
def rec(p,tag,prefix='F1REC'):
 return [l.split('\t')[2] for l in p.read_text().splitlines() if l.startswith(prefix+'\t'+tag+'\t')]
def plant(label,fn):
 try:fn()
 except AssertionError:print('PLANT',label,'reported');return
 raise AssertionError('MISSED PLANT '+label)
def eq(a,b):assert a==b,(str(a)[:150],str(b)[:150])
def flip(h):return ('0' if h[0]!='0' else '1')+h[1:]
if mode=='selftest':
 r=d/'runs/s1/selftest';a=(r/'selftest-lean.txt').read_bytes();b=(r/'selftest-rust.txt').read_bytes()
 plant('selftest changed output',lambda:eq(a+b'x',b));eq(a,b)
 aa=rec(r/'selftest-lean.log','return');bb=rec(r/'selftest-rust.log','return')
 expected=[bytes(i%256 for i in range(n)).hex() for n in [0,1,792,1024]]
 plant('boundary flipped byte',lambda:eq(aa[:-1]+[flip(aa[-1])],expected));plant('boundary dropped call',lambda:eq(aa[:-1],expected));eq(aa,expected);eq(bb,expected)
 print('REAL selftest',len(a.splitlines()),'lines identical; boundary outputs 0,1,792,1024 bytes identical to copied Rust item and independent byte expectation')
 r=d/'runs/s1/scan';a=(r/'scan-lean.txt').read_bytes();b=(r/'scan-rust.txt').read_bytes();plant('scan changed output',lambda:eq(a+b'x',b));eq(a,b);print('REAL scan',len(a.splitlines()),'identical')
elif mode=='program':
 m=j(w/'f1/fixtures/program/program-fixtures.json'); rows=[]
 for f in m['fixtures']:
  n=f['name'];r=d/'runs/s1/program';v=d/'runs/svm/program';old=w/'f1/runs/r2h-s1/program'
  a=rec(r/(n+'.lean.err'),'return');b=j(r/(n+'.rust.json'));c=j(v/(n+'.svm.json'))
  sv=[l.split('\t')[1] for l in (v/(n+'.svm.log')).read_text().splitlines() if l.startswith('F1SVMRETURN\t')]
  link=(d/'runs/s1/link'/(n+'.txt')).read_text().strip()
  if link.startswith('Ok(Some(') and link.endswith('))'): payload=link[8:-2]
  elif link=='Ok(None)' or link.startswith('Err('):payload=None
  else:raise AssertionError('bad adapter output '+link[:100])
  rows.append(dict(name=n,lean=a,rust=b['return_sequence'],svm=sv,elf_final=c['return_data'],link=payload,adapter_result=link,old=rec(old/(n+'.lean.err'),'return')))
 def sequences(rs):
  eq(len(rs),9)
  for x in rs:
   eq(x['lean'],x['rust']);eq(x['lean'],x['svm']);eq(len(x['lean']),1 if x['name'] in ['transfer-settle','withdrawal-settle'] else 0)
   eq(x['lean'][-1] if x['lean'] else None,x['elf_final']);eq(x['elf_final'],(x['old'][-1] or None) if x['old'] else None)
 def links(rs):
  eq(len(rs),9)
  for x in rs:eq(x['link'],x['elf_final'])
 for label,field in [('flipped byte','lean'),('dropped set_return_data_v1 call','lean')]:
  q=copy.deepcopy(rows);q[0][field]=[flip(q[0][field][0])] if label=='flipped byte' else [];plant(label,lambda:sequences(q))
 q=copy.deepcopy(rows);q[0]['link']=None;plant('Some/None swap',lambda:links(q))
 q=copy.deepcopy(rows);q[0]['link']=flip(q[0]['link']);plant('link flipped byte',lambda:links(q))
 q=copy.deepcopy(rows);q[-1]['link']='';plant('None/Some(empty) swap',lambda:links(q))
 # Prior checker plants on copies, before its real comparison, also cover results, logs and close write order.
 import shutil
 pp=d/'plants/program';pp.mkdir(parents=True,exist_ok=True)
 for f in (d/'runs/s1/program').iterdir():
  if f.suffix in ['.json','.err','.stdout']:shutil.copy(f,pp/f.name)
 import subprocess
 subprocess.run([sys.executable,str(d/'bin/f1_plant.py'),'program',str(pp)],check=True)
 with contextlib.redirect_stdout(io.StringIO()) as buf:bad=prior.program(str(w/'f1/fixtures/program/program-fixtures.json'),str(pp),str(d/'runs/svm/program'))
 (out/'prior-plants.txt').write_text(buf.getvalue());assert bad==6;print('PLANT prior program six cases reported')
 sequences(rows);links(rows)
 assert prior.program(str(w/'f1/fixtures/program/program-fixtures.json'),str(d/'runs/s1/program'),str(d/'runs/svm/program'))==0
 (out/'observations.json').write_text(json.dumps(rows,indent=2)+'\n')
 with (out/'link.tsv').open('w') as h:
  h.write('Status: target not yet established\ncase\tadapter result\tpayload bytes\tpayload sha256\tELF equality\tr2h sets\tr2i Lean/Rust/ELF sets\n')
  for x in rows:
   b=bytes.fromhex(x['link']) if x['link'] is not None else None
   h.write('\t'.join([x['name'],('Ok(Some bytes)' if b is not None else x['adapter_result']),str(len(b)) if b is not None else 'None',hashlib.sha256(b).hexdigest() if b is not None else '-', 'equal',str(len(x['old'])),str(len(x['lean']))])+'\n')
 print('REAL sequences, final return data vs r2h, adapter payload vs ELF: 9/9 identical')
elif mode=='verify':
 r=d/'runs/s2';a=prior.jl(r/'verify-lean.jsonl');b=prior.jl(r/'verify-rust.jsonl')
 def vals(rs):return {x['fixture']:x['result'] for x in rs}
 aa,bb=vals(a),vals(b);eq(len(a),326);eq(len(b),326);eq(len(aa),326);eq(len(bb),326)
 q=dict(aa);q[next(iter(q))]='Err(Transcript)';plant('Lean verdict changed',lambda:eq(q,bb))
 q=dict(bb);q[next(iter(q))]='Err(Transcript)';plant('Rust verdict changed',lambda:eq(aa,q))
 eq(aa,bb);assert prior.verify(str(w/'f1/fixtures/mut/mutant-sample.tsv'),str(r))==0
 eq(aa,vals(prior.jl(w/'f1/runs/r2h-s2/verify-lean.jsonl')))
 # Path-independent fixture hash lists.
 def hashes(p):return {Path(l.split()[-1]).name:l.split()[0] for l in p.read_text().splitlines()}
 eq(hashes(r/'vfx.sha256'),hashes(w/'f1/runs/r2h-s2/vfx.sha256'))
 files=sorted((r/'rust-digests').glob('*.digests'));eq(len(files),326)
 b=next(f.read_bytes() for f in files if f.stat().st_size);i=b.rfind(b'\t')+1;changed=b[:i]+(b'0' if b[i]!=48 else b'1')+b[i+1:]
 plant('all-input Rust digest byte changed',lambda:eq(changed,b))
 lines=['Status: target not yet established','file\tcalls\tsha256\tr2h comparison']
 for f in files:
  b=f.read_bytes();eq(b,(w/'f1/runs/r2h-s2/rust-digests'/f.name).read_bytes());lines.append(f'{f.name}\t{len(b.splitlines())}\t{hashlib.sha256(b).hexdigest()}\tidentical')
 (out/'rust-digest-compare.tsv').write_text('\n'.join(lines)+'\n')
 a=(r/'scan-classify.tsv').read_bytes();b=(w/'f1/runs/r2h-s2/scan-classify.tsv').read_bytes()
 import difflib
 (out/'scan-table-raw.diff').write_text(''.join(difflib.unified_diff(b.decode().splitlines(True),a.decode().splitlines(True),fromfile='r2h',tofile='r2i')))
 def table(data):
  ls=data.decode().splitlines();eq(ls[0],a.decode().splitlines()[0]);rows=[l.split('\t') for l in ls[1:]];eq(len(rows),326);m={x[0]:x[1:] for x in rows};eq(len(m),326);return m
 aa,bb=table(a),table(b);q=copy.deepcopy(aa);key=next(iter(q));q[key][-1]+='x';plant('keyed scan output value changed',lambda:eq(q,bb));eq(aa,bb)
 print('REAL 326 verdicts, fixture hashes and Rust digest lists unchanged from r2h; scan rows identical by fixture')
 print('DIFF raw scan TSV row order differs in two filename groups; exact raw diff retained; raw-byte check remains failed in verify-check-2')
elif mode=='intermediate':
 r=d/'runs/s3';dg=r/'digests/digests-lean';tr=r/'trace-lean';fd=sorted(dg.glob('*.digests'));ft=sorted(tr.glob('*.trace'));eq(len(fd),14);eq(len(ft),14)
 a=fd[0].read_bytes();ls=a.splitlines(True);i=len(ls)//2;parts=ls[i].rstrip(b'\n').rsplit(b'\t',1);parts[1]=flip(parts[1].decode()).encode();ls[i]=b'\t'.join(parts)+b'\n';planted=b''.join(ls);plant('digest output byte changed',lambda:eq(planted,a));a=ft[0].read_bytes();plant('step value changed',lambda:eq(a+b'x',a))
 lines=['Status: target not yet established','kind\tfile\tcount\tsha256\tRust\tr2h']
 for kind,files,peer,old in [('digest',fd,r/'digests/digests-rust',w/'f1/runs/r2h-s3/digests/digests-lean'),('trace',ft,r/'trace-rust',w/'f1/runs/r2h-s3/trace-lean')]:
  for f in files:
   b=f.read_bytes();eq(b,(peer/f.name).read_bytes());eq(b,(old/f.name).read_bytes());lines.append(f'{kind}\t{f.name}\t{len(b.splitlines())}\t{hashlib.sha256(b).hexdigest()}\tidentical\tidentical')
 (out/'files.tsv').write_text('\n'.join(lines)+'\n');print('REAL 14 digest lists and 14 step traces identical to Rust and r2h')
else:raise Exception(mode)
