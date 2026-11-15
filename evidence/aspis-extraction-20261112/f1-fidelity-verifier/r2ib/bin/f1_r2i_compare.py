"""Status: target not yet established. Plants precede each corresponding real comparison."""
from pathlib import Path
import sys,json,copy,hashlib,importlib.util,contextlib,io
w=Path(sys.argv[1]);mode=sys.argv[2];d=w/'f1/r2ib';out=d/'results'/mode;out.mkdir(parents=True,exist_ok=True)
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
if mode=='program':
 m=j(w/'f1/fixtures/program/program-fixtures.json'); rows=[]
 for f in m['fixtures']:
  n=f['name'];r=d/'runs/s1/program';v=d/'runs/svm/program';old=w/'f1/r2i/runs/s1/program'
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
  for x in rs:
   eq(x['link'],x['elf_final'])
   if x['name'] in ['transfer-settle','withdrawal-settle']:
    eq(len(bytes.fromhex(x['link'])),792)
    assert x['adapter_result'].startswith('Ok(Some(')
   elif x['name'].endswith('-close'):eq(x['adapter_result'],'Ok(None)')
   else:eq(x['adapter_result'],'Err(InvalidInstructionData)')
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
  h.write('Status: target not yet established\ncase\tadapter result\tpayload bytes\tpayload sha256\tELF equality\tr2i sets\tr2ib Lean/Rust/ELF sets\n')
  for x in rows:
   b=bytes.fromhex(x['link']) if x['link'] is not None else None
   h.write('\t'.join([x['name'],('Ok(Some [u8;792])' if b is not None else x['adapter_result']),str(len(b)) if b is not None else 'None',hashlib.sha256(b).hexdigest() if b is not None else '-', 'equal',str(len(x['old'])),str(len(x['lean']))])+'\n')
 print('REAL sequences, final return data vs r2i, adapter payload vs ELF: 9/9 identical')
else:raise Exception(mode)
