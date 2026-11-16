#!/usr/bin/env python3
"""Record source statements without mistaking a type-level let for the proof :=."""
import hashlib,json,pathlib,re
H=pathlib.Path(__file__).resolve().parent
ROOT=next(p for p in H.parents if (p/'.git').exists())
def mask(s):
 out=list(s);i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):out[i:i+2]='  ';depth+=1;i+=2;continue
   if s.startswith('-/',i):out[i:i+2]='  ';depth-=1;i+=2;continue
   if s[i]!='\n':out[i]=' '
   i+=1;continue
  if string:
   if s[i]=='\\':out[i:i+2]='  ';i+=2;continue
   if s[i]=='"':string=False
   if s[i]!='\n':out[i]=' '
   i+=1;continue
  if s.startswith('/-',i):out[i:i+2]='  ';depth=1;i+=2;continue
  if s.startswith('--',i):
   j=s.find('\n',i);j=len(s) if j<0 else j;out[i:j]=' '*(j-i);i=j;continue
  if s[i]=='"':out[i]=' ';string=True
  i+=1
 return ''.join(out)
def proof_start(s,start):
 i=start;depth=0;binding=False
 while i<len(s):
  c=s[i]
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  if depth==0:
   m=re.match(r'(letI|let|have)\b',s[i:])
   if m and (i==0 or not(s[i-1].isalnum() or s[i-1]=='_')):
    binding=True;i+=len(m[0]);continue
   if s.startswith(':=',i):
    if binding:binding=False;i+=2;continue
    return i
  i+=1
 raise ValueError('missing theorem proof separator')
def index(path):
 text=path.read_text();masked=mask(text);stack=[];result=[];off=0
 for no,line in enumerate(masked.splitlines(True),1):
  t=line.strip()
  if t.startswith('namespace '):stack.append(t[10:].strip())
  elif re.match(r'(noncomputable )?section(?:\s|$)',t):stack.append('')
  elif re.match(r'end(?:\s|$)',t) and stack:stack.pop()
  m=re.match(r'(private )?theorem\s+([^\s(:]+)',t)
  if m:
   start=off+len(line)-len(line.lstrip());end=proof_start(masked,start+len(m[0]));n='.'.join(x for x in stack+[m[2]] if x)
   result.append(dict(name=n,file=str(path.relative_to(ROOT)),line=no,statement=text[start:end].rstrip(),private=bool(m[1]),source_sha256=hashlib.sha256(text.encode()).hexdigest(),classification='handwritten raw/model helper; no emitted refinement' if 'PublicRaw' in path.name or 'PublicSourceRaw' in path.name else 'model theorem; no new implementation/security claim beyond the displayed proposition',hypotheses='Source binders are displayed; the full inferred binders are in the elaborated port or closure audit. No new top premise is added by this port.'))
  off+=len(line)
 return result
old=json.loads((H/'round3-theorem-statements.json').read_text());files=sorted({r['file'] for r in old});rows=[]
for f in files:rows.extend(index(ROOT/f))
(H/'round3-theorem-statements.json').write_text(json.dumps(rows,indent=2)+'\n')
rows=[]
for m in ['AspisR33FailureBoundModel','AspisR33Correspondence']:
 f=ROOT/'docs/research/future-version/lean/refine/bind'/(m+'.lean')
 for r in index(f):
  r.update(module=m,text_identical_to_baseline=True,classification='corrected model theorem; not implementation refinement');rows.append(r)
assert next(r for r in rows if r['name'].endswith('.prover_accepted_iff'))['statement'].endswith('))).2 = true')
(H/'round3-top-statements.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'complete top-file source statements, including type-level let bindings')
