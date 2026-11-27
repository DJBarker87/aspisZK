#!/usr/bin/env python3
"""Git-object-only baseline and static source comparison; no Lean execution."""
import csv,hashlib,io,json,pathlib,re,subprocess,sys,difflib,collections
E=pathlib.Path('evidence/unify-20261125')
CODE='84d7fb237ab'; COMPOSE='47a33a7680e'; SPEC='9c0df5bf43e'
def git(*args): return subprocess.check_output(['git',*args])
cache={}
def show(c,p):
 k=(c,p)
 if k not in cache: cache[k]=git('show',c+':'+p).decode()
 return cache[k]
def table(s): return list(csv.DictReader(io.StringIO(s),delimiter='\t'))
def write(name,rows,fields):
 with (E/name).open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def sha(s): return hashlib.sha256(s.encode()).hexdigest()
sel=table(pathlib.Path('artefact/selection/SELECTION.tsv').read_text()); selection={r['module']:r for r in sel if r['rule']!='emission'}
def manifests():
 return {env:table(show(c,f'evidence/repro-20261124/{env}/MANIFEST.tsv')) for env,c in [('code',CODE),('compose',COMPOSE)]}
# Strip nested comments, preserving positions and strings for source extraction.
def clean(s):
 out=list(s);depth=0;i=0;string=False
 while i<len(s):
  if depth:
   if s[i:i+2]=='/-': depth+=1;out[i:i+2]='  ';i+=2;continue
   if s[i:i+2]=='-/': depth-=1;out[i:i+2]='  ';i+=2;continue
   if s[i]!='\n':out[i]=' '
  elif not string and s[i:i+2]=='/-':depth=1;out[i:i+2]='  ';i+=2;continue
  elif not string and s[i:i+2]=='--':
   j=s.find('\n',i);j=len(s) if j<0 else j;out[i:j]=' '*(j-i);i=j;continue
  elif s[i]=='"' and (i==0 or s[i-1]!='\\'):string=not string
  i+=1
 return ''.join(out)
DECL=re.compile(r'(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s(:{\[]+)')
def header(s,leaf):
 c=clean(s); hits=[m for m in DECL.finditer(c) if m[2].split('.')[-1]==leaf]
 if len(hits)!=1:raise ValueError((leaf,len(hits)))
 m=hits[0];i=m.end();stack=[];pending_let=0
 pairs={'(':')','[':']','{':'}','⦃':'⦄','⟨':'⟩'}
 # A named argument's := is nested. A bare let/have in a theorem's type
 # consumes one assignment before the declaration's actual body assignment.
 while i<len(c):
  ch=c[i]
  if ch=='"':
   i+=1
   while i<len(c):
    if c[i]=='\\':i+=2;continue
    if c[i]=='"':i+=1;break
    i+=1
   continue
  if ch in pairs:stack.append(pairs[ch]);i+=1;continue
  if stack and ch==stack[-1]:stack.pop();i+=1;continue
  if not stack:
   word=re.match(r"[A-Za-z_][A-Za-z0-9_'.]*",c[i:])
   if word:
    if word[0] in ('let','letI','have'):pending_let+=1
    i+=len(word[0]);continue
   if c[i:i+2]==':=':
    if pending_let:pending_let-=1;i+=2;continue
    return s[m.start():i].strip()
  i+=1
 raise ValueError(('no declaration body delimiter',leaf))
def imports(s):
 c=clean(s);return re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',c)
if sys.argv[1]=='before':
 roots=[]; axi={}
 for r in table(show(CODE,'evidence/repro-20261124/code/repairs/HEADLINE-AXIOMS.tsv')):
  roots.append(dict(environment='code',module=pathlib.PurePosixPath(r['source']).stem,headline=r['headline'],file=r['source'],commit=CODE));axi[r['headline']]=(r['printed_axioms'],'code/repairs/HEADLINE-AXIOMS.tsv')
 for r in table(show(COMPOSE,'evidence/repro-20261124/compose/ROOTS.tsv')):
  roots.append(dict(environment='compose',module=r['module'],headline=r['headline'],file=r['selected_source'],commit=COMPOSE))
 for r in json.loads(show(COMPOSE,'evidence/repro-20261124/compose/U-HEADLINE-AXIOMS.json')):axi[r['declaration']]=('['+r['axioms']+']','compose/U-HEADLINE-AXIOMS.json')
 leaves='top_code_pivot searchColumns_rank_eq chart_rank support_transpose subblock_surjective G4aAt_full_carrier_surjective early_guard_of_full_guard lane_accept_iff_rank_eq'.split()
 specfiles=git('ls-tree','-r','--name-only',SPEC,'lean/').decode().splitlines()
 axfiles=git('ls-tree','-r','--name-only',SPEC,'evidence/pv-ptheory-20261118').decode().splitlines()
 for p in axfiles:
  if 'AXIOMS' in p:
   for n,a in re.findall(r"'([^']+)'\s*(?::|depends on axioms:)\s*(\[[^\n]*\])",show(SPEC,p)):axi[n]=(a,p)
 for leaf in leaves:
  matches=[]
  for p in specfiles:
   s=show(SPEC,p)
   if any(m[2].split('.')[-1]==leaf for m in DECL.finditer(clean(s))):matches.append(p)
  assert len(matches)==1,(leaf,matches)
  names=[n for n in axi if n.split('.')[-1]==leaf];assert len(names)==1,(leaf,names)
  roots.append(dict(environment='spec',module=pathlib.PurePosixPath(matches[0]).stem,headline=names[0],file=matches[0],commit=SPEC))
 rows=[]
 for r in roots:
  s=show(r['commit'],r['file']);a,receipt=axi[r['headline']]
  rows.append(dict(**r,sha256=sha(s),header=header(s,r['headline'].split('.')[-1]),axioms=a,axiom_receipt=receipt))
 write('HEADLINES-BEFORE.tsv',rows,list(rows[0]));write('ROOTS.tsv',roots,list(roots[0]));print('baseline headlines',len(rows))
elif sys.argv[1]=='diff':
 man=manifests()
 # Code headline import closure is the six-root manifest; composition uses recorded constant use.
 code_modules={r['module'] for r in man['code']}
 used={r['module'] for r in table(show(COMPOSE,'evidence/repro-20261124/compose/CONSTANT-USE.tsv')) if int(r['reachable_constants'])>0}
 rows=[];forks=[]
 for env,c in [('code',CODE),('compose',COMPOSE)]:
  for r in man[env]:
   m=r['module'];q=selection.get(m)
   if not q or q['rule']!='shared' or q['sha256']==r['sha256']:continue
   p=r.get('candidate_source',r.get('selected_source'));a=show(c,p);b=show(q['commit'],q['source_path']);assert sha(a)==r['sha256'] and sha(b)==q['sha256']
   # Conservative textual classification: erase only theorem proof terms, never definition/instance bodies.
   def signature(s):
    t=clean(s)
    command=re.compile(r'(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|namespace|end|section|open|attribute|set_option|variable|variables|universe|universes|include|omit|notation|infix|infixl|infixr|prefix|postfix|syntax|macro|elab|export|local|scoped|import|#\w+)\b')
    ms=list(command.finditer(t));out=[];last=0
    for i,x in enumerate(ms):
     if x[1] not in ('theorem','lemma'):continue
     end=ms[i+1].start() if i+1<len(ms) else len(t)
     body=t.find(':=',x.end(),end)
     if body<0:continue
     out.append(t[last:body]);out.append(':= <PROOF>\n');last=end
    out.append(t[last:]);t=''.join(out)
    t=re.sub(r'(?m)^\s*(?:public\s+)?import\s+[^\n]+','',t)
    t=re.sub(r'(?m)^\s*set_option\s+[^\n]+','',t)
    return re.sub(r'\s+',' ',t).strip()
   def noimports(t):return re.sub(r'(?m)^\s*(?:public\s+)?import\s+[^\n]+','',t)
   ca,cb=clean(a),clean(b)
   if re.sub(r'\s+','',re.sub(r'(?m)^\s*set_option\s+[^\n]+','',ca))==re.sub(r'\s+','',re.sub(r'(?m)^\s*set_option\s+[^\n]+','',cb)):kind='comment or option only'
   elif re.sub(r'\s+','',noimports(ca))==re.sub(r'\s+','',noimports(cb)):kind='import-only'
   elif signature(a)==signature(b):kind='proof-only'
   else:kind='DECLARATION DIFFERENCE'
   names=[]
   da={x[2]:a[x.start():(list(DECL.finditer(ca))+[None])[i+1].start() if i+1<len(list(DECL.finditer(ca))) else len(a)] for i,x in enumerate(DECL.finditer(ca))}
   db={x[2]:b[x.start():(list(DECL.finditer(cb))+[None])[i+1].start() if i+1<len(list(DECL.finditer(cb))) else len(b)] for i,x in enumerate(DECL.finditer(cb))}
   for n in sorted(set(da)|set(db)):
    if signature(da.get(n,''))!=signature(db.get(n,'')):names.append(n)
   reached=m in code_modules or m in used
   row=dict(module=m,environment=env,privacy_path=p,privacy_commit=c,privacy_sha256=r['sha256'],selected_path=q['source_path'],selected_commit=q['commit'],selected_sha256=q['sha256'],classification=kind,differing_declarations=','.join(names),fork_candidate=str(kind=='DECLARATION DIFFERENCE' and reached).lower(),diff=''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='privacy/'+p,tofile='selected/'+q['source_path'])))
   rows.append(row)
   if row['fork_candidate']=='true':
    for n in names or ['<commands>']:forks.append(dict(module=m,environment=env,declaration=n,privacy_text=da.get(n,a) if n!='<commands>' else a,selected_text=db.get(n,b) if n!='<commands>' else b,status='FORK CANDIDATE; conservative static comparison'))
 write('UNIFY-DIFF.tsv',rows,list(rows[0]));write('FORKS.tsv',forks,list(forks[0]) if forks else ['module','environment','declaration','privacy_text','selected_text','status']);print('differing modules',len({r['module'] for r in rows}),'comparisons',len(rows),collections.Counter(r['classification'] for r in rows),'candidate modules',len({r['module'] for r in forks}))
