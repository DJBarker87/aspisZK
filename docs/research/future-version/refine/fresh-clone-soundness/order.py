#!/usr/bin/env python3
"""Read Lean headers, topologically sort, and report gaps. No Lean execution."""
import argparse,collections,csv,heapq,json,pathlib,re,sys
p=argparse.ArgumentParser(); p.add_argument('--work',required=True); a=p.parse_args(); w=pathlib.Path(a.work)
rows=json.loads((w/'selection.json').read_text()); meta=json.loads((w/'metadata.json').read_text()); mods={r['module']:r for r in rows}; base=set(meta['base_manifest_modules']); deps={}; missing=[]; used=set(); hosts=[]
# Preserve newlines while masking nested block comments, line comments, strings.
def mask(s):
 out=[]; i=0; depth=0; string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i): depth+=1; out.extend('  '); i+=2; continue
   if s.startswith('-/',i): depth-=1; out.extend('  '); i+=2; continue
   out.append('\n' if s[i]=='\n' else ' '); i+=1; continue
  if string:
   if s[i]=='\\' and i+1<len(s): out.extend('  '); i+=2; continue
   if s[i]=='"': string=False
   out.append('\n' if s[i]=='\n' else ' '); i+=1; continue
  if s.startswith('/-',i): depth=1; out.extend('  '); i+=2; continue
  if s.startswith('--',i):
   j=s.find('\n',i); j=len(s) if j<0 else j; out.extend(' '*(j-i)); i=j; continue
  if s[i]=='"': string=True; out.append(' '); i+=1; continue
  out.append(s[i]); i+=1
 if depth or string: raise ValueError('unclosed comment or string')
 return ''.join(out)
for n,r in mods.items():
 f=w/'src'/pathlib.Path(*n.split('.')).with_suffix('.lean')
 if not f.exists(): missing.append([n,'<unstaged>']); deps[n]=set(); continue
 s=f.read_text(); clean=mask(s); ds=set()
 # Lean header imports are line based; each command may name multiple modules.
 for line in clean.splitlines():
  match=re.match(r'^\s*(?:public\s+)?import\s+(?:all\s+)?(.+?)\s*$',line)
  if match:
   for imp in match.group(1).split():
    if not re.fullmatch(r'[\w\u0080-\uffff]+(?:\.[\w\u0080-\uffff]+)*',imp): missing.append([n,'<unparsed '+imp+'>']); continue
    if imp in mods: ds.add(imp)
    elif imp in base: used.add(imp)
    else: missing.append([n,imp])
 deps[n]=ds
 for i,line in enumerate(s.splitlines(),1):
  if re.search(r'/home/|/Users/|/private/tmp/|\b(?:hostname|host-name|localhost)\b',line,re.I): hosts.append([r['path'],i])
rev=collections.defaultdict(list); indeg={n:len(d) for n,d in deps.items()}
for n,ds in deps.items():
 for d in ds: rev[d].append(n)
q=[n for n,k in indeg.items() if not k]; heapq.heapify(q); order=[]
while q:
 n=heapq.heappop(q); order.append(n)
 for v in rev[n]:
  indeg[v]-=1
  if indeg[v]==0: heapq.heappush(q,v)
with (w/'ORDER.tsv').open('w',newline='') as f:
 wr=csv.writer(f,delimiter='\t',lineterminator='\n'); wr.writerow(['position','module','source path','sha256']); wr.writerows((i,n,mods[n]['path'],mods[n]['sha256']) for i,n in enumerate(order,1))
result={'ordered':len(order),'base_imports':sorted(used),'unresolved':sorted(missing),'cycles':sorted(n for n,v in indeg.items() if v),'host_identifiers':hosts}; (w/'order-report.json').write_text(json.dumps(result,indent=2)+'\n'); print('ordered',len(order),'base imports',len(used),'unresolved',len(missing),'cycle nodes',len(result['cycles']),'host lines',len(hosts))
if missing or result['cycles'] or json.loads((w/'disagreements.json').read_text()) or json.loads((w/'stage-errors.json').read_text()): sys.exit(1)
