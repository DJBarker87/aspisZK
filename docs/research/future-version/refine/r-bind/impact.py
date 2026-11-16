#!/usr/bin/env python3
"""Exact source import closure and reverse Core reachability; host-only."""
import pathlib,re,json,csv
def put(p, text):
 q=p.with_name(p.name+'.new');q.write_text(text);q.replace(p)
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111'); L=W/'p0/bind'; O=L/'records'
g={}
for line in (W/'p0/env/r33-import-graph.tsv').read_text().splitlines():
 m,_,s=line.partition('\t'); g.setdefault(m,set()).update(s.replace(',',' ').split())
roots=['AspisR33FailureBoundModel','AspisR33Correspondence']
def closure(m):
 seen=set(); todo=[m]
 while todo:
  x=todo.pop()
  if x in seen:continue
  seen.add(x);todo.extend(g.get(x,[]))
 return seen
cl=set().union(*(closure(m) for m in roots)); affected={m for m in cl if 'R0P.Core' in closure(m)}
sources={}
for root in [W/'x6/carried-src',W/'x6/chain-src',W/'x6/ported-src',W/'p0/env/src']:
 for p in root.rglob('*.lean'):sources[str(p.relative_to(root))[:-5].replace('/','.')]=p
rows=[]; statements=[]
for m in sorted(affected):
 p=sources.get(m); t=W/'x6/run/log'/f'{m}.time'; timesource=str(t); wall=rss='unavailable'
 if not t.exists():
  fallback=W/'x3/pass2/log'/f'{m}.time'
  if fallback.exists(): t=fallback; timesource=str(t)+' (older-toolchain proxy)'
 if not t.exists():
  comp=[json.loads(s) for s in (W/'p0/env/compiles.jsonl').read_text().splitlines() if json.loads(s)['module']==m]
  if comp:t=W/'receipts'/comp[-1]['attempt']/'time.log';timesource=str(t)
 if t.exists():
  txt=t.read_text(); a=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',txt);b=re.search(r'Maximum resident set size.*?: (.*)',txt)
  if a:wall=a[1]
  if b:rss=b[1]
 rows.append([m,'direct' if 'R0P.Core' in g.get(m,set()) else 'transitive',str(p or 'MISSING'),wall,rss,timesource,','.join(sorted(g.get(m,set())))])
 if p:
  txt=p.read_text(); starts=list(re.finditer(r'(?m)^(?:private )?(?:protected )?(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s(:]+)',txt))
  for i,a in enumerate(starts):
   block=txt[a.start():starts[i+1].start() if i+1<len(starts) else len(txt)]
   depth=0; end=len(block)
   for j,ch in enumerate(block):
    if ch in '([{':depth+=1
    elif ch in ')]}':depth-=1
    if depth==0 and block[j:j+2]==':=':end=j;break
   header=block[:end]
   if re.search(r'\bPublic\b',header):statements.append(f'{m}:{txt[:a.start()].count(chr(10))+1} {header.rstrip()}\n')
with (O/'impact.tsv.new').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','Core_import','source','recorded_wall','peak_RSS_KiB','cost_receipt','imports']);w.writerows(rows)
(O/'impact.tsv.new').replace(O/'impact.tsv')
put(O/'public-statements.txt', '\n'.join(statements))
put(O/'impact.json', json.dumps(dict(roots=roots,closure_count=len(cl),affected_count=len(affected),direct_count=sum('R0P.Core' in g.get(m,set()) for m in affected),missing_sources=[m for m in affected if m not in sources],affected=sorted(affected)),indent=2)+'\n')
print((O/'impact.json').read_text())
