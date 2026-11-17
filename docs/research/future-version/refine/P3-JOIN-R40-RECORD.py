"""Collect final source identities, receipts and exact theorem statements."""
from pathlib import Path
import subprocess,json,hashlib,re,sys
rec=Path('docs/research/future-version/refine');out=Path('docs/research/future-version/lean/refine')
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
mods=sorted(p.stem for p in out.glob('AspisPinned*.lean') if p.name in {Path(x).name for x in git('diff','--diff-filter=A','--name-only','origin/future-version','HEAD','--','*.lean').splitlines()})
rows=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','cat /home/dombarker/project-offloads/future-version-20261111/p0/parse/r40-x20-compiles.json']))
(rec/'P3-JOIN-R40-COMPILES.json').write_text(json.dumps(rows,indent=2)+'\n')
final=[];statements=[];count=0
for m in mods:
 p=out/(m+'.lean');s=p.read_text();h=hashlib.sha256(p.read_bytes()).hexdigest()
 clean=[r for r in rows if r['sha256']==h and r['exit']==0 and 'sorryAx' not in json.dumps(r)]
 assert clean,m+' lacks a clean final compile'
 r=clean[-1];assert hashlib.sha256(subprocess.check_output(['git','show',r['source_revision']+':'+str(p)])).hexdigest()==h
 t=r['receipt_files']['time.log']
 metrics={k:re.search(pat,t).group(1) for k,pat in [('wall',r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)'),('peak_RSS_KiB',r'Maximum resident set size \(kbytes\): (\d+)'),('swaps',r'Swaps: (\d+)')]}
 final.append(dict(module=m,file=str(p),sha256=h,successful_attempt=r['attempt'],exit=0,source_revision=r['source_revision'],LEAN_PATH=r['LEAN_PATH'],**metrics))
 for match in re.finditer(r'^theorem (\w+)',s,re.M):
  start=match.start();end=start+re.search(r' :=(?: by|\n)',s[start:]).start();line=s[:start].count('\n')+1;count+=1
  context=s[s.index('variable '):s.index('\n\n/--')]+'\n\n' if m=='AspisPinnedSecondClosedSum' else ''
  statements.append(f'### {m}.lean:{line}\n\n```lean\n'+context+s[start:end].strip()+'\n```\n')
(rec/'P3-JOIN-R40-FINAL.json').write_text(json.dumps(dict(source_revision=git('rev-parse','HEAD'),theorem_count=count,final=final),indent=2)+'\n')
(rec/'P3-JOIN-R40-STATEMENTS.md').write_text('# Round 40 exact theorem statements\n\n'+''.join(statements))
print(len(mods),'clean modules;',count,'theorem statements')
