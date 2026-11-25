#!/usr/bin/env python3
"""Run the mandated checker once on a pinned source snapshot and all roots."""
import argparse,csv,hashlib,io,pathlib,platform,resource,subprocess,time
p=argparse.ArgumentParser();p.add_argument('checker');p.add_argument('--revision',default='HEAD');a=p.parse_args()
e=pathlib.Path('evidence/unify-20261125');revision=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
def table(name):return list(csv.DictReader(io.StringIO(subprocess.check_output(['git','show',revision+':'+str(e/name)],text=True)),delimiter='\t'))
manifest={r['module']:r for r in table('MANIFEST.tsv')};roots=list(dict.fromkeys(r['module'] for r in table('ROOTS.tsv')));files=[manifest[m]['source_path'] for m in roots]
start=time.monotonic();r=subprocess.run(['python3',a.checker,revision,*files],text=True,capture_output=True);wall=time.monotonic()-start
lines=r.stdout.splitlines();summaries=[next(x for x in lines if x.startswith(prefix)) for prefix in ['commit ','MISSING from the commit:','AMBIGUOUS (more than one copy):']]
usage=resource.getrusage(resource.RUSAGE_CHILDREN);rss=usage.ru_maxrss//1024 if platform.system()=='Darwin' else usage.ru_maxrss
row=dict(source_revision=revision,roots=','.join(roots),files=','.join(files),exit=r.returncode,wall_seconds=round(wall,3),peak_rss_kib=rss,swap=usage.ru_nswap,checker_sha256=hashlib.sha256(pathlib.Path(a.checker).read_bytes()).hexdigest(),summary1=summaries[0],summary2=summaries[1],summary3=summaries[2],diagnostics='\n'.join(x for x in lines if x not in summaries),command='python3 INFRA/closure-check.py COMMIT ROOT_FILES (all roots in ROOTS.tsv)')
assert not any(x in str(row) for x in ['/'+'home/','/'+'Users/'])
with (e/'CLOSURE.tsv').open('w') as f:
 w=csv.DictWriter(f,list(row),delimiter='\t',lineterminator='\n');w.writeheader();w.writerow(row)
print('\n'.join(summaries));print('exit',r.returncode,'wall',round(wall,3),'RSS KiB',rss,'swap',usage.ru_nswap)
