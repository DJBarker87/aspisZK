#!/usr/bin/env python3
"""One mandated source checker call on the nine certificate roots."""
import argparse,csv,hashlib,io,pathlib,platform,resource,subprocess,time
p=argparse.ArgumentParser();p.add_argument('checker');p.add_argument('--revision',default='HEAD');a=p.parse_args();e=pathlib.Path('evidence/unify-20261125')
rev=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
rs=list(csv.DictReader(io.StringIO(subprocess.check_output(['git','show',rev+':'+str(e/'ROOTS-cert.tsv')],text=True)),delimiter='\t'));roots=list(dict.fromkeys(r['module'] for r in rs));files=list(dict.fromkeys(r['file'] for r in rs))
start=time.monotonic();r=subprocess.run(['python3',a.checker,rev,*files],capture_output=True,text=True);wall=time.monotonic()-start
lines=r.stdout.splitlines();summaries=[next(x for x in lines if x.startswith(prefix)) for prefix in ['commit ','MISSING from the commit:','AMBIGUOUS (more than one copy):']]
usage=resource.getrusage(resource.RUSAGE_CHILDREN);rss=usage.ru_maxrss//1024 if platform.system()=='Darwin' else usage.ru_maxrss
row=dict(source_revision=rev,roots=','.join(roots),files=','.join(files),exit=r.returncode,wall_seconds=round(wall,3),peak_rss_kib=rss,swap=usage.ru_nswap,checker_sha256=hashlib.sha256(pathlib.Path(a.checker).read_bytes()).hexdigest(),summary1=summaries[0],summary2=summaries[1],summary3=summaries[2],diagnostics='\n'.join(x for x in lines if x not in summaries),command='python3 INFRA/closure-check.py COMMIT CERTIFICATE_ROOT_FILES (nine roots in ROOTS-cert.tsv)')
assert not any(x in str(row) for x in ['/'+'home/','/'+'Users/'])
old=list(csv.DictReader((e/'CLOSURE.tsv').open(),delimiter='\t'));assert not any(x['files']==row['files'] for x in old),'do not rerun an unchanged closure check'
for name,rows in [('CLOSURE-cert.tsv',[row]),('CLOSURE.tsv',old+[row])]:
 with (e/name).open('w') as f:
  w=csv.DictWriter(f,list(row),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print('\n'.join(summaries));print('exit',r.returncode,'wall',round(wall,3),'peak RSS KiB',rss,'swap',usage.ru_nswap)
