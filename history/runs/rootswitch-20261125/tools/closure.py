#!/usr/bin/env python3
"""Run the mandated source checker once per source/root/checker snapshot."""
import argparse, csv, hashlib, pathlib, resource, subprocess, sys, time
p=argparse.ArgumentParser();p.add_argument('checker',type=pathlib.Path);p.add_argument('--revision',default='HEAD');a=p.parse_args()
E=pathlib.Path('evidence/rootswitch-20261125')
rev=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
def table(p):return list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
manifest={r['module']:r for r in table(E/'MANIFEST.tsv')}
headlines=table(E/'HEADLINES-BEFORE.tsv')
roots=list(dict.fromkeys(manifest[m]['tip_path'] for r in headlines
                         for m in [r['module'],r.get('audit_root','') or r['module']]))
checker_sha=hashlib.sha256(a.checker.read_bytes()).hexdigest()
sources=b'\n'.join(line for line in subprocess.check_output(['git','ls-tree','-r',rev]).splitlines() if line.endswith(b'.lean'))
source_tree_sha=hashlib.sha256(sources).hexdigest()
prior=table(E/'CLOSURE.tsv')
same=[r for r in prior if r['source_tree_sha256']==source_tree_sha and r['checker_sha256']==checker_sha and r['roots']=='\n'.join(roots)]
if same:
    print('unchanged source closure receipt reused:',same[-1]['commit']);sys.exit(0)
start=time.monotonic()
r=subprocess.run(['python3',str(a.checker),rev,*roots],capture_output=True,text=True)
wall=time.monotonic()-start;stats=resource.getrusage(resource.RUSAGE_CHILDREN)
summaries=[line for line in r.stdout.splitlines() if line.startswith(('commit ','MISSING from the commit:','AMBIGUOUS ('))]
assert len(summaries)==3,summaries
row=dict(commit=rev,roots='\n'.join(roots),exit=r.returncode,wall_seconds=f'{wall:.3f}',
         peak_rss_kib=int(stats.ru_maxrss/(1024 if sys.platform=='darwin' else 1)),swap=stats.ru_nswap,
         source_tree_sha256=source_tree_sha,checker_sha256=checker_sha,summary='\n'.join(summaries),
         command='python3 INFRA/closure-check.py COMMIT '+ ' '.join(roots))
with (E/'CLOSURE.tsv').open('w') as f:
    w=csv.DictWriter(f,list(row),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(prior+[row])
print('\n'.join(summaries))
if summaries[1] != 'MISSING from the commit: 0':sys.exit(3)
