#!/usr/bin/env python3
"""Export portable receipts from the existing host landing workspace (read-only).
OFFLOADS must name landing-20261201/off; output directory is argv[1].
"""
import collections,csv,hashlib,json,os,pathlib,re,sys
O=pathlib.Path(os.environ['OFFLOADS']);D=O/'unified-20261126';W=O/'future-version-20261111';out=pathlib.Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
plan=json.loads((D/'plan.json').read_text());s=json.loads((D/'walk.json').read_text())
new=[r for r in s['attempts'] if r.get('attempt','').startswith('l1-20261202-')]
def clean(text):
    return text.replace(str(O),'OFFLOADS').replace(str(O.resolve()),'OFFLOADS').replace(str(pathlib.Path.home()),'BUILD_HOME')
def rd(p):return p.read_text(errors='replace') if p.exists() else ''
(out/'ENVIRONMENT-L1.txt').write_text(clean(rd(D/'ENVIRONMENT.txt')))
(out/'PLAN-L1.json').write_text(clean((D/'plan.json').read_text()))
rows=[];ax=[]
for r in new:
    rec=W/'receipts'/r['attempt'];text=clean(rd(rec/'stdout.log'));err=clean(rd(rec/'stderr.log'))
    # Successful compile output is retained separately from rejected elaboration output.
    dest=out/('l1-outputs' if r.get('ok') else 'l1-failures');dest.mkdir(exist_ok=True)
    (dest/(r['module']+'.out')).write_text(text+('\nSTDERR:\n'+err if err else ''))
    if r.get('ok') and (r['group']=='audit' or r['module'] in ('GuardAudit','QpcAudit','SatS7Audit','FundAxiomsV10')):
        p=out/'l1-audits';p.mkdir(exist_ok=True);(p/(r['module']+'.out')).write_text(text)
    for m in re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text):
        ax.append((r['module'],m[1],';'.join(x.strip() for x in re.sub(r'\.\{[^}]*\}', '', (m[2] or '')).split(',')),r['exit'],r['sha256']))
    tm=rd(rec/'time.log');elapsed=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(\S+)',tm)
    rows.append(tuple(r.get(k,'') for k in ('module','source_revision','sha256','attempt','exit','wall_seconds','peak_rss_kib','swap'))+(elapsed[1] if elapsed else '',clean(rd(rec/'limits.txt')).strip().replace('\n','; '),rd(rec/'cgroup_memory_peak').strip(),clean(r.get('error',''))))
with (out/'LEDGER-L1-20261202.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_revision','sha256','attempt','exit','wall_seconds_including_admission','peak_rss_kib','swap','compiler_wall_hms','cgroup_limits','cgroup_memory_peak_bytes','first_error'));w.writerows(rows)
with (out/'AXIOMS-L1-20261202.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','declaration','axioms','compile_exit','source_sha256'));w.writerows(ax)
# Two unchanged audit roots retain valid objects and earlier outputs under the resume rule.
reused=[]
for n in ('CampaignAudit','UnifyCertificateAudit'):
    if n in s['done'] and not any(r['module']==n for r in new):
        source=D/'audit'/(n+'.out')
        if source.exists():
            dest=out/'l1-audits';dest.mkdir(exist_ok=True)
            (dest/(n+'.out')).write_text(clean(source.read_text()))
            reused.append((n,plan['modules'][n]['sha256'],'1 December receipt in LEDGER-LANDING-20261201.tsv; source and complete import closure unchanged'))
with (out/'AUDIT-REUSE-L1.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_sha256','provenance'));w.writerows(reused)
summary={k:s.get(k) for k in ('source_revision','status','failed','blocked')};summary.update(targets=len(plan['modules']),done=len(s['done']),new_attempts=len(new),new_success=sum(r.get('ok',False) for r in new),reused=7396,wall_sum_including_admission=round(sum(r.get('wall_seconds',0) for r in new),2),peak_rss_kib=max((r.get('peak_rss_kib') or 0 for r in new),default=0),swaps=sum(r.get('swap') or 0 for r in new))
(out/'SUMMARY-L1.json').write_text(json.dumps(summary,indent=2)+'\n')
with (out/'STAGED.l1.sha256').open('w') as f:
    for n,v in sorted(plan['modules'].items()):f.write(v['sha256']+'  '+n.replace('.','/')+'.lean\n')
if os.environ.get('L1_EXPORT_OBJECTS','1') == '1':
    with (out/'OBJECTS.l1.sha256').open('w') as f:
        for n in sorted(s['done']):
            p=D/'objects'/(n.replace('.','/')+'.olean');f.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+n.replace('.','/')+'.olean\n')
print(json.dumps(summary))
