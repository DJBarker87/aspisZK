#!/usr/bin/env python3
"""Export incremental F2 receipts; OFFLOADS names the existing landing off/ directory.
Baseline is the immutable walk.before-f2.json in its parent. No builds launched.
"""
import pathlib,os,json,csv,re,hashlib
O=pathlib.Path(os.environ['OFFLOADS']);D=O/'unified-20261126';W=O/'future-version-20261111';P=O.parent;out=P/'f2-export';out.mkdir(exist_ok=True)
s=json.loads((D/'walk.json').read_text());p=json.loads((D/'plan.json').read_text());b=json.loads((P/'walk.before-f2.json').read_text());old={r.get('attempt') for r in b['attempts']};new=[r for r in s['attempts'] if r.get('attempt') not in old]
def clean(t):return t.replace(str(O),'OFFLOADS').replace(str(O.resolve()),'OFFLOADS').replace(str(pathlib.Path.home()),'BUILD_HOME')
def rd(q):return q.read_text(errors='replace') if q.exists() else ''
rows=[];axs=[]
for r in new:
 rec=W/'receipts'/r['attempt'];so=clean(rd(rec/'stdout.log'));se=clean(rd(rec/'stderr.log'));dest=out/('outputs' if r['ok'] else 'failures');dest.mkdir(exist_ok=True);(dest/(r['module']+'.out')).write_text(so+('\nSTDERR:\n'+se if se else ''))
 elapsed=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(\S+)',rd(rec/'time.log'))
 actual=rd(rec/'exit').strip();assert actual==str(r['exit']),(r['module'],actual,r['exit'])
 rows.append([r.get(k,'') for k in ('module','source_revision','sha256','attempt','exit','wall_seconds','peak_rss_kib','swap')]+[elapsed[1] if elapsed else '',clean(rd(rec/'limits.txt')).strip().replace('\n','; '),rd(rec/'cgroup_memory_peak').strip(),clean(r.get('error',''))])
 for m in re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",so):
  ax=';'.join(x.strip() for x in re.sub(r'\.\{[^}]*\}', '',m[2] or '').split(','));axs.append((r['module'],m[1],ax,r['exit'],r['sha256']));assert not r['ok'] or 'sorryAx' not in ax
for name,header,data in [('RECEIPTS-F2.tsv',('module','source_revision','sha256','attempt','exit','wall_seconds_including_admission','peak_rss_kib','swap','compiler_wall_hms','cgroup_limits','cgroup_memory_peak_bytes','first_error'),rows),('AXIOMS-F2.tsv',('module','declaration','axioms','compile_exit','source_sha256'),axs)]:
 with (out/name).open('w') as f:w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(data)
summary={'source_revision':s['source_revision'],'status':s['status'],'targets':len(p['modules']),'done':len(s['done']),'failed':s['failed'],'blocked':s.get('blocked',[]),'F2_attempts':len(new),'F2_success':sum(r['ok'] for r in new),'retained_before_F2':len(b['done']),'wall_sum_including_admission':round(sum(r['wall_seconds'] for r in new),2),'peak_rss_kib':max(r['peak_rss_kib'] or 0 for r in new),'swaps':sum(r['swap'] or 0 for r in new)}
(out/'SUMMARY-F2.json').write_text(json.dumps(summary,indent=2)+'\n');(out/'PLAN-F2.json').write_text(clean((D/'plan.json').read_text()))
with (out/'STAGED.f2.sha256').open('w') as f:
 for n,v in sorted(p['modules'].items()):
  source=D/'src'/(n.replace('.','/')+'.lean');assert hashlib.sha256(source.read_bytes()).hexdigest()==v['sha256'];f.write(v['sha256']+'  '+n.replace('.','/')+'.lean\n')
with (out/'OBJECTS.f2.sha256').open('w') as f:
 for n in sorted(s['done']):f.write(hashlib.sha256((D/'objects'/(n.replace('.','/')+'.olean')).read_bytes()).hexdigest()+'  '+n.replace('.','/')+'.olean\n')
print(json.dumps(summary))
