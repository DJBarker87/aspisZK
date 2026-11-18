#!/usr/bin/env python3
"""Status: target not yet established. Collect measurement records, no proof."""
from pathlib import Path
import shutil,json,hashlib,re
W=Path.home()/'project-offloads/future-version-20261111';D=W/'f2-r3a';E=D/'evidence';E.mkdir()
def cp(p,q):
 q=E/q;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for n in ['artifact-inputs.sha256','signature-diff.txt','signature-plant.txt','sigcheck.txt','package-diff.txt','replay-inputs.sha256','specs-reused.sha256','replay-outputs.sha256']:
 cp(D/n,Path(n))
for n in ['inputs.sha256','exit.txt','lean-version.txt','link.txt']:
 cp(D/'build'/n,Path('build')/n)
for sub in ['full','extension']:
 for n in ['replay.txt','unit-replay.txt','generate.txt']:
  if (D/sub/n).exists():cp(D/sub/n,Path(sub)/n)
 for run in ['run','run-unit']:
  p=D/sub/run
  if p.exists():
   for n in ['compare.txt','runs.txt','inputs.sha256','exe.sha256']:
    if (p/n).exists():cp(p/n,Path(sub)/run/n)
for p in (D/'extension/specs').glob('*'):cp(p,Path('extension/specs')/p.name)
for p in (D/'plants').glob('*'):cp(p,Path('plants')/p.name)
for name in ['checkpoint-occupied-0','checkpoint-occupied-8','withdrawal-N0-seed1-genesis-marker-absent-hint-canonical','withdrawal-N0-seed1-genesis-marker-absent-hint-wrong']:
 for ext in ['fixture','rust']:cp(D/'extension/fx'/f'{name}.{ext}',Path('selected')/f'{name}.{ext}')
 cp(D/'extension/run'/f'{name}.lean',Path('selected')/f'{name}.lean')
# Hash every retained host output; path relative to W/f2-r3a.
with (E/'host-outputs.sha256').open('w') as h:
 for sub in ['full/fx','full/unit','full/run','full/run-unit','extension/specs','extension/fx','extension/run','pkg','bin']:
  for p in sorted((D/sub).rglob('*')):
   if p.is_file():h.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(D))+'\n')
with (E/'reference-inputs.sha256').open('w') as h:
 for p in [W/'f2/bin'/n for n in ['f2_compare.py','f2_run.sh','f2_unit_run.sh','f2_sigcheck.py']]+[W/'f2/r2i/bin'/n for n in ['f2_compile.sh','f2_link.sh']]+list((W/'f2/r2i/bin-tools').glob('*'))+list((W/'f2/obj-closure').glob('*.o')):
  h.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(W))+'\n')
rows=[]
for p in sorted((W/'receipts').glob('F2R3A-*')):
 if not (p/'exit').exists():continue
 shutil.copytree(p,E/'receipts'/p.name)
 t=(p/'time.log').read_text();wall=re.search(r'Elapsed .*?: (.+)',t).group(1);rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1)
 peak=(p/'cgroup_memory_peak').read_text().strip()
 rows.append([p.name,(p/'exit').read_text().strip(),wall,rss,peak])
(E/'attempts.tsv').write_text('attempt\texit\twall\tpeak_rss_KiB\tcgroup_peak_bytes\n'+'\n'.join('\t'.join(r) for r in rows)+'\n')
print((E/'attempts.tsv').read_text())
