#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
X=$W/x7f
python3 -I "$X/compare.py"
diff -ru --exclude=__pycache__ --exclude=trust "$W/r2i/x7/bin" "$X/bin" > "$X/comparison/r2i-to-candidate.diff" || test "$?" = 1
diff -qr "$W/x7/bin/trust" "$X/bin/trust" > "$X/comparison/installed-trust.diff"
(cd "$X/bin" && find . -type f ! -path '*/__pycache__/*' | LC_ALL=C sort | xargs sha256sum) > "$X/comparison/bin-inputs.sha256"
(cd "$X/trust-rehearsal" && find . -type f | LC_ALL=C sort | xargs sha256sum) > "$X/comparison/trust-rehearsal.sha256"
for D in "$W/x7/bin" "$W/r2i/x7/bin"; do
 N=installed; [ "$D" = "$W/r2i/x7/bin" ] && N=r2i
 (cd "$D" && find . -type f ! -path '*/__pycache__/*' | LC_ALL=C sort | xargs sha256sum) > "$X/comparison/$N-inputs.sha256"
done
find "$X/runs" -type d \( -name target -o -name "target-*" \) -prune -print > "$X/comparison/compiler-caches-removed.txt"
while IFS= read -r D; do rm -rf "$D"; done < "$X/comparison/compiler-caches-removed.txt"
# Only lane-owned Python bytecode; no compiler cache is retained after completed run.
find "$X/bin" -type d -name __pycache__ -prune -exec rm -rf {} +
(cd "$X/bin" && find . -type f | LC_ALL=C sort | xargs sha256sum) > "$X/comparison/bin.sha256"
sha256sum "$X/comparison/bin.sha256" > "$X/comparison/bin-manifest.sha256"
for F in "$X/src-f75314f3394/"FROZEN*; do printf "%s\t%s\n" "${F##*/}" "$(cat "$F")"; done > "$X/comparison/source-pins.txt"
find "$X/target" -mindepth 1 -maxdepth 1 -type d > "$X/comparison/remaining-compiler-targets.txt"
python3 - "$W" <<'PY'
from pathlib import Path
import sys,json,hashlib
w=Path(sys.argv[1]);x=w/'x7f';out=x/'comparison'
rows=['Status: target not yet established','program\tJSON path\tR2I value\tX7F value']
for p in ['verifier','pool']:
 a=json.load(open(w/f'r2i/x7/runs/f75314f3394/{p}/charon/out.llbc'));b=json.load(open(x/f'runs/f75314f3394/{p}/charon/out.llbc'))
 def walk(a,b,path=''):
  if a==b:return
  if type(a)==type(b)==dict and a.keys()==b.keys():
   for k in a:walk(a[k],b[k],path+'/'+str(k))
  elif type(a)==type(b)==list and len(a)==len(b):
   for i,(c,d) in enumerate(zip(a,b)):walk(c,d,path+'/'+str(i))
  else:
   def fmt(v):
    s=json.dumps(v);return s if len(s)<400 else 'sha256='+hashlib.sha256(s.encode()).hexdigest()+' length='+str(len(s))
   rows.append(f'{p}\t{path}\t{fmt(a)}\t{fmt(b)}')
 walk(a,b)
(out/'llbc-differences.tsv').write_text('\n'.join(rows)+'\n')
# Keep every receipt and an explicit summary with authoritative outer exits.
r=['Status: target not yet established','attempt\texit\twall\tpeak RSS KiB\tcgroup peak B']
import shutil
for p in sorted((w/'receipts').glob('X7F-*')):
 if not (p/'exit').exists():continue
 dest=x/'receipt-record'/p.name;dest.parent.mkdir(exist_ok=True);shutil.copytree(p,dest)
 t=(p/'time.log').read_text();wall=next((l.split(': ',1)[-1].strip() for l in t.splitlines() if 'Elapsed (wall clock)' in l),'?');rss=next((l.split(':')[-1].strip() for l in t.splitlines() if 'Maximum resident' in l),'?')
 r.append('\t'.join([p.name,(p/'exit').read_text().strip(),wall,rss,(p/'cgroup_memory_peak').read_text().strip()]))
(out/'attempts.tsv').write_text('\n'.join(r)+'\n')
PY
