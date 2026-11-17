#!/usr/bin/env python3
"""Run on the host after the axiom audit; stream evidence, never object trees."""
from pathlib import Path
import tarfile,sys,json,hashlib,io
D=Path('/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5')
manifest=[]
with tarfile.open(fileobj=sys.stdout.buffer,mode='w|gz') as tar:
 paths=[]
 for pattern in ['*.py','*.json','*.log','*.pid','bound/lean_path_*.txt','unbound/lean_path_*.txt','delta/*.py','delta/*.json','delta/*.log','scratch/*.json','axioms/*.json','axioms/src/*.lean','flat-types/*.json','flat-types/src/*.lean','scratch/src/*.lean']:
  paths+=list(D.glob(pattern))
 for p in sorted(set(paths)):
  if not p.is_file():continue
  b=p.read_bytes();rel=str(p.relative_to(D));manifest.append(dict(path=rel,sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)));info=tarfile.TarInfo(rel);info.size=len(b);tar.addfile(info,io.BytesIO(b))
 b=(json.dumps(manifest,indent=2)+'\n').encode();info=tarfile.TarInfo('collected-manifest.json');info.size=len(b);tar.addfile(info,io.BytesIO(b))
