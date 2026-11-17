from pathlib import Path
import tarfile,sys,json,hashlib,io
D=Path('/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7');manifest=[]
with tarfile.open(fileobj=sys.stdout.buffer,mode='w|gz') as tar:
 paths=[]
 for pat in ['*.json','*.log','*.py','audits/*.json','audits/src/*.lean'] : paths+=list(D.glob(pat))
 for p in sorted(set(paths)):
  b=p.read_bytes();rel=str(p.relative_to(D));manifest.append(dict(path=rel,sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)));info=tarfile.TarInfo(rel);info.size=len(b);tar.addfile(info,io.BytesIO(b))
 b=json.dumps(manifest,indent=2).encode();info=tarfile.TarInfo('collected-manifest.json');info.size=len(b);tar.addfile(info,io.BytesIO(b))
