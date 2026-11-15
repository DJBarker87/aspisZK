# Status: target not yet established
import base64,sys
from pathlib import Path
src,out,tag=sys.argv[1:]; lines=Path(src).read_text().splitlines(); hit=None
for i,l in enumerate(lines):
 if l.startswith('Program data: '):
  f=l[14:].split(' ')
  if base64.b64decode(f[0])==tag.encode(): hit=i; break
assert hit is not None
f=lines[hit][14:].split(' '); index=1 if tag=='F3D' else 3
v=bytearray(base64.b64decode(f[index])); v[0]^=1; f[index]=base64.b64encode(v).decode()
flipped=lines.copy(); flipped[hit]='Program data: '+' '.join(f)
Path(out+'-flip.txt').write_text('\n'.join(flipped)+'\n')
dropped=lines.copy(); dropped.pop(hit);Path(out+'-drop.txt').write_text('\n'.join(dropped)+'\n')
print('Status: target not yet established');print('record line',hit,'tag',tag,'one byte flipped; one call dropped')
