#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import runpy,sys,json,shutil
from pathlib import Path
sys.argv=['run.py','helpers-only'];g=runpy.run_path(str(Path(__file__).with_name('run.py')));D=g['D'];P=D/'mixed-probe';P.mkdir(exist_ok=False);O=P/'out';O.mkdir()
for m in json.loads((D/'library-order.json').read_text()):
 rel=m.replace('.','/')
 for p in (D/'aeneas-objs'/rel).parent.glob(Path(rel).name+'.*'):
  dest=O/p.relative_to(D/'aeneas-objs');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dest)
src=P/'Mixed.lean';src.write_text('module\nimport Aeneas\n#check Aeneas.Std.Discriminant.read_discriminant\n')
g['lean']('mixed-path-probe',src,P,str(O)+':'+g['OLD'],expect=1)
