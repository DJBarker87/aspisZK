"""Install committed lane sources by staged, verified atomic replacement.
No objects are copied and no compilation is launched by this script.
"""
from pathlib import Path
import hashlib,json,subprocess,sys
rec=Path(__file__).resolve().parent;root=rec.parent/'lean/refine'
mods=json.loads((rec/'P3-JOIN-R42-ALL-MODULES.json').read_text())
revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
files=[root/(m+'.lean') for m in mods]
rows=[]
for f in files:
 p=f.relative_to(rec.parents[3]);data=subprocess.check_output(['git','show',revision+':'+str(p)])
 assert data==f.read_bytes(),str(f)+' is not committed'
 rows.append(dict(module=f.stem,sha256=hashlib.sha256(data).hexdigest()))
host='dombarker@100.108.41.90';lane='/home/dombarker/project-offloads/future-version-20261111/p0/parse'
stage=lane+'/r42-upload-'+revision[:12]
subprocess.run(['ssh','-o','BatchMode=yes',host,'mkdir -p '+stage],check=True)
subprocess.run(['scp','-q',*map(str,files),host+':'+stage+'/'],check=True)
script='''from pathlib import Path
import json,hashlib
stage=Path('''+repr(stage)+''');dst=Path('''+repr(lane+'/r42-x20-src')+''')
rows='''+repr(rows)+'''
for row in rows:
 p=stage/(row['module']+'.lean')
 assert hashlib.sha256(p.read_bytes()).hexdigest()==row['sha256']
 p.replace(dst/p.name)
 assert hashlib.sha256((dst/p.name).read_bytes()).hexdigest()==row['sha256']
print(json.dumps(dict(source_revision='''+repr(revision)+''',installed=rows,method='staged source files, hash checked before and after atomic rename; no objects copied')))
'''
result=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',host,'python3 -'],input=script,text=True))
(rec/'P3-JOIN-R42-UPLOAD.json').write_text(json.dumps(result,indent=2)+'\n')
print('Installed',len(rows),'committed source files by atomic rename')
