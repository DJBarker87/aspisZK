from pathlib import Path
import subprocess,hashlib,json
rec=Path(__file__).parent;revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
files=list((rec.parent/'lean/refine').glob('AspisPinnedProduct*.lean'))+[rec.parent/'lean/refine/AspisPinnedFinalProduct.lean']
lane='/home/dombarker/project-offloads/future-version-20261111/p0/parse';stage=lane+'/r43-stage-'+revision[:12];host='dombarker@100.108.41.90'
subprocess.run(['ssh','-o','BatchMode=yes',host,'mkdir -p '+stage],check=True)
subprocess.run(['scp',*map(str,files),host+':'+stage+'/'],check=True)
script='from pathlib import Path\nimport hashlib,json\nlane=Path('+repr(lane)+');stage=Path('+repr(stage)+')\nrows=[]\n'
for f in files:
 h=hashlib.sha256(f.read_bytes()).hexdigest();assert f.read_bytes()==subprocess.check_output(['git','show',revision+':'+str(f.resolve().relative_to(Path.cwd()))])
 script+=f"p=stage/{f.name!r};assert hashlib.sha256(p.read_bytes()).hexdigest()=={h!r};p.replace(lane/'r43-x20-src'/{f.name!r});rows.append(dict(file={f.name!r},sha256={h!r}))\n"
script+="manifest={r['sha256']: "+repr(revision)+" for r in rows}\nf=lane/'r43-source-revisions.json.new';f.write_text(json.dumps(manifest));f.replace(lane/'r43-source-revisions.json')\nprint(json.dumps(rows))\n"
r=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',host,'python3 -'],input=script,text=True))
(rec/'P3-JOIN-R43-UPLOAD.json').write_text(json.dumps(dict(source_revision=revision,method='staged hash-checked atomic rename',sources=r),indent=2)+'\n')
