from pathlib import Path
import subprocess,json,hashlib,collections,tarfile,re
D=Path('/tmp/rebuild-x20'); hs=json.loads((D/'host-sources.json').read_text()); cls=json.loads((D/'import-classification.json').read_text()); affected=set(json.loads((D/'affected.json').read_text()));graph=json.loads((D/'graph.json').read_text());meta=json.loads((D/'committed.json').read_text()); pre='docs/research/future-version/lean/refine/'
land={}
for r in meta['sources']:
 p=r['path']
 if p.startswith(pre):
  rel=p[len(pre):]
  if rel.startswith('bind/'):rel=rel[5:]
  land[rel[:-5].replace('/','.')]=r
wanted=set().union(*(set(r['affected']) for r in cls))|set(land);wanted={m for m in wanted if not m.startswith(('AspisX1.','AspisX2.'))}
wanted |= {m for row in cls for m in row['pure'] if m.startswith('R0P.')}
# Read only candidate committed blobs, preserving bytes; no working-tree substitutions.
index=subprocess.check_output(['git','ls-files','-s','*.lean']).decode().splitlines();candidates=[]
names={m.split('.')[-1]+'.lean' for m in wanted}
for l in index:
 h,p=l.split('\t',1)
 if Path(p).name in names:candidates.append((h.split()[1],p))
proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE); cache={};byhash=collections.defaultdict(list)
for oid,p in candidates:
 if oid not in cache:
  proc.stdin.write((oid+'\n').encode());proc.stdin.flush();hdr=proc.stdout.readline();n=int(hdr.split()[2]);b=proc.stdout.read(n);assert proc.stdout.read(1)==b'\n';cache[oid]=b
 byhash[hashlib.sha256(cache[oid]).hexdigest()].append((p,oid))
proc.stdin.close();proc.wait()
selected={};missing=[]
for m in sorted(wanted):
 if m in land:
  r=land[m];b=(D/'stage'/r['path']).read_bytes();p=r['path'];host=None
 else:
  options=[r for r in hs if r['module']==m and r['sha256'] in byhash]
  options.sort(key=lambda r:(not '/p0/bind/src/' in r['path'],not '/p0/env/src/' in r['path'],not '/x6/ported-src/' in r['path'],r['path']))
  if not options:missing.append(dict(module=m,host=[r for r in hs if r['module']==m]));continue
  r=options[0];cands=byhash[r['sha256']];cands.sort(key=lambda v:('evidence/' in v[0],len(v[0])));p,oid=cands[0];b=cache[oid];host=r['path']
 sha=hashlib.sha256(b).hexdigest();selected[m]=dict(module=m,committed_path=p,source_sha256=sha,host_source=host,landed=m in land)
 out=D/'src'/Path(m.replace('.','/')+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b)
 # Lean imports occur in the header; remove comments to avoid doc examples.
 txt=b.decode();txt=re.sub(r'/\-.*?\-/','',txt,flags=re.S);txt=re.sub(r'--[^\n]*','',txt)
 deps=[]
 for line in txt.splitlines():
  mt=re.match(r'\s*(?:(?:public|meta)\s+)*import\s+(.+)',line)
  if mt:deps+=mt.group(1).split()
 graph[m]=deps;selected[m]['imports']=deps
(D/'source-plan.json').write_text(json.dumps(dict(revision=meta['revision'],modules=list(selected.values()),missing=missing),indent=2));(D/'build-graph.json').write_text(json.dumps(graph));print('wanted',len(wanted),'landed',len(land),'selected',len(selected),'missing',len(missing));print('Missing source names:', ', '.join(x['module'] for x in missing))
with tarfile.open(D/'build-sources.tar.gz','w:gz') as t:t.add(D/'src',arcname='src')
