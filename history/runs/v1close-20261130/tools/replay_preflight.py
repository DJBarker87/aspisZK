#!/usr/bin/env python3
"""Archive the exact committed manifest and check every host source hash.
This is metadata-only: no Lean invocation, build scope, or object is created.
"""
import csv,io,json,os,pathlib,re,subprocess,tarfile,tempfile
E=pathlib.Path(__file__).resolve().parents[1];root=E.parents[1]
os.chdir(root)
revision=subprocess.check_output(['git','rev-parse','--short=11','HEAD'],text=True).strip()
reader=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def blob(path):
 reader.stdin.write((revision+':'+path+'\n').encode());reader.stdin.flush()
 header=reader.stdout.readline().decode().split()
 assert len(header)==3 and header[1]=='blob',(path,header)
 data=reader.stdout.read(int(header[2]));assert reader.stdout.read(1)==b'\n'
 return data
manifest='evidence/v1close-20261130/REPLAY-ORDER.tsv'
rows=list(csv.DictReader(blob(manifest).decode().splitlines(),delimiter='\t'))
paths=sorted({r['source_path'] for r in rows}|{manifest,'evidence/v1close-20261130/tools/clean_replay.py'})
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
with tempfile.TemporaryFile() as archive:
 with tarfile.open(fileobj=archive,mode='w') as tar:
  for path in paths:
   data=blob(path);info=tarfile.TarInfo(path);info.size=len(data);info.mode=0o644;info.mtime=0
   tar.addfile(info,io.BytesIO(data))
 archive.seek(0)
 command=f'mkdir -p "$HOME/project-offloads/codex-pv-v1close/{revision}/tree" && tar -xf - -C "$HOME/project-offloads/codex-pv-v1close/{revision}/tree"'
 proc=subprocess.run(ssh+[command],stdin=archive,capture_output=True,check=True)
reader.stdin.close();reader.wait()
command=f'python3 "$HOME/project-offloads/codex-pv-v1close/{revision}/tree/evidence/v1close-20261130/tools/clean_replay.py" {revision} final --check-only'
proc=subprocess.run(ssh+[command],capture_output=True,text=True)
output=re.sub(r'/home/[^/\s]+','BUILD_HOME',proc.stdout+proc.stderr)
for part in os.environ['BUILD_SSH'].split('@'):output=output.replace(part,'BUILD_ID')
result={'revision':revision,'manifest_sources':len(rows),'exit':proc.returncode,'output':output,
        'lean_invocations':0,'replay_objects_created':False}
(E/'SOURCE-PREFLIGHT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
raise SystemExit(proc.returncode)
