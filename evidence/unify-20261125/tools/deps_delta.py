#!/usr/bin/env python3
"""Refresh compiler dependency data only for new or changed source hashes."""
import argparse,csv,hashlib,json,os,pathlib,subprocess,tempfile
e=pathlib.Path('evidence/unify-20261125')
def table(p):return list(csv.DictReader(p.open(),delimiter='\t'))
def run():
 w=pathlib.Path(os.environ['W']);p=w/'receipts'/os.environ['QUERY_RUN']
 baseline={r['module']:r for r in table(w/'CODEC-DEPENDENCIES.tsv') if r['environment']=='selected'}
 manifest=table(w/'MANIFEST.tsv');changed=[r for r in manifest if r['module'] not in baseline or baseline[r['module']]['sha256']!=r['sha256']]
 assert changed,'no changed query input; reuse earlier dependency evidence'
 files=[]
 for r in changed:
  f=w/'src'/pathlib.Path(*r['module'].split('.')).with_suffix('.lean')
  assert hashlib.sha256(f.read_bytes()).hexdigest()==r['sha256'];files.append(str(f))
 command=['lake','env','env','LEAN_PATH='+os.environ['LEAN_PATH'],'lean','-j1','-M5000','-DElab.async=false','--deps','--deps-json','--stdin']
 with (p/'raw').open('w') as out,(p/'errors').open('w') as err:
  r=subprocess.run(command,input='\n'.join(files)+'\n',text=True,stdout=out,stderr=err)
 assert r.returncode==0,r.returncode
 data=json.loads((p/'raw').read_text())['imports'];assert len(data)==len(changed)
 rows=[]
 for source,result in zip(changed,data):
  assert not result.get('errors'),result
  header=result.get('result?') or result.get('result');assert header is not None
  rows.append(dict(module=source['module'],sha256=source['sha256'],imports=header['imports'],isModule=header['isModule']))
 (p/'imports.json').write_text(json.dumps(dict(mode='selected',modules=rows))+'\n')
def receipt():
 w=pathlib.Path(os.environ['W']);p=w/'receipts'/os.environ['QUERY_RUN'];values=(p/'time').read_text().splitlines()[-1].split('\t')
 row=dict(run=os.environ['QUERY_RUN'],target='CODEC_SELECTED_DEPS',exit=int(os.environ['QUERY_EXIT']),wall_seconds=values[0],peak_rss_kib=values[1],swap=values[2],source_revision=os.environ['QUERY_REVISION'],source_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=5G MemoryMax=6G MemorySwapMax=0 python3 $W/tools/deps_delta.py run; lake env lean -j1 -M5000 -DElab.async=false --deps --deps-json --stdin (only changed source hashes)')
 (p/'result.json').write_text(json.dumps(row)+'\n')
def merge(path):
 old=table(e/'CODEC-DEPENDENCIES.tsv');graphs={mode:{r['module']:dict(module=r['module'],sha256=r['sha256'],imports=json.loads(r['imports']),isModule=r['is_module']=='true') for r in old if r['environment']==mode} for mode in ['before','selected']}
 delta=json.loads(pathlib.Path(path).read_text());assert delta['mode']=='selected'
 for r in delta['modules']:graphs['selected'][r['module']]=r
 manifest={r['module']:r for r in table(e/'MANIFEST.tsv')}
 graphs['selected']={m:r for m,r in graphs['selected'].items() if m in manifest}
 assert set(graphs['selected'])==set(manifest)
 with tempfile.TemporaryDirectory(prefix='pv-unify-deps-') as tmp:
  paths=[]
  for mode,graph in graphs.items():
   p=pathlib.Path(tmp)/(mode+'.json');p.write_text(json.dumps(dict(mode=mode,modules=list(graph.values()))));paths.append(str(p))
  subprocess.run(['python3',str(e/'tools/deps_query.py'),'collect',*paths],check=True)
 print('refreshed changed compiler dependency rows:',len(delta['modules']))
p=argparse.ArgumentParser();p.add_argument('action',choices=['run','merge','receipt']);p.add_argument('path',nargs='?');a=p.parse_args()
if a.action=='run':run()
elif a.action=='receipt':receipt()
else:merge(a.path)
