#!/usr/bin/env python3
"""Read-only receipt collection. Does not launch compiles."""
import hashlib, json, pathlib, re, subprocess
ROOT = pathlib.Path(__file__).resolve().parent
W = '/home/dombarker/project-offloads/future-version-20261111'
remote = """import glob,json,pathlib
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
r={}
for d in sorted((W/'receipts').glob('rr-r98-*')):
 r[d.name]={p.name:p.read_text() for p in sorted(d.iterdir()) if p.is_file()}
print(json.dumps(r))
"""
raw = subprocess.check_output(['ssh','-o','BatchMode=yes','dombarker@100.108.41.90','python3 -'],input=remote.encode())
receipts = json.loads(raw)
entries = []
for attempt, files in receipts.items():
    out = files['stdout.log']; timing = files['time.log']
    sh = re.search(r'^([0-9a-f]{64})  .*?/([^/]+)\.lean$',out,re.M)
    line = next(x for x in out.splitlines() if x.startswith('LEAN_PATH='))
    entries.append(dict(attempt=attempt,target=sh[2],source_sha256=sh[1],
      source_revision=re.search(r'^source_revision=(.*)$',out,re.M)[1],
      exit=int(files['exit'].strip()),LEAN_PATH=line.split('=',1)[1],
      wall=re.search(r'Elapsed .*?: (.*)',timing)[1],
      peak_RSS_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing)[1]),
      swaps=int(re.search(r'Swaps: (\d+)',timing)[1]),
      command=['FV_CAP_G=8','bash',W+'/fv_slot.sh',attempt,'180','bash',W+'/p0/rr/rr50-compile.sh',sh[2],re.search(r'^source_revision=(.*)$',out,re.M)[1]],
      axioms=[x for x in out.splitlines() if 'depends on axioms:' in x],receipt=files))
final=[]
for p in sorted((ROOT.parent/'lean/refine').glob('AspisRR98*.lean')):
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    hits=[a for a in entries if a['source_sha256']==sha and a['exit']==0 and 'sorryAx' not in a['receipt']['stdout.log']]
    assert hits,(p.name,len(hits))
    hits.sort(key=lambda a: a["attempt"].startswith("rr-r98-final-"),reverse=True)
    assert hits[0]["attempt"].startswith("rr-r98-final-"),p.name
    final.append(dict(file=str(p.relative_to(ROOT.parents[3])),sha256=sha,successful_attempt=hits[0]['attempt']))
record=dict(merged_target='556e943dea26bfc23b66d07d1afa523eeff2901d',initial_merge_base='f0cf24fc924d132338d14963f4c2971613eae928',client_pin='aee17fea8c4c1a015fe04de70cef1a283be2519e',
 environment='X20 e5c6d4de07d',base_path_sha256='f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2',
 attempts=entries,final=final,
 instrumentation_note='rr-r98-parser-2 printed source_revision=067 in error; its exact source hash is committed at 2f2e9ca5fcb. It is not final evidence; rr-r98-parser-3 and the final replay use exact revisions.')
(ROOT/'RR-LEAN-ROUND98-RECEIPTS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'attempts':len(entries),'final':final},indent=2))
