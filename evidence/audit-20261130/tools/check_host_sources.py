#!/usr/bin/env python3
"""Small capped preflight: compare reused unified source/object pins with this audit closure."""
import csv,hashlib,json,pathlib,sys
E=pathlib.Path(__file__).resolve().parents[1]; H=pathlib.Path.home();U=H/'project-offloads/unified-20261126'
known={}
for line in (U/'OBJECTS.sha256').read_text().splitlines():
    h,p=line.split(maxsplit=1);known[p.strip().lstrip('*')]=h
rebuilt={}
for attempt in json.loads((U/'walk.json').read_text())['attempts']:
    if attempt.get('ok') and attempt.get('exit')==0:rebuilt[attempt['module']]=attempt['sha256']
errors=[];n=0;legacy=0;rebuilt_count=0;pins=[]
for r in csv.DictReader((E/'CLOSURE.tsv').open(),delimiter='\t'):
    if r['module'].startswith('Audit'):continue
    rel=r['module'].replace('.','/')
    source=U/'src'/(rel+'.lean'); obj=U/'objects'/(rel+'.olean')
    if not source.exists() or hashlib.sha256(source.read_bytes()).hexdigest()!=r['sha256']:
        errors.append([r['module'],'source mismatch or missing']);continue
    if not obj.exists():
        errors.append([r['module'],'object missing']);continue
    digest=hashlib.sha256(obj.read_bytes()).hexdigest()
    if digest==known.get(rel+'.olean'): legacy+=1
    elif rebuilt.get(r['module'])==r['sha256']:rebuilt_count+=1
    else:
        errors.append([r['module'],'no matching successful source receipt']);continue
    pins.append({'module':r['module'],'source_sha256':r['sha256'],'object_sha256':digest})
    n+=1
out={'modules_matching_source_and_object_pin':n,'legacy_object_manifest_matches':legacy,
     'later_successful_source_receipts':rebuilt_count,'errors':errors,'pins':pins}
print(json.dumps(out,indent=2))
sys.exit(bool(errors))
