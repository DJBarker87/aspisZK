#!/usr/bin/env python3
"""Small capped preflight: compare reused unified source/object pins with this audit closure."""
import csv,hashlib,json,pathlib,sys
E=pathlib.Path(__file__).resolve().parents[1]; H=pathlib.Path.home();U=H/'project-offloads/unified-20261126'
known={}
for line in (U/'OBJECTS.sha256').read_text().splitlines():
    h,p=line.split(maxsplit=1);known[p.strip().lstrip('*')]=h
errors=[];n=0
for r in csv.DictReader((E/'CLOSURE.tsv').open(),delimiter='\t'):
    if r['module'].startswith('Audit'):continue
    rel=r['module'].replace('.','/')
    source=U/'src'/(rel+'.lean'); obj=U/'objects'/(rel+'.olean')
    if not source.exists() or hashlib.sha256(source.read_bytes()).hexdigest()!=r['sha256']:
        errors.append([r['module'],'source mismatch or missing']);continue
    if not obj.exists() or hashlib.sha256(obj.read_bytes()).hexdigest()!=known.get(rel+'.olean'):
        errors.append([r['module'],'object manifest mismatch or missing']);continue
    n+=1
out={'modules_matching_source_and_object_pin':n,'errors':errors}
print(json.dumps(out,indent=2))
sys.exit(bool(errors))
