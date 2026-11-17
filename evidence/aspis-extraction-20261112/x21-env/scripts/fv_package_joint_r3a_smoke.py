#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import csv,pathlib,re,sys
out=pathlib.Path(sys.argv[1]); src=out/'src'
shared=[r['name'] for r in csv.DictReader((out/'shared-names.tsv').open(),delimiter='\t') if r['decision']=='shared' and r['kind']=='function']
code='module\npublic import AspisX1.Funs\npublic import AspisX2.Funs\nset_option pp.fullNames true\n'
checks=[]
for ns in ['AspisX1','AspisX2']:
    s=(src/ns/'Funs.lean').read_text(); chosen=[]
    for block in re.split(r'(?=^def )',s,flags=re.M)[1:]:
        name=re.match(r'def\s+(\S+)',block).group(1)
        if any(n in block for n in shared): chosen.append(ns+'.'+name)
        if len(chosen)==3: break
    assert len(chosen)==3
    checks+=chosen
for n in checks+shared: code+=f'#print axioms {n}\n'
(src/'JointSmoke.lean').write_text(code)
(src/'NativePlant.lean').write_text('module\npublic import Aeneas\n#check X19_planted_missing_constant\n')
(out/'axiom-targets.txt').write_text('\n'.join(checks+shared)+'\n')
