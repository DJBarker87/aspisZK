#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import pathlib,sys,csv
out=pathlib.Path(sys.argv[1]); log=(out/'native/JointSmoke.log').read_text()
shared=[r['name'] for r in csv.DictReader((out/'shared-names.tsv').open(),delimiter='\t') if r['decision']=='shared' and r['kind']=='function']
def gate(s):
    assert ': error' not in s
    for n in (out/'axiom-targets.txt').read_text().splitlines(): assert "'"+n+"' depends on axioms:" in s, 'missing axioms target '+n
    for n in shared:
        assert '['+n+']' in s, 'shared axiom not under its one global name '+n
        assert 'AspisX1.'+n not in s and 'AspisX2.'+n not in s, 'duplicate shared axiom'
try: gate(log.replace(shared[0],'X19_planted_removed_name'))
except AssertionError as e: plant='Axioms plant FIRED: '+str(e)
else: raise RuntimeError('axioms plant escaped')
gate(log)
(out/'native/axioms-gate.txt').write_text('Status: target not yet established\n'+plant+'\nAxioms real PASS\n')
