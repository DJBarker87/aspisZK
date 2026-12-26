"""Render the checked-in execution terms from the pinned Aeneas emission on stdin."""
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(__file__).parent
data = sys.stdin.buffer.read()
assert sha256(data).hexdigest() == 'd43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1'
defs = dict(re.findall(r'^def (\S+)(.*?)(?=\n\n)', data.decode(), re.M | re.S))
inst = 'aspis_coredigestDigest32Inst'
names = {k: k.split('.', 2)[2].replace('.', '_') for k,v in defs.items()
         if k.startswith('aspis_r1_cost_probe.f5w24_') and inst in v}
pattern = r'\b(' + '|'.join(map(re.escape, names)) + r')\b(?!\.)'
previous = 'Explicit'
seen = set()
for group in 'Rounds Parents Pair State Sampler Verifier'.split():
    source = (root / f'Host{group}.lean').read_text()
    lines = [f'import {previous}', '', 'namespace V2.Refine.Explicit',
             'open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error',
             'noncomputable section', 'set_option maxRecDepth 4096', '']
    for chunk in source.split('reflect_execution ')[1:]:
        k = chunk.splitlines()[0]
        assert k not in seen
        seen.add(k)
        name = names[k]
        args = re.search(r'theorem obs_\w+ : ∀ (.*),',chunk)[1]
        sig, body = defs[k].split('  := do\n')
        sig = sig.replace('{H : Type _} ('+inst+' : aspis_core.digest.Digest32 H)', '')
        sig = re.sub(r'\bH\b', 'SolanaDigest', sig).replace('\n  Result ', '\n  Program ')
        body = re.sub(pattern,lambda m: names[m[0]],body)
        body = body.replace(inst+'.digest_into','hostInto').replace(inst+'.digest','hostDigest')
        body = body.replace(inst+')','sha)')
        body = re.sub(r'(?<=\s)'+inst+r'\b', '',body)
        body = re.sub(r'^  loop$', '  Program.iter', body, flags=re.M)
        body = re.sub(r'(?<![.\w])ok\b','pure',body)
        body = body.replace('let pts :=', 'let pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=')
        # Keep a conditional on the left of one bind, as in the emission.
        block = body.splitlines()
        for i,line in enumerate(block):
            if line.lstrip().startswith('if ') and block[i-1].endswith('←'):
                depth = len(line) - len(line.lstrip())
                j = next(j for j in range(i+1,len(block))
                         if len(block[j]) - len(block[j].lstrip()) < depth)
                block[i] = line.replace('if ', '(if ', 1)
                block[j-1] += ')'
        body = chr(10).join(block)
        if name in ('read_row', 'read_state_f5_with_slices', 'PreparedF5W24_from_proof_with_slices'):
            lines.append('set_option maxHeartbeats 1500000 in')
        lines.extend([f'def {name}{sig}  := do\n{body}', '',
                      f'theorem exact_{name} : ∀ {args},',
                      f'    {name} {args} = Code.{k} {args} := by',
                      f'  intro {args}', '  rfl','',
                      f'#print axioms exact_{name}', ''])
    previous = 'Explicit' + group
    out = '\n'.join(lines + ['end', 'end V2.Refine.Explicit', ''])
    (root / (previous + '.lean')).write_text(re.sub(r' +\n','\n',out))
assert len(seen) == len(names) == 48
