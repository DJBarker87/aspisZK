"""Reuse the two slice-copy proofs for trace construction before hashing."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
out = StringIO()
with redirect_stdout(out):
    runpy.run_path(str(root / "clientproof2/packing.py"))
s = out.getvalue()
raw = (root/'xclient/raw/AspisV2Client/Funs.lean').read_text()
begin = raw.index('let nf_in :=', raw.index('def aspis_statement.pool_v1.f5w24_trace.build_common_24\n'))
body = raw[begin:raw.index('let s8 ←',begin)].replace('input.nullifier_key','l').replace('input.salt','r')
print(s[:s.index('def firstTen')].replace('namespace V2.ClientProof','namespace V2.ClientProof.Construction'))
print('open aspis_statement.pool_v1.f5w24_trace')
print('def nfWords (l r : Words) : Result (Array U32 20#usize) := do')
print('  ' + body.rstrip().replace('\n              ', '\n  '))
print('  ok nf_in2')
for n, claim, fn in [(20,'nfWords l r = .ok t','nfWords'),
                     (22,'''∀ v a, note_input_24 l r v a = (do
        let u ← Array.update t 20#usize v
        Array.update u 21#usize a)''','note_input_24')]:
    proof = s[s.index(f'theorem pack{n}'):s.index(f'theorem pack{n+2}')]
    proof = proof[:proof.index('∧')+1]+'\n      '+claim+proof[proof.index(' := by'):]
    proof = proof.replace(f'pack{n}',f'input{n}').replace('derive_nullifier_state_24',fn).replace('note_commitment_24',fn)
    print(proof)
print('''#print axioms input20
#print axioms input22
end V2.ClientProof.Construction''')
