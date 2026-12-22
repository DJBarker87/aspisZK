"""Select the field reader and one-round calculation from PIN-5 sources."""
from pathlib import Path
import hashlib
import sys

v2 = Path(__file__).resolve().parents[1]
src = Path(sys.argv[1]) / 'src'
sums = {r[0]:r[-1] for r in map(str.split,(v2/'coupling3/imports.tsv').read_text().splitlines()[1:])}
def read(name):
    data = (src/(name+'.lean')).read_bytes()
    if hashlib.sha256(data).hexdigest()!=sums[name]:
        raise ValueError(name)
    return data.decode().splitlines(keepends=True)

for name in ('ErrorSurface5','Checkpoints6','CopyHelperRefine5','AttemptRefine5','Prover4Base'):
    if not Path('src',name+'.lean').exists():
        Path('src',name+'.lean').write_text(''.join(read(name)))
wire = read('WireAssemblyPart1')
hr = read('HidingElimRefine')
parts = [wire[16:29],hr[104:111],wire[90:100],wire[343:362],wire[372:376],
         wire[469:592],wire[1357:1390]]
Path('src/RoundRead.lean').write_text('import Prover4Base\n' + '\n'.join(''.join(s) for s in parts)
    + '\n#print axioms finish_relation_round_g_refines\nend\nend V2.ProverRefine4\n')
