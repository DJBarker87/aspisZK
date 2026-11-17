"""Regenerate the imported changed-theorem audit. --check validates exactly."""
from pathlib import Path
import re,json,sys
rec=Path('docs/research/future-version/refine');out=Path('docs/research/future-version/lean/refine')
mods=json.loads((rec/'P3-JOIN-R40-MODULES.json').read_text())
mods=[m for m in mods if m!='AspisPinnedRound40Audit']
names=[n for m in mods for n in re.findall(r'^theorem (\w+)',(out/(m+'.lean')).read_text(),re.M)]
s=''.join('import '+m+'\n' for m in mods)+'\n/-! Imported audit of the complete Round 40 changed theorem set. -/\n'
for n in names:s+=f'#check @AspisRefine.PinnedArithmetic.{n}\n#print axioms AspisRefine.PinnedArithmetic.{n}\n'
p=out/'AspisPinnedRound40Audit.lean'
if '--check' in sys.argv:assert p.read_text()==s
else:p.write_text(s)
print(len(mods),'proof modules;',len(names),'theorem audits')
