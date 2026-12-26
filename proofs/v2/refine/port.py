"""Prepare Cells.lean for the V2 verifier refinement against docs/v2-128/lean436.

All soundness model definitions (Sound/* and P4-P10) are now imported directly
from docs/v2-128/lean436; Model.lean, ScanModel.lean, duplicated Sound/* copies,
and inline V2.Sound excerpts are no longer emitted.
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
lean436 = here.parent / 'lean436'
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)


def part(module, first, after):
    text = (lean436 / f'{module}.lean').read_text()
    start = text.index(first)
    return text[start:text.index(after, start)].strip() + '\n'


# Reuse the ported Sound/Powers symbolic square steps for the three required cells.
cells = part('Sound/Powers', '  have h0 := start x', '  exact separate')


def cell(i):
    row = next(r for r in cells.splitlines() if f'have h{i} :=' in r)
    return row[row.index('⟨'):row.index('⟩') + 1]


(out / 'Cells.lean').write_text(f'''import Sound.Powers
namespace V2.Refine
open V2.Sound V2.Sound.Certificate

theorem rootPowers {{K : Type}} [Field K] [CharP K p] (x : K) (hx : x^5 = x+6) :
    x^(2^31 : ℕ) = val x {cell(31)} ∧
    x^(2^32 : ℕ) = val x {cell(32)} ∧
    x^(2^62 : ℕ) = val x {cell(62)} := by
  {cells}
  exact ⟨h31,h32,h62⟩

#print axioms rootPowers
end V2.Refine
''')

# Verify no refinement file duplicates V2.Sound definitions or imports Model/ScanModel.
for lean_file in sorted(here.glob('*.lean')):
    text = lean_file.read_text()
    for bad in ('import Model', 'import ScanModel', 'namespace V2.Sound'):
        if bad in text:
            raise ValueError(f'{lean_file.name}: unexpected duplicated model reference `{bad}`')
