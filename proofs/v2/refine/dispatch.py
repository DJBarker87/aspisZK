# Emit ordinary theorem statements and proofs for the 48 fixed entry points.
from pathlib import Path
import re

root = Path(__file__).parent
previous = 'Dispatch'
count = 0
for group in 'Rounds Parents Pair State Sampler Verifier'.split():
    source = (root / f'Host{group}.lean').read_text()
    result = [f'import {previous}', '', 'namespace V2.Refine',
              'open Aeneas Aeneas.Std AspisV2', 'set_option maxRecDepth 4096',
              'set_option linter.unusedSimpArgs false', 'set_option linter.unusedTactic false',
              'set_option linter.unreachableTactic false', '']
    for body in source.split('reflect_execution ')[1:]:
        target = body.splitlines()[0]
        name, args = re.search(r'theorem obs_(\w+) : ∀ (.*),', body).groups()
        sub = re.findall(r'\bobs_(\w+)', body.split('simp only')[1].split(']')[0])
        rules = ['Program.run', 'run_if', 'run_dite', 'run_option', 'run_result', 'run_branch',
                 'observe_tuple', 'erase_tuple', 'Aeneas.Std.uncurry', 'eq_rec_constant']
        rules.extend('dispatch_' + dep for dep in sub)
        result.extend([f'theorem dispatch_{name} (handler : Handler) : ∀ {args},',
                       f'    (Code.{target} {args}).run handler =',
                       f'    {target} (dispatch handler) {args} := by',
                       f'  intro {args}', f'  unfold Code.{target} {target}',
                       '  expandBranches', '  all_goals simp only [' + ',\n    '.join(rules) + ']',
                       '  all_goals rfl', '', f'#print axioms dispatch_{name}', ''])
        count += 1
    previous = 'Dispatch' + group
    (root / (previous + '.lean')).write_text('\n'.join(result + ['end V2.Refine', '']))
assert count == 48
