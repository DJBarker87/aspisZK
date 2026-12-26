"""Stage one local Lean module per focused check, including the emitted definitions."""
from pathlib import Path
import sys
from hashlib import sha256

here = Path(__file__).resolve().parent
work = Path.cwd()
def emission(pkg, ns):
    src = work/pkg/'raw'/ns
    def checked(name):
        path = src/(name+'.lean')
        data = path.read_bytes()
        row = sha256(data).hexdigest()+'  '+str(path.relative_to(work))
        if row not in (here/'sources.sha256').read_text().splitlines():
            raise ValueError("unexpected emission: "+name)
        return data.decode()
    def defs(name):
        s = checked(name).split('@[expose] public section\n')[1]
        assert not any(x in s for x in ['sorry','axiom ', 'opaque '])
        return s
    s = defs('Types')
    if pkg == 'tree':
        s += """
namespace AspisTree13
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => .ok (.Break none)
  | some v => .ok (.Continue v)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) := .ok none
end AspisTree13
"""
    if pkg == 'view':
        return s + defs('Funs').replace('core.option.Option.Insts.', 'AspisTree13.core.option.Option.Insts.')
    if pkg == 'planner':
        # Leave library operations as parameters, with no trusted declarations.
        import re
        template = checked('FunsExternal_Template')
        funs = defs('Funs')
        fields = []
        for name, ty in re.findall(r'^axiom (\S+)\s+([^@]+?)(?=\n\n|\Z)', template, re.M):
            label = name.split('.')[-1]
            if label == 'clone':
                funs = funs.replace(name, '(fun x => ok x)')
                continue
            if label == 'from':
                label = 'strFrom'
            fields.append('  ' + label + ' ' + ty.strip().replace('Type _','Type').replace('\n','\n  '))
            funs = funs.replace(name, 'Lib13.'+label)
        assert len(fields) == 4
        return s + '\nclass Lib13 where\n' + '\n'.join(fields) + '\nset_option linter.concreteInstances false\nvariable [Lib13]\n' + funs
    return s + defs('Funs')

if sys.argv[1] == 'Tree13':
    (work/'src/Tree13.lean').write_text('import Aeneas\nimport keysproof.KeyTreeModel\n'
       + '\nsection\n' + emission('tree','AspisTree13') + '\nend\nend\n' + (here/'Tree.lean.in').read_text())
elif sys.argv[1] == 'View13':
    (work/'src/View13.lean').write_text('import Tree13\nimport Interval\n' + emission('view','AspisView13')
        + (here/'View.lean.in').read_text())
elif sys.argv[1] == 'Plan13':
    (work/'src/Plan13.lean').write_text('import Aeneas\nsection\n' + emission('planner','AspisPlan13')
        + '\nend\nend\n' + (here/'Plan.lean.in').read_text())
elif sys.argv[1] == 'Records13':
    (work/'src/Records13.lean').write_text('import Aeneas\n' + emission('records','AspisRecords13')
        + (here/'Records.lean.in').read_text())
elif sys.argv[1] == 'Sampler13':
    (work/'src/Sampler13.lean').write_text('import Aeneas\n' + emission('sampler','AspisIdentity13'))
elif sys.argv[1] in ('Prf13', 'Bound13'):
    name = sys.argv[1]
    src, dep, new = ('KeyTreePrf', 'KeyTreeModel', 'Tree13') if name == 'Prf13' else (
        'KeyTreeBound', 'KeyTreePrf', 'Prf13')
    (work/'src'/(name+'.lean')).write_text((work/(src+'.lean')).read_text().replace(
        'import keysproof.'+dep, 'import '+new))
else:
    raise SystemExit('unknown module')
