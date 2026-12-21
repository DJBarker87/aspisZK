"""Compute the MODEL5 import closure over the PIN-3 wire grammar and prover emission."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODEL4 = ROOT.parent / 'model4'
sys.path.insert(0, str(MODEL4))
import profile4
import certificate
import emission


def strip_pin2_prover(module, source):
    """Drop unused transitive imports of PIN-2 AspisV2Prover in the MODEL5 closure.

    Matches the pure-math slices already used by docs/v2-128/priv3/extend.py for
    LazyCoinsAndSetup and TraceNoiseFull, and removes the unused ProverMerkle import
    from LogUpPole. No theorem statement used by multirho, model, model4, or model5
    changes.
    """
    if module == 'LogUpPole':
        if 'import ProverMerkle\n' not in source:
            raise ValueError('expected import ProverMerkle in LogUpPole')
        return source.replace('import ProverMerkle\n', '', 1)
    if module == 'LazyCoinsAndSetup':
        return (
            source[source.index('import Priv.P11.Slots'):source.index('/-! ## A3')]
            .replace('open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2', 'open V2.Sound')
            + source[source.index('/-- Attempt index owning'):source.index('/-- **Interactive-game')]
            + '#print axioms fill_and_finish_indep_after_stop\nend\nend V2.ProverRefine3\n'
        )
    if module == 'TraceNoiseFull':
        return (
            'import Priv.P9.Expanders\nnoncomputable section\nnamespace V2.ProverRefine3\n'
            'open V2.Sound V2.ZK.Hybrid.Lazy.PrivateDraws\nopen scoped Classical V2.Sound.Concrete\n'
            'abbrev RDigest := V2.Sound.RO.Digest\n'
            + source[source.index('def first8Digest'):source.index('private theorem uniform_tail_map')]
            + 'end V2.ProverRefine3\n'
        )
    return source


def selection(bm, ix, g, obs):
    ix, g, obs = ix.copy(), g.copy(), obs.copy()
    for path in MODEL4.glob('*.lean'):
        ix['model4.' + path.stem] = ('model4', path)
    for path in ROOT.glob('*.lean'):
        ix['model5.' + path.stem] = ('model5', path)
    for m, s in certificate.generate():
        g['model4.' + m] = ('model4-fixture', 'generated:model4/' + m + '.lean',
                            s.encode(), 'docs/v2-128/model4/certificate.py')
    for m, digest in emission.OUTPUT.items():
        deps = {'TypesExternal': [], 'Types': ['TypesExternal'], 'FunsExternal': ['Types'],
                'Funs': ['Types', 'FunsExternal']}[m]
        obs['FGProver.' + m] = dict(rule='model4-prover', source_path='emit:FGProver/' + m + '.lean',
                                    sha256=digest, origin='docs/v2-128/model4/emission.py',
                                    deps=['Aeneas'] + ['FGProver.' + d for d in deps])
    roots = ['model4.WireAudit', 'model4.WorkBounds', 'model5.Probe']
    rows, _, _ = bm.compute_closure(roots, ix, g, obs)
    for row in rows:
        m = row['module']
        if m in g:
            src = g[m][2].decode()
        elif m in ix:
            src = ix[m][1].read_text()
        else:
            continue
        revised = strip_pin2_prover(m, profile4.specialise(m, src))
        if ('header.length = 70' in revised or ' = 2139' in revised or
                ('ASPIS5BG' in revised and m != 'model4.Wire')):
            raise ValueError('old wire literal in ' + m)
        if revised != src:
            rule = 'model5-pin3-cut' if m in ('LogUpPole', 'LazyCoinsAndSetup', 'TraceNoiseFull') else 'model4-wire'
            origin = 'docs/v2-128/model5/selection.py' if rule == 'model5-pin3-cut' else 'docs/v2-128/model4/profile4.py'
            g[m] = (rule, 'generated:' + m.replace('.', '/') + '.lean',
                    revised.encode(), origin)
    rows, deps, _ = bm.compute_closure(roots, ix, g, obs)
    return rows, deps, g


def manifest(bm, ix, g, obs):
    rows, _, _ = selection(bm, ix, g, obs)
    lines = ['order\tmodule\tsha256\trule']
    for r in rows:
        lines.append('\t'.join(r[k] for k in ['order', 'module', 'sha256', 'rule']))
    for path in sorted([
        *ROOT.glob('*.py'),
        *MODEL4.glob('*.sh'), *MODEL4.glob('*.py'), *MODEL4.glob('*.inc'), *MODEL4.glob('*.bin'),
        MODEL4 / 'work.csv', ROOT.parent / 'model/evaluate.py', ROOT.parent / 'campaign/evaluate.py',
        ROOT.parent / 'lean436/Pin3/campaign.py',
        ROOT.parent / 'pin3/pin3-lean.sha256', ROOT.parent / 'pin3/pin3-fixtures.tsv',
    ]):
        lines.append('0\t' + str(path.relative_to(bm.REPO_ROOT)) + '\t' + bm.sha256_file(path) + '\tinput')
    return '\n'.join(lines) + '\n'
