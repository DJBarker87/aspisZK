"""Collect per-source receipts from an isolated check.sh workspace."""
from hashlib import sha256
from pathlib import Path
import re
import sys

targets = """Sound/Field Sound/QuinticStep Sound/Powers Sound/Quintic Model Cells ScanModel
Base Fast Inverse Five Fits Product Multiply Sums DecicProduct Word Basis Decode Pair
Encode Tables Frobenius Norm QuinticInverse Hash Nodes Parent Sibling Path CheckedNodes
Header Transcript Reader Fold Query Scan Boundary
Frontier Double DoubleRead Drive Sweep Iteration Level Swap Traversal Routes
PaddingWord Padding PaddingPair Order Top Root Verdict PairVerdict SingleVerdict LeafBytes Leaves
Words Blocks Queries Carry SamplerRows SampleMod SampleRead Ordinary Reduction
Square CircleDraw Retry RetryLoop Outside Draws Counters Absorb27 Simul Reseed Read27 Row27
Horner Cubic Coeff Quadratic RoundStep FinalRounds Six Line Packed LineScan
Missing Layer LevelData LevelLog Layers Merge FoldPair AffineStep Affine ReadSpecial SpecialRows
OpeningLog ThreeTrees Polynomial Running
Audit""".split()

common = {'propext', 'Quot.sound', 'Classical.choice'}
external = {'solana_hash.Hash', 'solana_hash.Hash.to_bytes', 'solana_sha256_hasher.hashv',
            'core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual',
            'core.option.Option.Insts.CoreOpsTry_traitTry.branch',
            'Slice.Insts.CoreCmpPartialEqArray.ne', 'Slice.Insts.CoreCmpPartialEqArray.eq'}
reports = re.compile(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def collect(root, selected=targets, prefix="", reused=()):
    runs = ["target\texit\twall_s\tpeak_rss_KiB\tswaps\tsource_sha256"]
    audits = ["target\tdeclaration\taxioms"]
    seen = {target.replace('/', '.') for target in reused}
    for target in selected:
        name = target.replace('/', '.')
        src = root / 'src' / (target + '.lean')
        body = src.read_text()
        for dep in re.findall(r'^import (\S+)', body, re.M):
            if not dep.startswith(('Mathlib.', 'AspisV2.')) and dep not in seen:
                raise ValueError(f'{name} missing {dep}')
        seen.add(name)
        row = (root / 'logs' / (name + '.time')).read_text().strip()
        path, status, wall, rss, swaps, digest = row.split('\t')
        if (path, status, digest) != (target + '.lean', '0', sha256(src.read_bytes()).hexdigest()):
            raise ValueError(row)
        log = (root / 'logs' / (name + '.log')).read_text()
        if re.search(r'sorryAx|uses .sorry.|: error[:(]', log):
            raise ValueError(name)
        results = reports.findall(log)
        if len(results) != len(re.findall(r'^#print axioms ', body, re.M)):
            raise ValueError(f'{name} incomplete audit')
        audited = set()
        for decl, text in results:
            deps = [s.strip() for s in text.split(',') if s.strip()]
            for i, dep in enumerate(deps):
                if dep not in common:
                    full, = [a for a in external if a == dep or a.endswith('.' + dep)]
                    deps[i] = full
            audits.append('\t'.join((path, decl, ','.join(sorted(deps)) or 'none')))
            audited.add(decl.split('.')[-1])
            audited.add(decl.removeprefix('V2.Refine.'))
        if 'namespace V2.Refine' in body:
            missing = set(re.findall(r'^theorem (\S+)', body, re.M)) - audited
            if missing:
                raise ValueError(missing)
        runs.append(row)
    for name, lines in [('runs', runs), ('axioms', audits)]:
        (root / ((prefix + '-' if prefix else '') + name + '.tsv')).write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    collect(Path(sys.argv[1]))
