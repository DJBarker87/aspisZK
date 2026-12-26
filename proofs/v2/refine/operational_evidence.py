"""Validate the two pass-four workspaces and their distinct external templates."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

import evidence
from history_evidence import extra

targets = """Execution ExecutionTotal Reify ObserveRules PlanLaws HostRounds HostParents
HostPair HostState HostSampler HostVerifier Operational CallSplit Pass StageInputs
Relations Segments Stages LoopLog QueryRequests QuerySchedule PrepQuery QueryPosition
QueryJoin TreeSuffix Allocation DecicProduct Fold Horner Cubic
Coeff Quadratic RoundStep FinalRounds Six Polynomial Running ReadDecic Quarter
FoldPolynomial FoldRelation FoldWindows TwoFolds LastComparison FinalSplit ScalarLog
RoundLog SixLog FinalLog AcceptedLog PoseidonArithmetic PoseidonDot PoseidonLanes
PoseidonStep PoseidonLoop RoundFrames OrdinaryPosition RoundPositions
ClaimsWords ClaimsBytes FinalPositions""".split()
std = ['AspisV2/FunsExternal', 'AspisV2/Funs', 'StdSemantics']


def reused_modules(root):
    reused = set(evidence.targets[:7])
    with Path(__file__).with_name('library-runs.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            src = root / 'src' / row['target']
            if sha256(src.read_bytes()).hexdigest() != row['source_sha256']:
                raise ValueError(row['target'])
            reused.add(row['target'][:-5])
    return reused


if __name__ == '__main__':
    root = Path(sys.argv[1])
    sha = {name for name in evidence.external if name.startswith('solana_')}
    reservation = {'alloc.collections.TryReserveError', 'alloc.vec.Vec.try_reserve_exact'}
    evidence.external = sha | {name for name in extra if not name.startswith('core.option.')}
    evidence.collect(root, targets, 'operational', reused_modules(root))
    evidence.external = sha | reservation
    evidence.collect(root / 'std4', std, 'std4')
