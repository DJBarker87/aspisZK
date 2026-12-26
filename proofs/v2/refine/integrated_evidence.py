"""Audit the nine-definition workspace in dependency order."""
import csv
from hashlib import sha256
from pathlib import Path
import sys
import re

import evidence
from library_evidence import library, reused
from operational_evidence import std, targets

additional = """Reseed Read27 Row27 FoldPair AffineStep Affine ReadSpecial SpecialRows
Dispatch DispatchRounds DispatchParents DispatchPair DispatchState DispatchSampler
DispatchVerifier Visits Intercept Tape OracleVerifier Trailing FaultOrder ScanAll
Unroll RowBody RowChain RowScript StateRows StateExtract SemanticWindow PrepPhases
PreparedCoins AcceptedPhases RetryCalls RetryRun DrawRun AbsorbRun OutsideRun
WeightCalls WeightRun PrepFrames ShortPosition RowSegments CoinRows StopRows JoinedRows
ScriptSlots ParseRows AcceptedReader Explicit ExplicitRounds ExplicitParents ExplicitPair
ExplicitState ExplicitSampler ExplicitVerifier HostAcceptance LeafRuns SingleLeafStep
PairLeafStep LeafPrefixRun ParentSuffix TreeRequests JoinedOpenings HostTranscript
DenseFinish LineHalf LineCubic HornerReads ColumnsRun BatchCanonical PreparedCanonical
PublicLength PublicKey InitialRequest PrepPublic AcceptedTranscript
PublicSlices SliceWrites SliceInitial SuppliedRequest PublicAgreement HostBytes
LaneLoop FullSecond LeadingRate LeadingPowers ExternalModel ExternalRound LeadingRounds
PackFour PackGroup PackGroups MixBounds MixRows MixWrite MixFour MixStep MixInner MixGroups
MixAll MixFinish ExternalVerified""".split()

if __name__ == '__main__':
    root = Path(sys.argv[1])
    here = Path(__file__).parent
    # The two emitted modules and StdSemantics retain their pass-four receipts.
    for table, names in [('std4-runs.tsv', std), ('runs.tsv', reused),
                         ('library-runs.tsv', library[2:]), ('operational-runs.tsv', targets)]:
        with (here / table).open() as f:
            expected = {row['target'][:-5]: row['source_sha256']
                        for row in csv.DictReader(f, delimiter='\t')}
        for name in names:
            src = root / 'src' / (name + '.lean')
            if sha256(src.read_bytes()).hexdigest() != expected[name]:
                raise ValueError(name)
    evidence.external = {n for n in evidence.external if n.startswith('solana_')} | {
        'alloc.collections.TryReserveError', 'alloc.vec.Vec.try_reserve_exact'}
    replay = library[2:] + targets + additional
    assert len(set(replay)) == len(replay)
    # Only the observation modules are generated outside this directory.
    for name in replay:
        if re.fullmatch(r'Observe[1-9][0-9]*', name):
            continue
        src = name + '.lean'
        if (root / 'src' / src).read_bytes() != (here / src).read_bytes():
            raise ValueError(f'{src} differs from the checked-in source')
    evidence.collect(root, replay, 'integrated', reused | set(std))
