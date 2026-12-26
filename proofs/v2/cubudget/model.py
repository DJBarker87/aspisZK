"""Reprice signed ASQ2 executions from instruction and syscall counts."""
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = HERE.parent / 'v2-pin6-evidence'
DATA = HERE / 'evidence'
COUNTS = DATA / 'counts.tsv'
HEAP = 7 * 8  # 256 KiB, first 32 KiB free


def sha(*sizes):
    return 85 + sum(max(10, n // 2) for n in sizes)


BINDING = sha(28, 32, 32, 32, 32, 1, 8, 8, 316)


def verifier_hashes(parents, attempts, blocks):
    # Canonical public slices and 27 semantic records, then three OOD points.
    total = sha(82, 316, 17, 848, 848, 32)
    total += 15*sha(39) + sha(34, 37) + sha(34, 25) + 10*sha(34, 545) + 54*sha(33)
    total += sha(34, 2405) + attempts*sha(35) + sha(36) + sha(33, 1, 32)
    # Absorption, 29 affine coefficients, nine F and two G draws, query blocks.
    total += sum(sha(38, n) for n in (1800, 40, 240, 272, 2560, *([80]*7))) + sha(38)
    total += 58*sha(35) + sha(33) + 18*sha(33) + 2*(2*sha(34) + sha(33))
    total += 2*blocks*sha(33)
    leaves = 21*(sha(2, 512, 32) + sha(2, 160, 32) + sha(2, 192))
    return total + leaves + parents*sha(34, 32) + BINDING


def price(r):
    # PC counts include the syscall instructions. The runtime charges extra
    # for the work of each syscall and for loading each program's heap.
    v = r['verifier'] + r['vmem'] + verifier_hashes(r['parents'], r['ood'], r['blocks'])
    v += 1500*r['vpda'] + 140 + 103 + HEAP
    if not r['pool']:
        return v
    t = r['tokens']
    marker = r['invokes'] - t - 1
    assert marker in (1, 3) and t == r['find']
    searches = 1500*(256-r['bump'])*r['find']
    p = r['pool'] + r['pmem'] + 1500*r['ppda'] + searches
    # Clock, rent, stack height, two clears, return data read and write.
    p += 140 + 124 + 100 + 200 + 103 + 103
    p += sha(24, 400-208) + sha(20, 32, 40) + sha(32, 32, 32) + BINDING
    # Account data at the verifier CPI, then instruction data, account
    # metas and the AccountInfo arrays. Only seed CPIs include the master.
    translation = sum(n//250 for n in (66220, 384, 200, 928, 256, 320, 1768))
    translation += 429//250 + 7*34//250 + 8*80//250
    translation += t*(5*80//250) + marker*(4*80//250) + (2 if marker == 3 else 1)
    p += 946*r['invokes'] + translation + 150*marker
    return v + p + 306 + 105*t + (2+t)*HEAP


def shape(indices):
    assert len(set(indices)) == len(indices) == 21 and all(0 <= q < 2**21 for q in indices)
    parents = siblings = odd = 0
    for shift in (0, 0, 2):
        row = {q >> shift for q in indices}
        for _ in range(21):
            single = [i for i in row if i ^ 1 not in row]
            odd += sum(i & 1 for i in single)
            siblings += len(single)
            row = {i >> 1 for i in row}
            parents += len(row)
    return parents, siblings, odd


def sort_cost(indices):
    # Static instruction counts at 2119..2185, including each outer increment.
    keys = list(indices)
    cost = 5 + 3  # transitions to gap 4 and gap 1
    for gap in (9, 4, 1):
        for i in range(gap, len(keys)):
            cost += 10 if gap == 1 else 6
            while i >= gap:
                cost += 5
                if keys[i-gap] <= keys[i]:
                    break
                keys[i-gap], keys[i] = keys[i], keys[i-gap]
                i -= gap
                cost += 7 if gap == 1 else 6
                if i < gap:
                    cost += 1
    return cost


def bounds():
    def maximum(d, depth):
        return sum(min(d, 1 << k) for k in range(depth)) + 21-depth
    # A parent joins two known children or consumes exactly one sibling.
    full = maximum(21, 21)
    folded = maximum(21, 19)
    assert (full, folded) == (367, 327)
    assert max(maximum(d, 19)-d+1 for d in range(1, 22)) == 307
    assert verifier_hashes(1061, 48, 8) == 174003
    print('Maximum parent count', 2*full + folded, 'and verifier SHA charge', 174003)
    print('Maximum extra sampler cost over 3 attempts and 3 blocks',
          45*(149+12+sha(35)) + 43*142 + 5*(31+2*sha(33)) + 6*3-1)


def payments():
    for src, folder, bump in [(PIN/'N_matrix.json', 'baseline', 254),
                              (DATA/'lifecycle.json', 'selected', 241),
                              (PIN/'N_worst_cu.json', 'traces', 254),
                              (DATA/'rollover.json', 'traces', 254),
                              (DATA/'mint.json', 'traces', 241)]:
        for case in json.loads(src.read_text())['cases']:
            if 'expiry' in case:
                cost = case['transaction_cu']
                assert case['expiry']['boundary_cu'] == cost
            else:
                cost = case['cu']
            yield folder + '/' + case['case'], bump, cost


def check():
    bounds()
    with COUNTS.open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    expected = list(payments())
    assert len(rows) == len(expected) == 57
    sampled = {}
    for file in ('mint.json', 'rollover.json'):
        for case in json.loads((DATA/file).read_text())['cases']:
            sampled['traces/' + case['case']] = case['stats']
    for row, (name, bump, measured) in zip(rows, expected):
        assert row.pop('case') == name
        r = {k: int(v) for k, v in row.items()}
        assert 3 <= r['ood'] <= 48 and 3 <= r['blocks'] <= 8 and r['parents'] <= 1061
        assert r['bump'] == bump
        if name in sampled:
            stats = sampled[name]
            assert shape(stats['queries']) == (r['parents'], sum(stats['used_sibs']), r['odd'])
            assert stats['total_odd_sibs'] == r['odd']
            assert sort_cost(stats['queries']) == r['sort'], name
        predicted = price(r)
        assert predicted == measured, (name, predicted, measured)
    matrix = json.loads((DATA/'lifecycle.json').read_text())
    assert matrix['preseeded_pool_state'] is False
    wd = next(x for x in matrix['cases'] if x['case'] == 'SPL-withdrawal-fee37')
    assert wd['transaction_cu'] > 1_300_000 and wd['replay_unchanged']
    assert wd['rejected_cu_limits_unchanged'] == [1_299_999, 1_300_000]
    peak = max(json.loads((DATA/'mint.json').read_text())['cases'], key=lambda x: x['cu'])
    assert peak['stats']['total_parents'] == 1061 and peak['cu'] == 1_318_917
    print(f'{len(rows)} signed cases match exactly, peak {max(x[2] for x in expected):,} CU')
    print('Extra attempts for bump 241 versus 254, two payouts:', 2*1500*(254-241))
    print('Maximum two successful bump searches:', 2*1500*255)
    print('Additional OOD and query SHA costs:', 45*sha(35) + 10*sha(33))


if __name__ == '__main__':
    check()
