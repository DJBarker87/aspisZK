"""Run under one capped scope. Each worker times a pair sequentially."""
import argparse
import concurrent.futures
import csv
import hashlib
import os
from itertools import count
from pathlib import Path
import statistics
import subprocess

kinds = ('withdrawal', 'transfer')
programs = ('original', 'translated')
record = dict(zip(kinds, (
    'ff9f2200b2728b138e9247c6454224cc5fdd6223f20bfb113e806f8892e790cf',
    '9d6a39b17bbdfa0058379567913ca8ae53f728aebf680ed0477c29351bc9134f')))
os.environ['ASPIS_PROVER_THREADS'] = '1'


def bind_worker(cpus, slots):
    # Linux sets affinity per calling thread. Both children inherit the same mask.
    os.sched_setaffinity(0, {cpus[next(slots)]})


def pair(case):
    byte, kind = case
    order = programs if (byte + kinds.index(kind)) % 2 else programs[::-1]
    proofs, times, meta = {}, {}, {}
    for prog in order:
        path = Path(f'{kind}-{byte}-{prog}.bin')
        run = subprocess.run([f'./{prog}', kind, str(byte), str(path)], check=True,
                             stdout=subprocess.PIPE, text=True)
        ns, attempt, ranks, digest = run.stdout.splitlines()[-1].split('\t')
        proofs[prog] = path.read_bytes()
        assert len(proofs[prog]) == 65372 and hashlib.sha256(proofs[prog]).hexdigest() == digest
        if byte == 1:
            assert digest == record[kind]
        meta[prog] = (attempt, ranks, digest)
        times[prog] = int(ns)
    assert proofs['original'] == proofs['translated'], case
    assert meta['original'] == meta['translated'], case
    return (byte, kind, order[0], *meta['original'], times['original'], times['translated'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cpus', help='one to three comma-separated CPU numbers')
    parser.add_argument('--timing', action='store_true', help='one payment per seed')
    args = parser.parse_args()
    n = 64
    cases = [(i, k) for i in range(1, n+1) for k in kinds]
    options = dict(max_workers=3)
    if args.cpus:
        cpus = tuple(map(int, args.cpus.split(',')))
        if not (1 <= len(cpus) <= 3 and len(set(cpus)) == len(cpus)
                and set(cpus) <= os.sched_getaffinity(0)):
            parser.error('select one to three distinct available CPUs')
        options = dict(max_workers=len(cpus), initializer=bind_worker, initargs=(cpus, count()))
        print('CPUs', *cpus)
    if args.timing:
        # One payment per distinct seed. Balance execution order within each payment.
        cases = [(i, kinds[((i-1)//2) % 2]) for i in range(1, n+1)]
    with Path(__file__).with_name('pairs.tsv').open() as ref:
        expected = {(int(r['seed_byte']), r['payment']): (r['attempt'], r['ranks'], r['sha256'])
                    for r in csv.DictReader(ref, delimiter='\t')}
    results = []
    with concurrent.futures.ThreadPoolExecutor(**options) as pool, open('pairs.tsv', 'x') as f:
        print('seed_byte\tpayment\tfirst\tattempt\tranks\tsha256\toriginal_ns\ttranslated_ns', file=f)
        for row in pool.map(pair, cases):
            print(*row, sep='\t', file=f, flush=True)
            if row[3:6] != expected[row[:2]]:
                raise ValueError(f'Proof differs from record for {row[:2]}')
            results.append(row)
    assert len(results) == len(cases)
    slow = []
    for label in (*kinds, 'both'):
        rows = [r for r in results if label in (r[1], 'both')]
        for measure in (statistics.median, statistics.mean):
            a, b = (measure(r[i] for r in rows) for i in (-2, -1))
            print(label, len(rows), measure.__name__, f'{a/1e9:.6f}', f'{b/1e9:.6f}', f'{100*(b/a-1):+.3f}%')
            if b > a*1.10:
                slow.append((label, measure.__name__))
    if slow:
        raise ValueError(f'Over 10% slower for {slow}')


if __name__ == '__main__':
    main()
