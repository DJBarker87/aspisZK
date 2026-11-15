#!/usr/bin/env python3
"""F1 (round 2h rerun, reads only): which branches of `QueryScan::scan` (aspis-core r0_transcript.rs:202) an input
exercises, from that input's list of digest calls (one line per call: comma-separated hex parts, tab, hex output;
written by f1_host verify ... <dir> and by the Lean runs with F1_DIGESTS).

The verifier's query row (aspis-r1-cost-probe transcript.rs:40-59) makes eight block/advance pairs
`digest(state, [1])`, `digest(state, [2])`, each advance the next state, then `queries_from_pairs` scans the eight
blocks. Here those sixteen calls are found (the only run of eight chained pairs in the list), the scan is
replayed on the blocks (candidates = low 18 bits of the little-endian words, `query_words`), and for each input
the script reports: whether the scan is reached; the block and word of the early return (the check
`accepted_len == 22 || draws == 64` succeeding before a word), or none; the number of rejected candidates
(duplicates, the `contains` branch); the draws; the accepted count; whether the state the replay selects is
the first part of the next digest call (a check of the replay against the run itself); and the 22 queries.

usage: f1_scan_classify.py <digest file>... > table.tsv"""
import os, sys

QUERY_COUNT, QUERY_MAX_DRAWS, BOUND = 22, 64, 1 << 18


def find_pairs(calls):
    for s in range(len(calls) - 15):
        ok = True
        state = calls[s][0][0] if calls[s][0] else None
        for k in range(8):
            a, b = calls[s + 2 * k], calls[s + 2 * k + 1]
            if not (len(a[0]) == 2 and a[0][1] == '01' and len(b[0]) == 2 and b[0][1] == '02'
                    and len(a[0][0]) == 64 and a[0][0] == state and b[0][0] == state):
                ok = False
                break
            state = b[1]
        if ok:
            return s
    return None


def classify(path):
    calls = []
    for line in open(path):
        line = line.rstrip('\n')
        if not line:
            continue
        parts, out = line.rsplit('\t', 1)
        calls.append((parts.split(','), out))
    s = find_pairs(calls)
    name = os.path.basename(path).replace('.digests', '')
    if s is None:
        return [name, 'no', '-', '-', '-', '-', '-', '-']
    blocks = [bytes.fromhex(calls[s + 2 * k][1]) for k in range(8)]
    advances = [calls[s + 2 * k + 1][1] for k in range(8)]
    accepted, draws, rejections, early = [], 0, 0, None
    for k in range(8):
        words = [int.from_bytes(blocks[k][4 * i:4 * i + 4], 'little') & (BOUND - 1) for i in range(8)]
        stop = False
        for i, w in enumerate(words):
            if len(accepted) == QUERY_COUNT or draws == QUERY_MAX_DRAWS:
                early = (k, i, 'count' if len(accepted) == QUERY_COUNT else 'draws')
                stop = True
                break
            draws += 1
            if w in accepted:
                rejections += 1
            else:
                accepted.append(w)
        if stop:
            break
    state = advances[early[0]] if early else advances[7]
    nxt = calls[s + 16][0][0] if s + 16 < len(calls) else None
    check = 'ok' if nxt == state else ('end' if nxt is None else 'MISMATCH')
    er = 'block %d word %d (%s)' % (early[0], early[1], early[2]) if early else 'none'
    return [name, 'yes', er, str(rejections), str(draws), str(len(accepted)), check, ','.join(map(str, accepted))]


def main():
    print('\t'.join(['input', 'scan reached', 'early return', 'rejected candidates', 'draws', 'accepted',
                     'selected state = next call input', 'queries']))
    for p in sys.argv[1:]:
        print('\t'.join(classify(p)))


if __name__ == '__main__':
    main()
