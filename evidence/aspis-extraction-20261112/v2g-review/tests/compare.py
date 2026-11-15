"""V2G review: compare two record files of the deposit differential field by field.
Usage: python3 -I compare.py <base file> <other file>. Prints, per field, on how many inputs the two differ."""
import sys

def parse(path):
    rows = []
    for line in open(path).read().splitlines():
        parts = [p.strip() for p in line.split(' | ')]
        fields = {'label': parts[0]}
        for p in parts[1:]:
            k, v = p.split('=', 1)
            fields[k] = v
        rows.append(fields)
    return rows

a, b = parse(sys.argv[1]), parse(sys.argv[2])
assert len(a) == len(b), (len(a), len(b))
assert all(x['label'] == y['label'] for x, y in zip(a, b)), 'inputs differ'
keys = ['result', 'state', 'lane', 'cpi', 'ncpi', 'heap_bump_bytes', 'heap']
print(f'{len(a)} inputs; differing per field: ' + ', '.join(f'{k} {sum(x[k] != y[k] for x, y in zip(a, b))}' for k in keys))
