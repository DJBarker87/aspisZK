"""Check each source to be compiled before emitting the focused build order."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

from selection import REFRESH, ROOT


def check(stage):
    with (ROOT.parent/'replay/SELECTION-MODEL4.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            module = row['module']
            if not row['rule'].startswith('model4') and module not in REFRESH:
                continue
            path = stage/(module.replace('.', '/')+'.lean')
            if sha256(path.read_bytes()).hexdigest() != row['sha256']:
                raise ValueError(f'Source mismatch for {module}')
            yield module, row['sha256']


if __name__ == '__main__':
    for module, digest in check(Path(sys.argv[1])):
        print(module, digest)
