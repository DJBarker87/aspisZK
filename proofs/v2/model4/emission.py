"""Load the frozen helper alongside historical dependencies in a separate namespace."""
import hashlib
from pathlib import Path
import sys


def generate(source, pins, target):
    sums = {p.replace('_Template', ''): h for h, p in
            (line.split() for line in pins.read_text().splitlines() if line.strip() and not line.startswith('#'))}
    dest = target / 'FGProver'
    dest.mkdir(parents=True, exist_ok=True)
    for name in ['TypesExternal', 'Types', 'FunsExternal', 'Funs']:
        path = Path('AspisV2Prover') / (name + '.lean')
        data = (source/path).read_bytes()
        if hashlib.sha256(data).hexdigest() != sums['prover/raw/' + str(path)]:
            raise ValueError(path)
        text = data.decode().replace('AspisV2Prover', 'FGProver')
        if name.endswith('External'):
            text = text.replace('set_option maxRecDepth 4096', 'set_option maxRecDepth 4096\nnamespace FGProver')
            text += '\nend FGProver\n'
        if hashlib.sha256(text.encode()).hexdigest() != OUTPUT[name]:
            raise ValueError(name)
        (dest/path.name).write_text(text)


# Digests after the namespace-only rewrite above. Check the inputs separately.
OUTPUT = {
    'TypesExternal': 'dd4f092cd3c9143e961672b7c9fab053465a7cf08ddb66d3405b8f7b7c9336ae',
    'Types': '8fc5c9f849d57c07049d0241d853238e013d3631671fc345e4550aa069f43221',
    'FunsExternal': 'd18e3aa52aabcbc1bd1e20a6264752611928626e6049d6ce3bf33b3b3274bee7',
    'Funs': '64554ceeec5f2c19e6667c54a3efa708a39f0c5be727456a7909c90e113a8b1e',
}


if __name__ == '__main__':
    generate(*map(Path, sys.argv[1:]))
