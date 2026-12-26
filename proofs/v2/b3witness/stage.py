"""Stage the changed model files against the existing PIN-4 dependency cache."""
import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'd1sound'))
import port
sys.path.insert(0, str(ROOT / 'b3model'))
import stage
sys.path.insert(0, str(ROOT / 'b3witness'))
import fixture_cert
import chain_cert


def sources():
    for key in ('Spend', 'Entry'):
        path = Path('model/Bridge', key + '.lean')
        yield path, port.bridge(key, (ROOT / path).read_text())
    for name, text in stage.sources():
        yield Path('b3model', name + '.lean'), text
    yield Path('b3witness', 'FixtureCert.lean'), fixture_cert.generate()
    yield Path('b3witness', 'ChainCert.lean'), chain_cert.generate()
    for folder in ('front', 'b3witness'):
        for path in sorted((ROOT / folder).glob('*.lean')):
            yield path.relative_to(ROOT), path.read_text()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for rel, text in sources():
        dest = args.out / rel
        if not args.check:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text)
        if dest.read_text() != text:
            raise ValueError(rel)
