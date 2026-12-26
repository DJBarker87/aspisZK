#!/usr/bin/env python3
"""Stage the 6 V2-PIN-5 wire/Cost3 byte-reader Lean modules and verify manifests."""
import argparse
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from replay import build_manifest as bm
from wire import WIRE_READER, specialise


def filename(m: str) -> str:
    return m.replace('.', '/') + '.lean'


def stage(out_dir: Path, check: bool = False) -> None:
    index, _ = bm.build_release_root_index()
    dyn = bm.generate_dynamic_sources()

    def get(m: str) -> str:
        if m in dyn:
            return dyn[m][2].decode()
        if m in index:
            return index[m][1].read_text()
        raise ValueError(f'Unresolved module {m}')

    rows = ['module\tsha256']
    checksums = []
    sources = {}
    for m in WIRE_READER:
        s = specialise(m, get(m))
        if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', bm.strip_lean_comments(s)):
            raise ValueError(f'Unexpected proof shortcut in {m}')
        # Confirm no PIN-4 or pre-PIN-4 magic/tag remains
        for bad in ('ASPIS5F4', 'ASPIS5FG', 'ASPIS5BG', 'q21-fg4"', 'q21-fg"'):
            if bad in s:
                raise ValueError(f'Stale header token {bad!r} in {m}')
        digest = hashlib.sha256(s.encode()).hexdigest()
        sources[m] = s
        rows.append(f'{m}\t{digest}')
        checksums.append(f'{digest}  src/{filename(m)}\n')

    manifest = '\n'.join(rows) + '\n'
    sel_path = HERE / 'selection.tsv'
    if check:
        if sel_path.read_text() != manifest:
            raise ValueError('b3sound/selection.tsv mismatch')
        print(f'CHECK OK: {len(WIRE_READER)} PIN-5 wire/Cost3 modules match selection.tsv')
        return

    sel_path.write_text(manifest)
    out_dir.mkdir(parents=True, exist_ok=True)
    for m, s in sources.items():
        p = out_dir / 'src' / filename(m)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(s)
    (out_dir / 'sources.sha256').write_text(''.join(checksums))
    (out_dir / 'order.json').write_text(json.dumps(WIRE_READER, indent=2) + '\n')
    with tarfile.open(out_dir / 'b3sound-wire.tar.gz', 'w:gz') as tf:
        for m in WIRE_READER:
            tf.add(out_dir / 'src' / filename(m), 'src/' + filename(m))
        tf.add(out_dir / 'sources.sha256', 'sources.sha256')
        tf.add(out_dir / 'order.json', 'order.json')
    print(f'Staged {len(WIRE_READER)} PIN-5 wire/Cost3 modules into {out_dir}')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('out', type=Path, nargs='?', default=HERE / '_staged')
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    stage(args.out, check=args.check)
