"""Prepare an exact byte comparison of the expanded PIN-5 withdrawal calls."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
import sys

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base / 'prover9'))
import recording
import log

if not __debug__:
    raise ValueError('Assertions required')


def selected():
    f = log.fixture()
    initial = {k: sha256(k).digest() for k in recording.calls()}
    trans = {q['key']: q['digest'] for q in f['trans_qs']}
    merkle = {q[0]: sha256(q[0]).digest() for q in f['merkle_qs']}
    combined = initial | trans | merkle
    assert (len(initial), len(trans), len(merkle), len(combined)) == (14004, 190, 1073, 15267)
    return b''.join(struct.pack('<I', len(k)) + k + v for k, v in sorted(combined.items()))


def overlay():
    codec = (base / 'extract6/codec.rs').read_text()
    codec = codec.replace('struct Stream {', 'struct Stream {\n    events: Vec<u8>,')
    codec = codec.replace('Stream{sha:', 'Stream{events:Vec::with_capacity(3289815025),sha:')
    codec = codec.replace('self.sha.update(s);', 'self.events.extend_from_slice(s); self.sha.update(s);')
    codec = codec.replace('    stream.out.flush()', '''    compare(&stream.events, stream.calls);
    stream.out.flush()''')
    return (codec + (base / 'prover10/compare.rs').read_text()).encode()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('dest', type=Path)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    for name, data in [('selected.bin', selected()), ('coverage.rs', overlay()),
                       ('withdrawal.roq', (base / 'extract6/withdrawal.roq').read_bytes())]:
        path = args.dest / name
        if args.check:
            if path.read_bytes() != data:
                raise ValueError(name)
        else:
            path.write_bytes(data)
        print(sha256(data).hexdigest(), ' ', name, sep='')


if __name__ == '__main__':
    main()
