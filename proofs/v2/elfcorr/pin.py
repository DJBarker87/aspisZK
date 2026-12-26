"""Check the PIN-6 load segments, Lean inputs and little-endian block literals."""
import csv
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys


def require(test, label):
    if not test:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def segments(data):
    require(data[:6] == b'\x7fELF\x02\x01' and
            struct.unpack_from('<H', data, 18)[0] == 247 and
            struct.unpack_from('<I', data, 48)[0] == 3, 'ELF64 sBPF v3')
    start, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    result = {}
    for i in range(count):
        kind, flags, pos, addr, _, length, mem, _ = struct.unpack_from(
            '<II6Q', data, start + i * size)
        if kind == 1:
            require(flags not in result and length == mem and pos + length <= len(data),
                    'load segment')
            result[flags] = addr, data[pos:pos + length]
    require(set(result) == {1, 4} and result[1][0] == 2**32, 'text and data')
    return result


def check_symbols(path, seg):
    require(segments(path.read_bytes()) == seg, 'unstripped segments')
    rows = subprocess.check_output(['readelf', '-sW', path], text=True).splitlines()
    for name, pc, length in [('inv_f', 0x1b920, 9552),
                             ('circle_point_from_param_f', 0x1df08, 6448),
                             ('verify_parents_prefixed_f5', 0x86f8, 3864),
                             ('verify_parents_pair_prefixed_f5', 0xa540, 5976)]:
        matches = [r.split() for r in rows if name in r and ' FUNC ' in r]
        require(len(matches) == 1 and int(matches[0][1], 16) == 2**32 + pc
                and int(matches[0][2]) == length, name)


def check(elf_dir, cache, symbols=None):
    here = Path(__file__).resolve().parent
    pin = here.parent / 'pin18'
    with (pin / 'pin18-elf.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            name = row['artifact']
            data = (elf_dir / name).read_bytes()
            require(digest(data) == row['sha256'], name)
            seg = segments(data)
            code = seg[1][1]
            print(name, 'slots', len(code)//8, 'rodata', len(seg[4][1]))
            if name == 'aspis_r1_cost_probe_program.so':
                text = code
                if symbols:
                    check_symbols(symbols, seg)
    for line in (pin / 'pin18-lean.sha256').read_text().splitlines():
        sha, path = line.split()
        if path.startswith('AspisV2/'):
            require(digest((cache / 'src' / path).read_bytes()) == sha, path)
            require((cache / 'lib' / path).with_suffix('.olean').is_file(), path)
    check_words(here / 'Blocks.lean', text, [('reduction', 0x1f760, 6),
                ('single', 0x8710, 3), ('paired', 0xa570, 3)])
    check_words(here / 'Roots.lean', text, [('single', 0x9460, 12),
                ('left', 0xb9e8, 12), ('right', 0xba50, 12)])


def check_words(path, text, locations):
    source = path.read_text()
    for name, pc, size in locations:
        literal = re.search(rf'^def {name} := \[([^\]]+)\]$', source, re.M).group(1)
        words = [int(x, 0) for x in literal.split(',')]
        require(struct.pack(f'<{size}Q', *words) == text[pc:pc+8*size], name)
        if size == 3:
            require(text[pc+72:pc+80] == b'\x95' + bytes(7), 'exit')
        print(name, hex(pc), size, 'words matched')


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))
