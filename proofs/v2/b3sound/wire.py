"""Specialise the V2 wire and Cost3 byte-reader modules to V2-PIN-5 (Option B3).

Changes relative to V2-PIN-4 (`d1sound/wire.py`):
- Proof magic: `ASPIS5F4` -> `ASPIS5F5` (`0x35, 0x46, 0x35`)
- Transcript domain tag: `v2-f5h-a2t-gaff-b21-q21-fg4` -> `v2-f5h-a2t-gaff-b21-q21-fg5`
- Header length remains `74` bytes (`2143` total init key bytes with `2037` statement + `32` root).
"""
import re
from model4 import profile4


def specialise(m: str, s: str) -> str:
    s = profile4.specialise(m, s)
    if m == 'Cost3.ByteReplay':
        s = s.replace('0x35, 0x46, 0x47', '0x35, 0x46, 0x35')
        s = s.replace('2595', '2594').replace('2563', '2562')
        s = s.replace('three fewer', 'four fewer').replace('three additional', 'four additional')
    return re.sub(
        r'\b2142\b',
        '2143',
        s.replace('header.length = 73', 'header.length = 74')
         .replace('ASPIS5FG', 'ASPIS5F5')
         .replace('v2-f5h-a2t-gaff-b21-q21-fg"', 'v2-f5h-a2t-gaff-b21-q21-fg5"'),
    )


WIRE_READER = [
    'P5.Grammar',
    'P9.Wire',
    'Cost2.Decode',
    'Cost3.ByteReplay',
    'Cost3.ByteExtractor',
    'fwd8.TraceFromClean',
]
