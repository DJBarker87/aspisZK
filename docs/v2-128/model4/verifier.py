"""Check model inputs against the four wire fields of the frozen verifier."""
from hashlib import sha256
from pathlib import Path
import re
import sys

import profile4


def check(path):
    sums = dict((key, digest) for digest, key in
                (line.split() for line in (profile4.ROOT/'pin3/pin3-lean.sha256').read_text().splitlines()
                 if line.strip() and not line.startswith('#')))
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != sums['verifier/raw/AspisV2/Funs.lean']:
        raise ValueError('wrong verifier translation')
    src = raw.decode()

    def field(name):
        prefix = 'def aspis_r1_cost_probe.'+name+' :'
        if src.count(prefix) != 1:
            raise ValueError(name)
        block = src.split(prefix)[1].split('\n\n')[0]
        return bytes(int(v) for v in re.findall(r'(\d+)#u8',block))

    magic = field('f5w24_format.MAGIC')
    domain = field('r1_wire.DOMAIN')
    tag = field('f5w24_format.DOMAIN_TAG')
    if (magic,domain,tag) != (profile4.MAGIC.encode(),
                            b'UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2',profile4.TAG.encode()):
        raise ValueError('wrong magic or initial hash domain')
    flat = ' '.join(src.split())
    for fragment in ['aspis_r1_cost_probe.transport.Variant.S2 => ok 2#u8',
                     '8#usize core.cmp.PartialEqU8) s aspis_r1_cost_probe.f5w24_format.MAGIC',
                     'start := 9#usize, «end» := 16#usize } let a := Array.repeat 7#usize 0#u8',
                     'aspis_r1_cost_probe.r1_wire.DOMAIN, aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG, s, s1, s2, root']:
        if fragment not in flat:
            raise ValueError(fragment)
    print(digest,magic.decode(),tag.decode(),len(domain+tag)+5)


if __name__ == '__main__':
    check(Path(sys.argv[1]))
