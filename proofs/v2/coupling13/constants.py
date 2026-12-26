"""Compare the field constants and check row footprints of the two builders."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError('run without -O')
source = Path(sys.argv[1]) / 'crates/aspis-statement/src'
main = Path(sys.argv[2]) / 'src'
raw = (main/'P6/Parameters.lean').read_bytes()
assert sha256(raw).hexdigest() == '19af047b0de0fbea62e5d5f5f92968560c8122a46c4416191345e9f6e38e69a3'
assert sha256((main/'model/Bridge/Air.lean').read_bytes()).hexdigest() == '4dcd8915478e98eb890e16a7789f6f95a9d2786c6e275b3cafc1701748476c09'
poseidon = (source/'poseidon24.rs').read_text()

def lean(name):
    return literal_eval(raw.decode().split('def '+name+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0].strip())

def rust(name):
    array = poseidon.split('pub const '+name+':',1)[1].split(' = ',1)[1].split(';',1)[0]
    return literal_eval(re.sub(r'M31\((\d+)\)',r'\1',array))

full = rust('EXTERNAL_INITIAL_24') + rust('EXTERNAL_FINAL_24')
part = rust('INTERNAL_24')
roots = rust('PAIR_EMPTY_ROOTS_24')
assert full == lean('fullConstants') and len(full) == 8 and all(len(r)==24 for r in full)
assert part == lean('partialConstants') and len(part) == 22
assert roots == lean('emptyRoots') and len(roots) == 21 and all(len(r)==10 for r in roots)
assert rust('INTERNAL_SHIFTS_24') == list(range(23))
assert all(0 <= x < 2**31-1 for row in full + roots + [part] for x in row)
domains = dict(re.findall(r'const (\w+): M31 = M31\((0x[0-9a-fA-F_]+)\);',
                          poseidon+(source/'spend.rs').read_text()+(source/'poseidon2.rs').read_text()))
for name, expect in [('DOMAIN_OWNER_KEY',1), ('DOMAIN_NULLIFIER',2), ('DOMAIN_NOTE',3),
                     ('DOMAIN_CHANGE_SALT',7), ('DOMAIN_RECIPIENT_SALT',8),
                     ('MERKLE_NODE_COMPRESSION_V3_TWEAK',0x1005), ('PAIR_LEAF_COMPRESSION_TWEAK',0x1006)]:
    assert int(domains[name],16) == 0x41530000 + expect, name

# State writes at different sites are disjoint. The three auxiliary columns
# occupy the same local rows as the four groups of partial rounds.
rows = {}
def write(r, width):
    assert 0 <= r < 1024 and r not in rows, r
    rows[r] = width

for b in range(57):
    for j in range(12):
        write(16*b+j,24)
    write(16*b+12,14)
for j in range(24):
    a = 912 + 16*(j//4) + 1 + 4*(j%4)
    write(a,11)
    write(a+1,20)
for a in (1008,1010,1012):
    write(a,11)
    write(a+1,10)
    write(a^12,10)
write(1014,19)
write(1015,16)
write(1017,2)
assert len(rows) == 801
print('192 full constants, 22 partial constants, 210 empty-root words, 23 shifts, 7 domains')
print(len(rows),'state rows,',sum(rows.values()),'state cells,',57*4*3,'auxiliary cells')
