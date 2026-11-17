"""Small source-byte checks at the fixed client pin; not a Rust execution proof."""
import hashlib
import json
from pathlib import Path

record = json.loads(Path(__file__).with_name('RR-LEAN-ROUND83-INPUTS.json').read_text())
for source in record['sources']:
    assert hashlib.sha256(source['source'].encode()).hexdigest() == source['sha256']
for tag in record['tags']:
    b = tag['ascii'].encode('ascii')
    assert b[0] == 97 and b[0] not in (0x10, 0x12, 0x18)
    assert b[32] not in (0, 1, 2)
    assert tag['minimum_frame_length'] > 33

# A literal reproduction of the successful TRANSFER encoder layout in
# pair_forest_semantic_terminal.rs:2181-2253. Every M31 below is canonical.
# This checks the byte grammar only, not semantic validity of a transition,
# Rust execution equivalence, or an actual reachable transcript payload.
def field(n):
    assert 0 <= n < (1 << 31) - 1
    return n.to_bytes(4, 'little')

def public_bytes(nullifier0):
    zero_digest = bytes(32)
    return (b'\x00' + zero_digest + field(nullifier0) + bytes(28) + field(0)
            + b'\x01' + zero_digest + zero_digest + b'\x00' + bytes(8)
            + bytes(20 * 32) + zero_digest + bytes(20 * 32)
            + bytes(32) + bytes(32) + b'\x00')

n = len(public_bytes(0))
payload_length = n - 38
# Address byte 33 is nullifier[0]'s first byte; bytes 34..37 are length LE32.
length_bytes = payload_length.to_bytes(4, 'little')
assert length_bytes[2:] == bytes(2)
nullifier0 = 160 + (length_bytes[0] << 8) + (length_bytes[1] << 16)
pb = public_bytes(nullifier0)
assert pb[:33] == bytes(33)
assert pb[33] == 160 and pb[34:38] == length_bytes
assert pb == bytes(32) + bytes([0, 160]) + length_bytes + pb[38:]
assert len(pb[38:]) == payload_length
print(json.dumps(dict(
    status='byte-grammar checks passed; source conformance and reachable-row attachment unproved',
    private_tag_checks=record['tags'],
    public_encoder_grammar_overlap=dict(public_length=n, nullifier0=nullifier0,
        row=0, state_hex=bytes(32).hex(), payload_length=payload_length,
        public_sha256=hashlib.sha256(pb).hexdigest(),
        qualification='Generic opening absorb only. Row 0 of the source is semantic; no production row accepts this payload established here.'),
    adopted_parent_prefix='0x12', eight_way_helper_parent_prefix='0x18'), indent=2))
