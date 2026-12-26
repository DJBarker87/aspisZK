"""Select the existing packed canonicality check for the one-transaction path."""
from pathlib import Path
import sys
r=Path('crates/aspis-r1-cost-probe/src')
s=Path('oct.orig').read_text()
start=s.index('fn verify_hooked<')
assert 'canonical_scan(proof)?;' in s[start:start+350]
s=s[:start]+s[start:].replace('canonical_scan(proof)?;', 'canonical_scan_words(proof)?;',1)
(r/'one_tx.rs').write_text(s)
s=Path('candidate.orig').read_text()
if sys.argv[1]!='words':
    i=s.index('        for w in bytes.chunks_exact(8)',s.index('fn canonical_scan_words'))
    j=s.index('        bytes.len() % 8',i)
    # All scanned ranges are multiples of 32, including the 464-byte y1
    # section except for its final 16 bytes, handled by the remainder loop.
    unroll=int(sys.argv[1].removeprefix('word'))
    body=f'        let mut chunks=bytes.chunks_exact({8*unroll});\n        for block in &mut chunks {{\n'
    for k in range(unroll):
        body+=f'            let x = u64::from_le_bytes(block[{8*k}..{8*(k+1)}].try_into().unwrap());\n            bad |= x | x.wrapping_add(ONES);\n'
    body+='        }\n'
    body+=s[i:j].replace('bytes.chunks_exact','chunks.remainder().chunks_exact')
    s=s[:i]+body+s[j:]
(r/'candidate.rs').write_text(s)
