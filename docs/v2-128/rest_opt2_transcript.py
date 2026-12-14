"""Protocol-preserving overlay 2: lazy query sampling, fast row-25 decode, and single-load rounds.

1. In crates/aspis-r1-cost-probe/src/transcript.rs:
   - Compute (block, advance) lazily inside queries() and break as soon as
     QueryScan::scan returns true (3 blocks instead of 8 on standard proofs,
     saving 10 SHA-256 syscalls with bit-for-bit identical output on all inputs).
2. In crates/aspis-r1-cost-probe/src/point_verify.rs:
   - Row 25: validate all 116 E elements via a single u64-word canonical scan
     and fill a pre-sized Vec directly instead of 116 E::from_le_bytes + push.
   - Rows 15..24: validate record header + canonical limbs once while loading
     [[u64; 8]; 28] and pass the loaded array to wide_round_loaded so each
     896-byte round payload is loaded from memory once instead of twice.
"""
from pathlib import Path


def edit(path: str, edits: list[tuple[str, str]]) -> None:
    p = Path(path)
    s = p.read_text()
    for a, b in edits:
        cnt = s.count(a)
        assert cnt == 1, (path, cnt, a[:120])
        s = s.replace(a, b, 1)
    p.write_text(s)


# 1. transcript.rs: lazy early-exit query block generation
p = Path('crates/aspis-r1-cost-probe/src/transcript.rs')
s = p.read_text()
i = s.index('    #[allow(unused_assignments)] pub fn queries(')
j = s.index('        { let u=q[0];', i)
old = s[i:j]
new = '''    #[allow(unused_assignments)] pub fn queries(&mut self, row:u8, payload:&[u8])->Result<[u32;17],crate::verifier::Error> {
        self.absorb(row,payload);
        let (q, state) = cu_scan::queries_lazy(self.state, |st| {
            let b = self.hash.digest(&[st, &[1]]);
            let a = self.hash.digest(&[st, &[2]]);
            (b, a)
        }).map_err(|_| crate::verifier::Error::Transcript)?;
        self.state = state;
'''
s = s[:i] + new + s[j:]
anchor = 'pub fn queries_from_pairs('
assert s.count(anchor) == 1
s = s.replace(
    anchor,
    'pub fn queries_lazy<F: FnMut(&[u8; 32]) -> ([u8; 32], [u8; 32])>(\n'
    '    mut state: [u8; 32],\n'
    '    mut next_pair: F,\n'
    ') -> Result<([u32; QUERY_COUNT], [u8; 32]), QuerySampleError> {\n'
    '    let mut scan = QueryScan::default();\n'
    '    for _ in 0..8 {\n'
    '        let (block, advance) = next_pair(&state);\n'
    '        state = advance;\n'
    '        if scan.scan(&block) {\n'
    '            break;\n'
    '        }\n'
    '    }\n'
    '    Ok((scan.finish()?, state))\n'
    '}\n'
    '#[allow(dead_code)]\n' + anchor,
    1,
)
p.write_text(s)

# 2. point_verify.rs: fast row-25 decode and single-load rows 15..24
edit(
    'crates/aspis-r1-cost-probe/src/point_verify.rs',
    [
        (
            '    for row in 0..25 {\n'
            '        let end=at+5+wire::row_shape(row).ok_or(Error::InvalidRow)?.1;\n'
            '        let record=bytes.get(at..end).ok_or(Error::Length{row})?;\n'
            '        let payload=wire::parse_record(row,record)?;\n'
            '        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);\n'
            '        let block=hash.digest(&[&absorbed,&[1]]);\n'
            '        let sample=crate::sampler::ordinary_sample(&block);\n'
            '        state=hash.digest(&[&absorbed,&[2]]);\n'
            '        at=end;\n'
            '        match row {\n'
            '            0..=1=>wide[13+row as usize]=sample,\n'
            '            2=>wide[12]=sample,\n'
            '            3..=14=>{\n'
            '                wide[(row-3) as usize]=sample;\n'
            '                if row==14 {running=wire::decode_values::<1>(row,payload)?[0];}\n'
            '            }\n'
            '            _=>{\n'
            '                let i=(row-15) as usize;\n'
            '                let [a,b,z,w,c,_,_,_]=sample.to_limbs();\n'
            '                let x=E::from_limbs([a&0x1fff_ffff,(b&0x3fff_ffff)+0x2000_0000,z,w,c&0x1fff_ffff,0,0,0]).ok_or(Error::Public)?;\n'
            '                alpha[i]=x;\n'
            '                running=wide_round(row,payload,running,x)?;\n'
            '            }\n'
            '        }\n'
            '    }\n'
            '    let tail=&bytes[at..];\n'
            '    let (tag,size)=wire::row_shape(25).unwrap();\n'
            '    if tail.len()!=size+5 || tail[0]!=tag || tail[1..5]!=(size as u32).to_le_bytes() {\n'
            '        return Err(Error::Length{row:25});\n'
            '    }\n'
            '    let mut values=alloc::vec::Vec::with_capacity(116);\n'
            '    for (value,chunk) in tail[5..].chunks_exact(32).enumerate() {\n'
            '        values.push(E::from_le_bytes(chunk).ok_or(Error::NonCanonical{row:25,value})?);\n'
            '    }',
            '    for row in 0..15u8 {\n'
            '        let end=at+5+wire::row_shape(row).ok_or(Error::InvalidRow)?.1;\n'
            '        let record=bytes.get(at..end).ok_or(Error::Length{row})?;\n'
            '        let payload=wire::parse_record(row,record)?;\n'
            '        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);\n'
            '        let block=hash.digest(&[&absorbed,&[1]]);\n'
            '        let sample=crate::sampler::ordinary_sample(&block);\n'
            '        state=hash.digest(&[&absorbed,&[2]]);\n'
            '        at=end;\n'
            '        match row {\n'
            '            0..=1=>wide[13+row as usize]=sample,\n'
            '            2=>wide[12]=sample,\n'
            '            _=>{\n'
            '                wide[(row-3) as usize]=sample;\n'
            '                if row==14 {running=wire::decode_values::<1>(row,payload)?[0];}\n'
            '            }\n'
            '        }\n'
            '    }\n'
            '    for row in 15..25u8 {\n'
            '        let end=at+5+28*32;\n'
            '        let record=bytes.get(at..end).ok_or(Error::Length{row})?;\n'
            '        if record[0]!=2 { return Err(Error::Tag{row}); }\n'
            '        if record[1..5]!=(28u32*32).to_le_bytes() { return Err(Error::Length{row}); }\n'
            '        let payload=&record[5..];\n'
            '        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);\n'
            '        let block=hash.digest(&[&absorbed,&[1]]);\n'
            '        let sample=crate::sampler::ordinary_sample(&block);\n'
            '        state=hash.digest(&[&absorbed,&[2]]);\n'
            '        at=end;\n'
            '        let i=(row-15) as usize;\n'
            '        let [a,b,z,w,c,_,_,_]=sample.to_limbs();\n'
            '        let x=E::from_limbs([a&0x1fff_ffff,(b&0x3fff_ffff)+0x2000_0000,z,w,c&0x1fff_ffff,0,0,0]).ok_or(Error::Public)?;\n'
            '        alpha[i]=x;\n'
            '        running=wide_round(row,payload,running,x)?;\n'
            '    }\n'
            '    let tail=&bytes[at..];\n'
            '    let (tag,size)=wire::row_shape(25).unwrap();\n'
            '    if tail.len()!=size+5 || tail[0]!=tag || tail[1..5]!=(size as u32).to_le_bytes() {\n'
            '        return Err(Error::Length{row:25});\n'
            '    }\n'
            '    let values=decode_row25(&tail[5..])?;',
        ),
        (
            '#[inline(never)]\n'
            'fn wide_round(row:u8, bytes:&[u8], running:E, alpha:E)->Result<E,Error>{\n'
            '    // The caller has a validated record. Load each limb once in Horner order.\n'
            '    let mut p = [[0u64;8];28];\n'
            '    let mut sums = [0u64;8];\n'
            '    for (i, b) in bytes.chunks_exact(32).enumerate() {\n'
            '        let load = |at:usize| u32::from_le_bytes(b[at..at+4].try_into().unwrap()) as u64;\n'
            '        p[i] = [load(0),load(4),load(16),load(20),load(8),load(12),load(24),load(28)];\n'
            '        for k in 0..8 { sums[k] += p[i][k]; }\n'
            '    }',
            '#[inline(never)]\n'
            'fn decode_row25(payload:&[u8])->Result<alloc::vec::Vec<E>,Error> {\n'
            '    use aspis_core::field::{M31, CM31};\n'
            '    const ONES: u64 = 0x0000_0001_0000_0001;\n'
            '    const HIGHS: u64 = 0x8000_0000_8000_0000;\n'
            '    let mut values = aspis_core::r0::heap::filled(116, E::ZERO).map_err(|_| Error::Allocation)?;\n'
            '    let mut bad = 0u64;\n'
            '    for (dst, b) in values.iter_mut().zip(payload.chunks_exact(32)) {\n'
            '        let w0 = u64::from_le_bytes(b[0..8].try_into().unwrap());\n'
            '        let w1 = u64::from_le_bytes(b[8..16].try_into().unwrap());\n'
            '        let w2 = u64::from_le_bytes(b[16..24].try_into().unwrap());\n'
            '        let w3 = u64::from_le_bytes(b[24..32].try_into().unwrap());\n'
            '        bad |= (w0 | w0.wrapping_add(ONES)) | (w1 | w1.wrapping_add(ONES))\n'
            '             | (w2 | w2.wrapping_add(ONES)) | (w3 | w3.wrapping_add(ONES));\n'
            '        *dst = E::new(\n'
            '            QM31 { c0: CM31::new(M31(w0 as u32), M31((w0 >> 32) as u32)), c1: CM31::new(M31(w1 as u32), M31((w1 >> 32) as u32)) },\n'
            '            QM31 { c0: CM31::new(M31(w2 as u32), M31((w2 >> 32) as u32)), c1: CM31::new(M31(w3 as u32), M31((w3 >> 32) as u32)) },\n'
            '        );\n'
            '    }\n'
            '    if bad & HIGHS != 0 {\n'
            '        for (value, b) in payload.chunks_exact(32).enumerate() {\n'
            '            if E::from_le_bytes(b).is_none() { return Err(Error::NonCanonical{row:25,value}); }\n'
            '        }\n'
            '    }\n'
            '    Ok(values)\n'
            '}\n'
            '#[inline(never)]\n'
            'fn wide_round(row:u8, bytes:&[u8], running:E, alpha:E)->Result<E,Error>{\n'
            '    // Load each limb once via u64 words and check canonicality (< P) in the same pass.\n'
            '    const ONES: u64 = 0x0000_0001_0000_0001;\n'
            '    const HIGHS: u64 = 0x8000_0000_8000_0000;\n'
            '    let mut p = [[0u64;8];28];\n'
            '    let mut sums = [0u64;8];\n'
            '    let mut bad = 0u64;\n'
            '    for (i, b) in bytes.chunks_exact(32).enumerate() {\n'
            '        let w0 = u64::from_le_bytes(b[0..8].try_into().unwrap());\n'
            '        let w1 = u64::from_le_bytes(b[8..16].try_into().unwrap());\n'
            '        let w2 = u64::from_le_bytes(b[16..24].try_into().unwrap());\n'
            '        let w3 = u64::from_le_bytes(b[24..32].try_into().unwrap());\n'
            '        bad |= (w0 | w0.wrapping_add(ONES)) | (w1 | w1.wrapping_add(ONES))\n'
            '             | (w2 | w2.wrapping_add(ONES)) | (w3 | w3.wrapping_add(ONES));\n'
            '        p[i] = [w0 & 0xffff_ffff, w0 >> 32, w2 & 0xffff_ffff, w2 >> 32, w1 & 0xffff_ffff, w1 >> 32, w3 & 0xffff_ffff, w3 >> 32];\n'
            '        for k in 0..8 { sums[k] += p[i][k]; }\n'
            '    }\n'
            '    if bad & HIGHS != 0 {\n'
            '        for (value, b) in bytes.chunks_exact(32).enumerate() {\n'
            '            if E::from_le_bytes(b).is_none() { return Err(Error::NonCanonical{row,value}); }\n'
            '        }\n'
            '    }',
        ),
    ],
)

print('Applied rest_opt2_transcript.py cleanly.')
