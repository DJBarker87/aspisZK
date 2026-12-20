"""Translate the ASQ8 fallback reached from the same entry as ASQ2."""
from pathlib import Path
import re

probe = Path('crates/aspis-r1-cost-probe/src')


def options(s):
    return re.sub(r'= ([^;\n]+?)\.ok_or\((Error::\w+)\)\?',
                  r'= match \1 { Some(v) => v, None => return Err(\2) }', s)


p = probe / 'f5_format.rs'
s = p.read_text().replace('let mut chunks = slice.chunks_exact(8);\n    for b in &mut chunks {', 'for b in slice.chunks_exact(8) {')
p.write_text(s.replace('let rem = chunks.remainder();', 'let rem = &slice[slice.len() / 8 * 8..];'))

p = probe / 'f5_verify.rs'
s = options(p.read_text())
s = s.replace('for (dst, b) in out.iter_mut().zip(bytes.chunks_exact(20)) {',
              'for (i, b) in bytes.chunks_exact(20).enumerate() {').replace('*dst = F([l0', 'out[i] = F([l0')
a = s.index('    let mut k = 0;', s.index('pub fn wide_round_f5'))
b = s.index('    let b0 =', a)
s = s[:a] + ''.join(f'    if red_u64(sums[{i}] + p[0][{i}]) != running.0[{i}] {{ return Err(Error::Semantic); }}\n' for i in range(5)) + s[b:]
a = s.index('    for row in 0..15u8')
b = s.index('    let tail = &sem_prefix', a)
s = s[:a] + '''    let mut failure = None;
    for row in 0..25u8 {
        match read_row(row, sem_prefix, at, hash, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                match row {
                    0..=1 => wide[13 + row as usize] = sample,
                    2 => wide[12] = sample,
                    3..=14 => wide[(row - 3) as usize] = sample,
                    _ => alpha[(row - 15) as usize] = sample,
                }
            }
            Err(e) => { failure = Some(e); break; }
        }
    }
    if let Some(e) = failure { return Err(e); }
''' + s[b:] + '''
#[inline(always)]
fn read_row<H: Digest32>(row: u8, sem_prefix: &[u8], at: usize, hash: H,
    state: [u8; 32], running: F) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = if row < 15 {
        match row_shape_f5(row) { Some(v) => v.1, None => return Err(Error::Semantic) }
    } else { 28 * F_BYTES };
    let end = at + 5 + size;
    let record = match sem_prefix.get(at..end) { Some(v) => v, None => return Err(Error::Semantic) };
    let payload = parse_record_f5(row, record)?;
    let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
    let block = hash.digest(&[&absorbed, &[1]]);
    let sample = ordinary_sample_f(&block);
    let next = hash.digest(&[&absorbed, &[2]]);
    let sum = if row < 14 { running } else if row == 14 {
        match F::from_le_bytes(payload) { Some(v) => v, None => return Err(Error::Semantic) }
    } else { wide_round_f5(payload, running, sample)? };
    Ok((end, next, sample, sum))
}
'''
p.write_text(s)

# No borrowed public slices survive into the loop join.
s = p.read_text()
a = s.index('    let mut running = F::ZERO;', s.index('pub fn read_state_f5'))
b = s.index('    let tail = &sem_prefix', a)
loop = s[a:b]
s = s[:a] + '''    let (at, state, running) = read_rows(sem_prefix, hash, state, &mut wide, &mut alpha)?;
''' + s[b:] + '''
#[inline(always)]
fn read_rows<H: Digest32>(sem_prefix: &[u8], hash: H, mut state: [u8; 32],
    wide: &mut [F; 15], alpha: &mut [F; 10]) -> Result<(usize, [u8; 32], F), Error> {
''' + loop + '''    Ok((at, state, running))
}
'''
p.write_text(s)
p = probe / 'transcript.rs'
s = p.read_text().replace('let (q, state) = cu_scan::queries_lazy(self.state, |st| {',
                         'let hash = self.hash;\n        let (q, state) = cu_scan::queries_lazy(self.state, move |st| {').replace('self.hash.digest(&[st,', 'hash.digest(&[st,')
p.write_text(s)

p = probe / 'f5_one_tx.rs'
s = p.read_text()
tail = s[s.index('pub fn compute_geometry_hints_f5'):]
s = options(s[:-len(tail)])
s = s.replace('.map(u64::from)', '.map(|v| v as u64)')
s = s.replace('for (&query, row) in queries.iter().zip(hints.chunks_exact(20)) {',
              'for (index, row) in hints.chunks_exact(20).enumerate() {\n        let query = queries[index];')
s = s.replace('for k in &mut keys {', 'for i in 0..QUERIES {\n        let k = &mut keys[i];')
s = s.replace('for v in acc.iter_mut() {\n                *v = fold_m31(*v);', 'for j in 0..acc.len() {\n                acc[j] = fold_m31(acc[j]);')
a = s.index('    let mut at = 0usize;', s.index('fn oct_parents_f5'))
b = s.index('    if n != 1', a)
# No change to the partition of the slices passed to the digest.
s = s[:a] + '''    let mut at = 0usize;
    let mut level = 0;
    while level < 8 {
        match oct_level(hash, ix, val, n, at, nodes) {
            Some((end, w)) => { at = end; n = w; }
            None => break,
        }
        level += 1;
    }
    if level != 8 { return Err(Error::Parse); }
''' + s[b:]
s += '''
#[inline(always)]
fn oct_level<H: Digest32>(hash: H, ix: &mut [u32; QUERIES], val: &mut [[u8; 32]; QUERIES],
    n: usize, mut at: usize, nodes: &[u8]) -> Option<(usize, usize)> {
    let mut i = 0;
    let mut w = 0;
    let mut tmp = [0u8; 32];
    while i < n {
        let parent = ix[i] >> 3;
        match oct_digest(hash, ix, val, n, i, at, nodes, parent, &mut tmp) {
            Some((next, end)) => { i = next; at = end; }
            None => break,
        }
        val[w] = tmp;
        ix[w] = parent;
        w += 1;
    }
    if i == n { Some((at, w)) } else { None }
}

#[inline(always)]
fn oct_digest<H: Digest32>(hash: H, ix: &[u32; QUERIES], val: &[[u8; 32]; QUERIES],
    n: usize, mut i: usize, mut at: usize, nodes: &[u8], parent: u32, tmp: &mut [u8; 32]) -> Option<(usize, usize)> {
    let prefix8: [u8; 2] = [0x52, 8];
    if i + 1 == n || ix[i + 1] >> 3 != parent {
        let sib = nodes.get(at..at + 224)?;
        let slot = (ix[i] as usize) & 7;
        if slot == 0 {
            hash.digest_into(&[&prefix8, &val[i], sib], tmp);
        } else if slot == 7 {
            hash.digest_into(&[&prefix8, sib, &val[i]], tmp);
        } else {
            let cut = slot * 32;
            hash.digest_into(&[&prefix8, &sib[..cut], &val[i], &sib[cut..]], tmp);
        }
        return Some((i + 1, at + 224));
    }
    let mut slices: [&[u8]; 10] = [&[]; 10];
    slices[0] = &prefix8;
    let mut k = 1usize;
    let mut next = 0usize;
    let mut fail = false;
    while i < n {
        if ix[i] >> 3 != parent { break; }
        let slot = (ix[i] as usize) & 7;
        if slot > next {
            let end = at + 32 * (slot - next);
            if end > nodes.len() { fail = true; break; }
            slices[k] = &nodes[at..end];
            k += 1;
            at = end;
        }
        slices[k] = &val[i];
        k += 1;
        next = slot + 1;
        i += 1;
    }
    if fail { return None; }
    if next < 8 {
        let end = at + 32 * (8 - next);
        slices[k] = nodes.get(at..end)?;
        k += 1;
        at = end;
    }
    hash.digest_into(&slices[..k], tmp);
    Some((i, at))
}

'''
attr = s.rindex('#[cfg(feature = "prover")]')
s = s[:attr] + s[s.index('\n#[inline(always)]\nfn oct_level'):] + s[attr:s.index('\n#[inline(always)]\nfn oct_level')]
s = re.sub(r'((?:<<|>>) )(\d+)\b', r'\1\2u32', s)
p.write_text(s + tail)

# Carry only integer slice descriptors across the loop. A node span has
# positive length. A zero length selects a known child by its index.
s = p.read_text()
a = s.index('    let mut slices:', s.index('fn oct_digest'))
b = s.index('    let mut k =', a)
s = s[:a] + '    let mut spans = [(0usize, 0usize); 10];\n' + s[b:]
s = s.replace('slices[k] = &nodes[at..end];', 'spans[k] = (at, end - at);')
s = s.replace('slices[k] = &val[i];', 'spans[k] = (i, 0);')
s = s.replace('slices[k] = nodes.get(at..end)?;', 'nodes.get(at..end)?;\n        spans[k] = (at, end - at);')
a = s.index('    hash.digest_into(&slices[..k]', a)
parts = ''.join(f'        segment(val, nodes, spans[{i}]),\n' for i in range(1, 10))
s = s[:a] + '    let slices: [&[u8]; 10] = [&prefix8,\n' + parts + '    ];\n' + s[a:]
p.write_text(s + '''
#[inline(always)]
fn segment<'a>(val: &'a [[u8; 32]; QUERIES], nodes: &'a [u8], span: (usize, usize)) -> &'a [u8] {
    let (start, len) = span;
    if len == 0 { return &val[start]; }
    &nodes[start..start + len]
}
''')

# Return field elements from the match instead of a borrowed public view.
p = Path('crates/aspis-statement/src/pool_v1/f5_terminal.rs')
s = p.read_text()
a = s.index('        let public = match self {', s.index('pub fn terminal_f5('))
b = s.index('        let eq =', a)
p.write_text(s[:a] + '''        let (composition, h, active) = match self {
            Self::Transfer(p, t) =>
                composition_f5(private_public(p, t), claims, alpha, wide[13], wide[14], wide[12]),
            Self::Withdrawal(p, t) =>
                composition_f5(withdrawal_public(p, t), claims, alpha, wide[13], wide[14], wide[12]),
        }?;
''' + s[b:])
