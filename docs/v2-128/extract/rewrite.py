"""Run in the source tree created by prepare_v2_record.sh."""
from pathlib import Path
import re
import sys

prover = '--prover' in sys.argv

probe = Path('crates/aspis-r1-cost-probe/src')
program = Path('programs/r1-cost-probe/src')
types = Path('crates/aspis-statement/src/pool_v1/f5w24_types.rs')


def splice(s, start, stop, new):
    a = s.index(start)
    b = s.index(stop, a)
    return s[:a] + new + s[b:]


def options(s):
    return re.sub(r'= ([^;\n]+?)\.ok_or\((Error::\w+)\)\?',
                  r'= match \1 { Some(v) => v, None => return Err(\2) }', s)

t = types.read_text()

if not prover:
    # Specialise the binding hash callback. Keep the shared public implementation
    # for the pool and the native tests.
    binding = t[t.index('pub fn terminal_result_binding_hash_24'):].split('\n}', 1)[0] + '\n}'
    binding = binding.replace('pub fn terminal_result_binding_hash_24<F: Fn(&[&[u8]]) -> [u8; 32]>',
                              'fn binding_24').replace('    hash: F,\n', '').replace('    hash(&[', '    sol_hash(&[')
    adapter = program / 'r1_pool_adapter_w24.rs'
    s = adapter.read_text()
    s = s.replace('terminal_result_binding_hash_24(\n        sol_hash,', 'binding_24(')
    s += '\n' + binding + '\n'
    # Same first duplicate and InvalidArgument as r1_pool_adapter.rs:224-234.
    s = splice(s, '    for (index, account) in accounts.iter().enumerate()', '    Ok(())',
               ''.join(f'    if *accounts[{i}].key == *accounts[{j}].key {{ return Err(ProgramError::InvalidArgument); }}\n'
                       for j in range(7) for i in range(j)))
    adapter.write_text(s)

# The fixed-width fields are in bounds after checking the enclosing length.
t = t.replace('frontier[l] = decode_digest24_canonical(bytes[s..s + 40].try_into().map_err(|_| ())?)?;',
              '''let mut raw = [0; 40];
            raw.copy_from_slice(&bytes[s..s + 40]);
            match decode_digest24_canonical(&raw) {
                Ok(d) => frontier[l] = d,
                Err(()) => break,
            }''').replace('        let tree = Self {\n            next_leaf_index,',
                           '        if l != TREE_DEPTH_24 { return Err(()); }\n        let tree = Self {\n            next_leaf_index,')
t = t.replace('lane_sequences[i] = u64::from_le_bytes(bytes[s..s + 8].try_into().map_err(|_| ())?);',
              '''let mut raw = [0; 8];
            raw.copy_from_slice(&bytes[s..s + 8]);
            lane_sequences[i] = u64::from_le_bytes(raw);''')
# Give each loop its own borrow of the byte slice. Other decoded
# fields cannot then be live in the symbolic loop context.
for name, first, limit, ty, last in [
    ('lane_sequences', '        let mut lane_sequences', '        let bump = bytes[184]', '[u64; LANE_COUNT_24]', 'lane_sequences'),
    ('frontier', '        let mut frontier = [[M31::ZERO; 10]; TREE_DEPTH_24];\n        let mut l = 0;\n        while l < TREE_DEPTH_24 {\n            let s = 48 + 40 * l;', '        let tree = Self {', '[Digest24; TREE_DEPTH_24]', 'frontier')
]:
    a = t.index(first)
    b = t.index(limit, a)
    body = t[a:b]
    t = t[:a] + f'        let {last} = decode_{name}(bytes)?;\n' + t[b:]
    t += f'\n#[inline(always)]\nfn decode_{name}(bytes: &[u8]) -> Result<{ty}, ()> {{\n{body}        Ok({last})\n}}\n'
types.write_text(t)

p = probe / 'f5w24_verify.rs'
s = options(p.read_text())
s = s.replace('for (dst, b) in out.iter_mut().zip(bytes.chunks_exact(20)) {',
              'for (i, b) in bytes.chunks_exact(20).enumerate() {').replace('*dst = F([l0', 'out[i] = F([l0')
# Finish each record borrow before returning the next transcript state.
# Only the first five header bytes can be copied for a zero-size row.
a = s.index('    let mut hdr = [0u8; 39];', s.index('pub fn read_state_f5_with_slices'))
b = s.index('    let tail = &sem_prefix', a)
s = s[:a] + '''    let mut at = 32usize;
    let mut failure = None;
    for row in 0..27u8 {
        match read_row(row, sem_prefix, at, hash, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                match row {
                    0..=3 => wide[13 + row as usize] = sample,
                    4 => wide[12] = sample,
                    5..=16 => wide[(row - 5) as usize] = sample,
                    _ => alpha[(row - 17) as usize] = sample,
                }
            }
            Err(e) => { failure = Some(e); break; }
        }
    }
    if let Some(e) = failure { return Err(e); }
''' + s[b:] + '''
#[inline(always)]
fn read_row<H: Digest32>(row: u8, sem_prefix: &[u8], at: usize, hash: H,
    mut state: [u8; 32], running: F) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = if row < 17 {
        match row_shape_f5(row) { Some(v) => v.1, None => return Err(Error::Semantic) }
    } else { 27 * F_BYTES };
    let end = at + 5 + size;
    let record = match sem_prefix.get(at..end) { Some(v) => v, None => return Err(Error::Semantic) };
    let payload = parse_record_f5(row, record)?;
    let mut hdr = [0u8; 39];
    let mut sbuf = [0u8; 33];
    let mut block = [0u8; 32];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + row;
    let absorbed_out: &mut [u8; 32] = (&mut sbuf[..32]).try_into().unwrap();
    if size == 0 {
        hdr[34..39].copy_from_slice(record);
        hash.digest_into(&[&hdr], absorbed_out);
    } else {
        hash.digest_into(&[&hdr[..34], record], absorbed_out);
    }
    sbuf[32] = 1;
    hash.digest_into(&[&sbuf], &mut block);
    let sample = ordinary_sample_f(&block);
    sbuf[32] = 2;
    hash.digest_into(&[&sbuf], &mut state);
    let sum = if row < 16 { running } else if row == 16 {
        match F::from_le_bytes(payload) { Some(v) => v, None => return Err(Error::Semantic) }
    } else { wide_round_f5(payload, running, sample)? };
    Ok((end, state, sample, sum))
}
'''
p.write_text(s)

p = probe / 'f5w24_format.rs'
s = p.read_text()
s = s.replace('let mut chunks32 = slice.chunks_exact(32);\n    for b in &mut chunks32 {', 'for b in slice.chunks_exact(32) {')
s = s.replace('let mut chunks8 = chunks32.remainder().chunks_exact(8);\n    for b in &mut chunks8 {',
              'let tail = &slice[slice.len() / 32 * 32..];\n    for b in tail.chunks_exact(8) {')
s = s.replace('let rem = chunks8.remainder();', 'let rem = &tail[tail.len() / 8 * 8..];')
p.write_text(s)

p = probe / 'f5w24_one_tx.rs'
s = p.read_text()
tail = s[s.rindex('#[cfg(feature = "prover")]', 0, s.index('pub fn compute_geometry_hints_f5')):]
s = options(s[:-len(tail)])
s = s.replace('.map(u64::from)', '.map(|v| v as u64)')
s = s.replace('for (&query, row) in queries.iter().zip(hints.chunks_exact(20)) {',
              'for (index, row) in hints.chunks_exact(20).enumerate() {\n        let query = queries[index];')
s = s.replace('for k in &mut keys {', 'for i in 0..QUERIES {\n        let k = &mut keys[i];')
s = splice(s, '    for &gap in &[9usize, 4, 1]', '    keys\n}', '''    for pass in 0..3 {
        let gap = [9usize, 4, 1][pass];
        let mut i = gap;
        while i < QUERIES {
            insert_key(&mut keys, i, gap);
            i += 1;
        }
    }
''')
s += '''
#[inline(always)]
fn insert_key(keys: &mut [u64; QUERIES], i: usize, gap: usize) {
    let mut j = i;
    while j >= gap && keys[j - gap] > keys[j] {
        keys.swap(j - gap, j);
        j -= gap;
    }
}
'''
s = s.replace('for (i, chunk) in openings.chunks_exact(OPENING_BYTES).take(QUERIES).enumerate() {',
              '''let count = openings.len() / OPENING_BYTES;
    let end = if count < QUERIES { count } else { QUERIES };
    for i in 0..end {
        let chunk = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];''')
s = s.replace('let ms = [&m0, &m1, &m2, &m3];', 'let ms = [m0, m1, m2, m3];')
s = s.replace('let mk = ms[k];', 'let mk = &ms[k];')
# Each lane has exactly seven groups of three. Keep the carry after
# each group, including the seventh.
s = splice(s, '        let mut c_chunks', '            let c = cc[0].0;', '''        const _: () = assert!(QUERIES == 21);
        for group in 0..7 {
            let cc = &ck[group * 3..group * 3 + 3];
            let mm = &mk[group * 3..group * 3 + 3];
''')
s = splice(s, '        for (c_el, &m_el)', '        out[k] = F([', '')
s = s.replace('core::array::from_fn(|_| DenseDot::new())', '[' + ', '.join(['DenseDot::new()'] * 4) + ']')
s = splice(s, '    let [dl0', '\n}', '''    let mut result = [G::ZERO; 4];
    for k in 0..4 {
        result[k] = G::new(dots_lo[k].finish().add(col0[k]), dots_hi[k].finish());
    }
    Ok(result)''')
q = Path('crates/aspis-core/src/field/quintic.rs')
q.write_text(q.read_text().replace('pub struct DenseDot {', '#[derive(Clone, Copy)]\npub struct DenseDot {'))

# Isolate one level so neither buffer changes borrow direction in the
# inner loop. Return None at exactly the old truncated-sibling branch.
for pair in (False, True):
    suffix = 'pair_' if pair else ''
    start = s.index('fn verify_parents_' + suffix + 'prefixed_f5')
    a = s.index('    let mut level =', start)
    b = s.index('        let mut i = 0usize;', a)
    c = s.index('        n = w;', b)
    d = s.index('\n    }', c) + 6
    loop = s[b:c].replace('return Err(Error::Parse);', 'break;')
    args = ['0', '1'] if pair else ['']
    helper = 'parent_' + suffix + 'level'
    params = ''.join(f', src{x}: &[PrefixedNode; QUERIES], dst{x}: &mut [PrefixedNode; QUERIES], nodes{x}: &[u8]' for x in args)
    body = f'''
#[inline(always)]
fn {helper}<H: Digest32>(hash: H, ix: &mut [u32; QUERIES], n: usize, mut at: usize,
    sib_buf: &mut PrefixedNode, nodes_len: usize{params}) -> Option<(usize, usize)> {{
{loop}
    if i == n {{ Some((w, at)) }} else {{ None }}
}}
'''
    def call(even):
        args_list = ''
        for x in args:
            src, dst = (f'buf_a{x}', f'&mut buf_b{x}') if even else (f'&buf_b{x}', f'buf_a{x}')
            args_list += f', {src}, {dst}, nodes{x}'
        return f'{helper}(hash, ix, n, at, &mut sib_buf, nodes_len{args_list})'
    s = s[:a] + f'''    let mut level = 0usize;
    while level < TREE_LEVELS {{
        let step = if level & 1 == 0 {{ {call(True)} }} else {{ {call(False)} }};
        match step {{
            Some((w, end)) => {{ n = w; at = end; }},
            None => break,
        }}
        level += 1;
    }}
    if level != TREE_LEVELS {{ return Err(Error::Parse); }}''' + s[d:] + body
# Isolate the order test and padding scans from the level loop.
for pair in (False, True):
    suffix = 'pair_' if pair else ''
    start = s.index('fn verify_parents_' + suffix + 'prefixed_f5')
    a = s.index('    let mut chk', start)
    b = s.index('    let mut buf_b', a)
    s = s[:a] + '    strict_order(ix, n)?;\n' + s[b:]
    a = s.index('    let mut rem', start)
    b = s.index('\n}', a)
    helper = 'padding_' + suffix + 'check'
    names = ['nodes0', 'nodes1'] if pair else ['nodes']
    params = ', '.join(k + ': &[u8]' for k in names)
    s = s[:a] + f'''    {helper}({", ".join(names)}, at)
}}

#[inline(always)]
fn {helper}({params}, at: usize) -> Result<(), Error> {{
''' + s[a:]
s += '''
#[inline(always)]
fn strict_order(ix: &[u32; QUERIES], n: usize) -> Result<(), Error> {
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] { break; }
        chk += 1;
    }
    if chk < n { Err(Error::Parse) } else { Ok(()) }
}

'''
p.write_text(s + tail)

q.write_text(q.read_text().replace('pub struct ScalarDot {', '#[derive(Clone, Copy)]\npub struct ScalarDot {'))
p = types.with_name('f5w24_terminal.rs')
s = p.read_text().replace('        let [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] = dots;\n', '')
s = re.sub(r'\bd(\d)\.finish\(\)', r'dots[\1].finish()', s)
p.write_text(s)
p = types.with_name('f5w24_copy.rs')
s = p.read_text()
s = splice(s, '        let mut b = 58;', '        dot.push(',
           ''.join(f'        s_path = s_path.add(self.high[{b}]);\n' for b in range(58, 63)))
p.write_text(s)

# Aeneas models wrapping shifts with a U32 count. The literal counts
# are at most 31. The two variable counts index a table of 13 patterns.
for path in [q, types.with_name('f5w24_copy.rs'), types.with_name('f5w24_terminal.rs'),
             probe / 'f5w24_one_tx.rs']:
    def shifts(line):
        code, sep, comment = line.partition('//')
        code = re.sub(r'((?:<<|>>)=? )(\d+)\b', r'\1\2u32', code)
        code = re.sub(r'((?:<<|>>) )p_idx\b', r'\1(p_idx as u32)', code)
        return code + sep + comment
    path.write_text(''.join(shifts(line) for line in path.read_text().splitlines(True)))

# Preserve the contiguous array layout. Short rows bound the length of
# each Array.make literal in Lean.
import ast
p = probe / 'fast_domain.rs'
s = p.read_text()
for name, size, index in [('TABLE_A', 2048, 'index & 2047'), ('TABLE_B', 1024, 'index >> 11u32')]:
    original = next(line for line in s.splitlines() if line.startswith('const ' + name + ':'))
    values = ast.literal_eval(original.split(' = ')[1][:-1])
    assert len(values) == size
    rows = [values[i:i+64] for i in range(0, size, 64)]
    assert all(rows[i // 64][i % 64] == v for i, v in enumerate(values))
    s = s.replace(original, f'const {name}: [[(u32, u32); 64]; {len(rows)}] = {rows};')
    s = s.replace(f'{name}[{index}]', f'{name}[({index}) / 64][({index}) % 64]')
p.write_text(s)

if not prover:
    # The SDK borrows have a backwards component in Aeneas. Do not pass a
    # Ref through Try.branch, whose native Lean signature lacks that component.
    for path in [adapter, program / 'r1_pool_adapter_owned.rs']:
        s = path.read_text()
        s = re.sub(r'= ([\w\[\]]+\.try_borrow_data\(\))\?;', r'= match \1 { Ok(v) => v, Err(e) => return Err(e) };', s)
        path.write_text(s)
for path in [probe / 'f5w24_one_tx.rs', probe / 'f5w24_verify.rs']:
    path.write_text(path.read_text().replace('<< TREE_LEVELS', '<< (TREE_LEVELS as u32)'))

if not prover:
    owned = program / 'r1_pool_adapter_owned.rs'
    s = owned.read_text()
    slot = 'match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) }'
    a = s.index(slot, s.index('let proof_borrow = match accounts[0].try_borrow_data()'))
    s = s[:a] + 'read_slot()' + s[a+len(slot):]
    s += '\n#[inline(always)]\nfn read_slot() -> Result<u64, ProgramError> { ' + slot + ' }\n'
    owned.write_text(s)
p = probe / 'f5w24_verify.rs'

# No borrowed public slices survive into the loop join.
s = p.read_text()
a = s.index('    let mut running = F::ZERO;', s.index('pub fn read_state_f5'))
b = s.index('    let tail = &sem_prefix', a)
loop = s[a:b]
s = s[:a] + '''    let (at, state, running) = read_rows(sem_prefix, hash, state, &mut wide, &mut alpha)?;
''' + s[b:] + '''
#[inline(always)]
fn read_rows<H: Digest32>(sem_prefix: &[u8], hash: H, mut state: [u8; 32],
    wide: &mut [F; 17], alpha: &mut [F; 10]) -> Result<(usize, [u8; 32], F), Error> {
''' + loop + '''    Ok((at, state, running))
}
'''
p.write_text(s)


if prover:
    sys.exit(0)

# Keep the native Lean printer below its indentation limit. The branch
# already returns on every path (r1_pool_adapter.rs:555-700).
p = Path('programs/r1-cost-probe/src/r1_pool_adapter_w24.rs')
s = p.read_text()
a = s.index('fn authenticate_registry_w24(')
b = s.index('    if pool_program.to_bytes()', a)
c = s.index('        let loader =', b)
d = s.index('        return Ok(());', c)
args = s[a:b].replace('authenticate_registry_w24', 'authenticate_immutable').replace('    pool_program: &Pubkey,\n', '')
helper = args.replace('    current_slot: u64,', '    current_slot: u64,\n    reg_program: Pubkey,')
p.write_text(s[:c] + '''        return authenticate_immutable(verifier_program, master_acct, master,
            registry_acct, entry_acct, current_slot, reg_program);
''' + s[d+len('        return Ok(());\n'):] + '\n#[inline(always)]\n' +
             helper + s[c:d] + '        Ok(())\n}\n')
