"""Single-worker HOST_HASH specialisation of the pass 11 tree after rewrite.py --prover."""
from pathlib import Path
from hashlib import sha256
import re
from textwrap import dedent, indent

probe = Path('crates/aspis-r1-cost-probe/src')
stmt = Path('crates/aspis-statement/src/pool_v1')
prover = probe / 'f5w24_prover.rs'
rank = probe / 'f5w24_rank.rs'
assert sha256(prover.read_bytes()).hexdigest() == 'afa747a25e71a7fe9096bc0b21f5a23403bbfd5a6882eacea116587f6db1ca9c'
assert sha256(rank.read_bytes()).hexdigest() == 'd023e64c62032ddda684066859d9cd3927b6932069f841c5b15b12a52b1b5c7d'


def splice(s, start, end, replacement):
    i = s.index(start)
    return s[:i] + replacement + s[s.index(end, i + len(start)):]


def shifts(s):
    # All these variable counts are bit indices below the operand width.
    def edit(line):
        code, sep, comment = line.partition('//')
        code = re.sub(r'((?:<<|>>)=? )(\d+)\b', r'\1\2u32', code)
        code = re.sub(r'((?:<<|>>) )(SUBTREE_BITS|SHIFT_PER_LEVEL|shift|bit|d|depth|prefix_len|trailing|i)\b',
                      r'\1(\2 as u32)', code)
        code = re.sub(r'((?:<<|>>) )(\((?:row & 15|r & 15|j & 15|2 \* d)\))', r'\1(\2 as u32)', code)
        return code + sep + comment
    return ''.join(edit(line) for line in s.splitlines(True))


p = probe / 'f5w24_weights.rs'
p.write_text(shifts(p.read_text()))

# Preserve the first acceptable word and advance the counter once per block.
p = stmt / 'f5w24_trace.rs'
s = p.read_text().replace('apply_hiding_noise_24<F: Fn(&[&[u8]]) -> [u8; 32]>', 'apply_hiding_noise_24<F: aspis_core::Digest32>')
s = splice(s, '    let mut next_m31 =', '    for col in 0..BASE_COLS_24', '''    fn draw<F: aspis_core::Digest32>(hash: F, seed: &[u8; 32], counter: &mut u64) -> M31 {
        loop {
            let block = hash.digest(&[b"UNPROVED:V2:F5W24:TRACE-NOISE", seed, &counter.to_le_bytes()]);
            *counter += 1;
            let mut i = 0;
            let mut w = P;
            while i < 8 && w == P {
                w = u32::from_le_bytes(block[4*i..4*i+4].try_into().unwrap()) & 0x7fff_ffff;
                i += 1;
            }
            if w < P { break M31(w); }
        }
    }
''')
p.write_text(shifts(s.replace('let v = next_m31();', 'let v = draw(hash, seed, &mut counter);')))

p = stmt / 'f5w24_copy.rs'
s = p.read_text().replace('for slot in &mut powers {\n        *slot = p;', 'for i in 0..24 {\n        powers[i] = p;')
s = s.replace('let slice_sum = |start: usize, len: usize| -> QM31 {',
              'fn slice_sum(trace_state: &[Vec<M31>; 24], powers: &[QM31; 24], row: usize, start: usize, len: usize) -> QM31 {')
s = s.replace('=> slice_sum(', '=> slice_sum(trace_state, &powers, row, ')
p.write_text(s)

# Keep each SHA input construction in scope, including the inactive zero leaf.
p = probe / 'speed_kernels.rs'
s = p.read_text()
i = s.rindex('mod sha256_fast {')
front, s = s[:i], s[i:]
s = s.replace('use sha2::{Digest as _, Sha256};', '''use sha2::{Digest as _, Sha256};
    #[inline(always)]
    pub fn sha256(bytes: &[u8]) -> [u8; 32] {
        use sha2::{Digest as _, Sha256};
        Sha256::digest(bytes).into()
    }''')
s = re.sub(r'Sha256::digest\((salt_buf|&msg|&inp)\).into\(\)', r'sha256(\1)', s)
s = splice(s, '        let mut blk0 = [0u8; 64];\n        blk0[0] = 0x10;\n        blk0[1] = 0x72;\n        let blk1',
           '    pub fn reduce_binary_level_inplace', '''        let mut msg = [0u8; 2 + FOLDED_G_LEAF_BYTES_K + 32];
        msg[0] = 0x10;
        msg[1] = 0x72;
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            msg[2 + FOLDED_G_LEAF_BYTES_K..].copy_from_slice(&salt);
            out[u] = sha256(&msg);
        }
    }

''')
s = s.replace('for (u, dst) in out.iter_mut().enumerate() {', 'for u in 0..out.len() {').replace('*dst = ', 'out[u] = ')
p.write_text(front.replace('prod >> 31)', 'prod >> 31u32)') + s)

s = rank.read_text()
s = splice(s, '            let Some(i) = (rank..rows)', '            if i != rank', '''            let mut i = rank;
            while i < rows && m[i * cols + j] == F::ZERO { i += 1; }
            if i == rows { continue; }
''')
s = splice(s, '            let (top, rest) = m.split_at_mut((rank', '            rank += 1;', '''            let base = rank * cols;
            let inv = m[base + j].try_inv().unwrap();
            normalise_f5(m, base, cols, inv, nonzero_cols);
            for r in rank+1..rows {
                let off = r * cols;
                let x = m[off + j];
                if x != F::ZERO { subtract_f5(m, base, off, x, nonzero_cols); }
            }
''')
s = splice(s, '    let active = |j:', '    const ROWS:', '''    assert!(queries.len() == QUERIES);
    let mut active = [false; 1024];
    let mut na = 0;
    let mut ns = 0;
    for j in 0..1024 {
        active[j] = w.raw(0, j) == F::ZERO;
        if active[j] { na += 1; }
        if selected(j) { ns += 1; }
    }
    assert!(na == 207 && ns == 280);
    for j in 0..1024 { assert!(!selected(j) || !active[j]); }

''')
s = splice(s, '    let classes: Vec<u8>', '    let res = eliminate_groups_flat', '''    let mut classes = vec![0u8; NCOLS];
    for j in 0..NCOLS {
        classes[j] = if j < 2048 {
            if active[j % 1024] { 3 } else { 2 }
        } else if selected(j - 2048) { 1 } else { 0 };
    }
''')
s = s.replace('for &u in queries {', 'for qi in 0..queries.len() {\n        let u = queries[qi];')
s = s.replace('            let pivot = &basis[p];\n', '').replace('factor.mul(pivot[i])', 'factor.mul(basis[p][i])')
s = s.replace('for (qi, &u) in queries.iter().enumerate() {', '''let mut qi = 0;
    while qi < queries.len() {
        let u = queries[qi];''').replace('let fibre = FibreIndex::new(u as usize).map_err(|_| Error::Query)?;',
                                         'let fibre = match FibreIndex::new(u as usize) { Ok(f) => f, Err(_) => break };')
s = s.replace('    }\n\n    let dep = raw', '''        qi += 1;
    }
    if qi != queries.len() { return Err(Error::Query); }

    let dep = raw''')
s = s.replace('                return Err(Error::Rejected);', '                break;')
s = s.replace('    for col in 0..27 {', '    let mut col = 0;\n    while col < 27 {').replace('    }\n    Ok((col_ranks, full))',
    '        col += 1;\n    }\n    if col != 27 { return Err(Error::Rejected); }\n    Ok((col_ranks, full))')
# Keep the row normalisation and update borrows within one pivot step.
i = s.index('            let mut i = rank;')
j = s.index('            rank += 1;', i)
step = dedent(s[i:j]).replace('if i == rows { continue; }', 'if i == rows { return rank; }')
s = s[:i] + '''            rank = pivot_f5(m, rows, cols, j, rank, &mut nonzero_cols);
''' + s[j+len('            rank += 1;\n'):]
s += '''
fn pivot_f5(m: &mut [F], rows: usize, cols: usize, j: usize, rank: usize,
            nonzero_cols: &mut Vec<usize>) -> usize {
''' + indent(step, '    ') + '''    rank + 1
}

fn normalise_m31(col: &mut [M31], p: usize, inv: M31) {
    for i in p..col.len() { col[i] = col[i].mul(inv); }
}
'''
s = splice(s, '            for i in p..n {\n                col[i] = col[i].mul(inv);',
           '            basis[p].copy_from_slice', '            normalise_m31(col, p, inv);\n')
s = s.replace('            *rank += 1;\n            return;', '            *rank += 1;\n            break;')
# Isolate the two destructive row operations from the pivot search.
s = splice(s, '            for i in p..n {\n                col[i] = col[i].sub(factor.mul(basis',
           '        } else {', '            subtract_m31(col, &basis[p], p, factor);\n')
s += '''
fn subtract_m31(col: &mut [M31], pivot: &[M31], p: usize, factor: M31) {
    for i in p..col.len() { col[i] = col[i].sub(factor.mul(pivot[i])); }
}

fn normalise_f5(m: &mut [F], base: usize, cols: usize, inv: F, nz: &mut Vec<usize>) {
    nz.clear();
    for k in 0..cols {
        let y = m[base + k];
        if y != F::ZERO {
            m[base + k] = y.mul(inv);
            nz.push(k);
        }
    }
}

fn subtract_f5(m: &mut [F], base: usize, off: usize, x: F, nz: &[usize]) {
    for t in 0..nz.len() {
        let k = nz[t];
        m[off + k] = m[off + k].sub(x.mul(m[base + k]));
    }
}
'''
# The Lean module weights also contains PERM.
a = s.index('pub fn ranks_joint_g')
b = s.index('/// Direct F-linear check', a)
s = s[:a] + re.sub(r'\bweights\b', 'relation_weights', s[a:b]) + s[b:]
rank.write_text(shifts(s))

p = probe / 'f5w24_one_tx.rs'
s = p.read_text()
s = splice(s, '    for &query in queries {', '        let u = query as usize;', '''    let mut i = 0;
    while i < QUERIES {
        if geometry_row(queries[i], &mut out).is_err() { break; }
        i += 1;
    }
    if i != QUERIES { return Err(Error::Query); }
    Ok(out)
}

#[cfg(feature = "prover")]
fn geometry_row(query: u32, out: &mut Vec<u8>) -> Result<(), Error> {
        use aspis_core::r0::CodeField;
''')
s = splice(s, '        for d in [circle_x, circle_y, line_x, line_y, z]', '\n}', ''.join(
    f'    let inv = match {v}.try_inv() {{ Some(x) => x, None => return Err(Error::Query) }};\n'
    '    out.extend_from_slice(&inv.0.to_le_bytes());\n' for v in ('circle_x','circle_y','line_x','line_y','z'))+'    Ok(())')
s = splice(s, '    let mut f: Vec<G> = (0..64)', '    let mut query = alloc::vec!', '''    let mut f = Vec::with_capacity(64);
    for j in 0..64 { f.push(field_g(final_msg, j)); }
    let mut relation = Vec::with_capacity(64);
    for j in 0..64 {
        let mut acc = G::ZERO;
        for k in 0..8 {
            acc = acc.add(weights.dual_raw_g(k, j, &p.alpha).mul_f(kp[k]));
        }
        relation.push(acc);
    }
''')
s = splice(s, '    let mut u: Vec<G> = (0..64)', '    let half = M31', '''    let mut u = Vec::with_capacity(64);
    for j in 0..64 { u.push(relation[j].add_f(lambda.mul(query[j]))); }
''')
s = splice(s, '        f = (0..n)', '    }\n    buf[OFF_CERTIFICATE', ''.join(f'''        let mut next = Vec::with_capacity(n);
        for m in 0..n {{
            next.push({v}[2 * m].add({v}[2 * m + 1].sub({v}[2 * m]).mul_f(r)));
        }}
        {v} = next;
''' for v in 'fu'))
p.write_text(s)


s = prover.read_text()
s = s.replace('use aspis_core::digest::LegacyHashFn;', '''#[derive(Clone, Copy)]
struct Host;
impl Digest32 for Host {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { aspis_prover::host_hashv(parts) }
}''').replace('use aspis_core::{Digest32, HashFn};', 'use aspis_core::Digest32;')
s = s.replace('    raw_hash: HashFn,\n', '').replace(', raw_hash,', ',').replace('variant, raw_hash)', 'variant)')
s = s.replace('let hash = LegacyHashFn(raw_hash);', 'let hash = Host;')
s = s.replace('(raw_hash as usize) == (aspis_prover::HOST_HASH as usize)', 'true')
s = s.replace('raw_hash(&[', 'hash.digest(&[').replace('apply_hiding_noise_24(&mut noised, &', 'apply_hiding_noise_24(&mut noised, hash, &')
s = s.replace('    for attempt in 0..MAX_ATTEMPTS {', '''    let mut result = Err(Error::AttemptsExhausted);
    for attempt in 0..MAX_ATTEMPTS {''')
s = s.replace('=> return Ok((proof, ranks, attempt)),', '=> { result = Ok((proof, ranks, attempt)); break; }')
s = s.replace('Err(e) => return Err(e),', 'Err(e) => { result = Err(e); break; }').replace('\n    Err(Error::AttemptsExhausted)\n', '\n    result\n')
s = s.replace('try_sample_f_uniform(&block1).ok_or(Error::Semantic)',
              'match try_sample_f_uniform(&block1) { Some(x) => Ok(x), None => Err(Error::Semantic) }')
s = splice(s, '    for row in 0..1024 {\n        out[row] = sample_f', '    Ok(out)', '''    let mut row = 0;
    while row < 1024 {
        match sample_f_uniform_row(hash, &seed, row as u32) {
            Ok(x) => out[row] = x,
            Err(_) => break,
        }
        row += 1;
    }
    if row != 1024 { return Err(Error::Semantic); }
''')

# Preserve the ascending, single-worker traversal of blocks and subtrees.
s = s.replace('{parallel_work, DisjointMutPtr, M31x4}', 'M31x4')
s = s.replace('    let top_ptr = DisjointMutPtr(top_leaves.as_mut_ptr());\n', '')
for index, bound in [('blk', 'num_blocks'), ('blk', 'num_blocks'), ('sid', 'TOP_LEAVES')]:
    a = s.index('    let alloc_err = ')
    b = s.index('\n', s.index('        };', s.index('let mut dom = match', a)))
    c = s.index('        const CHUNK:', b)
    d = s.index('\n', s.index('            for ' + index + ' in ', c))
    e = s.index('\n            }\n        }\n    });', d)
    f = s.index('    PrunedArityTree::from_top_leaves', e)
    s = (s[:a] + '    let mut dom = BlockDomainF5::new(n)?;' + indent(dedent(s[b:c]), '    ') +
         f'    for {index} in 0..{bound} {{' + indent(dedent(s[d:e]), '        ') + '\n    }\n' + s[f:])
s = s.replace('unsafe { top_ptr.write_at(sid, root); }', 'top_leaves[sid] = root;')
s = s.replace('PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha).ok_or(Error::Allocation)',
              'match PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha) { Some(t) => Ok(t), None => Err(Error::Allocation) }')
s = splice(s, '        let mut ev_vec', '        let lvl_tmp', '''        let lvl_even = [
''' + ''.join(f'            filled(len >> {i}, 0u32).map_err(|_| Error::Allocation)?,\n' for i in range(1, 9)) + '        ];\n')

# Seven alternating transform levels. The last result goes to buf_a.
a = s.index('        let mut src: &mut')
b = s.index('            let num_groups', a)
c = s.index('            core::mem::swap', b)
d = s.index('\n    }', c)
s = s[:a] + '''        fn stage(n: usize, depth: usize, tw: &[u32],
                 src: &[crate::speed_kernels::M31x4], dst: &mut [crate::speed_kernels::M31x4]) {
''' + s[b:c].replace('            let tw = &self.lvl_even[depth];\n', '') + '        }\n' + ''.join(
    f'        stage(n, {k}, &self.lvl_even[{k}], ' + ('buf_a, buf_b' if k % 2 else 'buf_b, buf_a') + ');\n'
    for k in range(6, -1, -1)) + s[d:]

# A missing or invalid recomputed subtree invalidates the opening after all
# recomputations, as with the original vector of optional slots.
s = splice(s, '        if indices.is_empty()', '        let mut out = Vec::new();', '''        if indices.is_empty() { return None; }
        let mut sub_ids = Vec::new();
        let mut valid = true;
        for i in 0..indices.len() {
            if i > 0 && indices[i-1] >= indices[i] { valid = false; break; }
            sub_ids.push(indices[i] >> SUBTREE_BITS);
        }
        if !valid || indices[indices.len()-1] as usize >= FIBRE_COUNT { return None; }
        sub_ids.dedup();
        let count = sub_ids.len();
        let mut locals = Vec::with_capacity(count);
        for idx in 0..count {
            let sid = sub_ids[idx];
            if let Ok(leaves) = build_subtree_leaves(sid) {
                let local = LocalSubtree::new(hash, sid, leaves, fast_sha);
                if local.root == self.levels[0][sid as usize] { locals.push(local); }
            }
        }
        if locals.len() != count { return None; }
''')
s = s.replace('        let mut row = indices.to_vec();', '''        let mut row = indices.to_vec();
        let mut found = true;''')
s = s.replace('while i < row.len() {', 'while found && i < row.len() {')
s = s.replace('if row.get(i) == Some(&child)', 'if i < row.len() && row[i] == child')
s = splice(s, '                        let pos = locals.binary_search', '                    } else {', '''                        let mut pos = 0;
                        while pos < count && locals[pos].subtree_id != sid { pos += 1; }
                        if pos == count { found = false; break; }
                        out.extend_from_slice(&locals[pos].levels[depth][local_idx]);
''')
s = s.replace('        Some(out)\n    }\n}', '        if found { Some(out) } else { None }\n    }\n}')
s = splice(s, '    let mut out: Vec<u32> = queries', '    out.sort_unstable()', '''    let mut out = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES { out.push(if folded { queries[i] / 4 } else { queries[i] }); }
''')

s = s.replace('for d in (0..=deg).rev() {', 'for r in 0..deg+1 {\n                let d = deg-r;')
s = s.replace('for j in (0..27).rev() {', 'for r in 0..27 {\n        let j = 26-r;')
s = s.replace('for j in (0..28).rev() {', 'for t in 0..28 {\n                let j = 27-t;')
s = s.replace("struct ColumnsRef<'a>", 'struct ColumnsRef').replace("ColumnsRef<'_>", 'ColumnsRef')
s = s.replace("impl<'a> ColumnsRef<'a>", 'impl ColumnsRef')
s = s.replace("&'a [[M31; 1024]; 27]", "Box<[[M31; 1024]; 27]>").replace("&'a [F; 1024]", "Box<[F; 1024]>")
for k, v in [('base','base_rows'),('h1','h1_rows'),('h2','h2_rows'),('d','d_rows')]:
    s = s.replace(f'{k}: &{v},', f'{k}: {v},').replace(f'    drop({v});\n','')
s = s.replace('    let term_check =', '    drop(columns_ref);\n    let term_check =')
s = s.replace('let fold_one = |table: &[F], size: usize, ch: F| -> Vec<F> {',
              'fn fold_one(table: &[F], size: usize, ch: F) -> Vec<F> {\n            let half = size / 2;')
s = splice(s, '            let src = self.absorbed', '        };\n        self.plain', '''            Some(match &self.absorbed {
                Some(src) => fold_one(src, self.size, abs_r),
                None => fold_one(&self.plain, self.size, abs_r),
            })
''')
s = s.replace('for &w in &weights {', 'for j in 0..weights.len() {\n            let w = weights[j];')
s = splice(s, '    core::array::from_fn(|lane| {', '\n}', '''    let mut out = [F::ZERO; COLS];
    for lane in 0..COLS {
        let mut sum = F::ZERO;
        for p in 0..weights.len() {
            let row = (p << trailing) | suffix;
            let v = if lane < 27 { weights[p].mul_m31(columns.base[lane][row]) }
                    else { weights[p].mul(columns.get(lane, row)) };
            sum = sum.add(v);
        }
        out[lane] = sum;
    }
    out''')
s = s.replace('    core::array::from_fn(|k| carried_claims_f5(columns, &pts[k]))',
              '    [' + ', '.join(f'carried_claims_f5(columns, &pts[{i}])' for i in range(3)) + ']')


# Specialise the sumcheck callback to the payment and the selected D entries.
a = s.index('    let mask_at =')
b = s.index('    let (alpha, final_val)', a)
mask = s[a:b].replace('    let mask_at = |x: &[F; 10]|', 'fn mask_at(d_coeffs: &[F; 1024], x: &[F; 10])').replace('    };', '}')
s = s[:a] + s[b:]
s = splice(s, '        &mut |claims, x|', '    )?;', '        public, &wide, &d_coeffs,\n')
s = s.replace('mask_at(&alpha)', 'mask_at(&d_coeffs, &alpha)')
s = s.replace('fn prove_sumcheck_f5<H, C>(', mask + 'fn prove_sumcheck_f5<H: Digest32>(')
s = splice(s, '    compose: &mut C,', '    let mut tables', '''    public: &PairForestTerminalStatement24,
    wide: &[F; 17],
    d_coeffs: &[F; 1024],
) -> Result<([F; 10], F), Error> {
''')
s = s.replace('    for round in 0..10u32 {', '''    let mut failure = None;
    for round in 0..10u32 {''')
s = splice(s, '            let absorbed_slice:', '            let mut sum = F::ZERO;', '''            if distinct_absorbed {
                match &tables.absorbed {
                    Some(src) => line_values_into_f5(src, tables.size, sample, flip_here, &mut line_absorbed),
                    None => line_values_into_f5(&tables.plain, tables.size, sample, flip_here, &mut line_absorbed),
                }
            }
''')
s = s.replace('gather_lane_claims_f5(absorbed_slice, half, assignment ^ flips),', '''if distinct_absorbed { gather_lane_claims_f5(&line_absorbed, half, assignment ^ flips) }
                    else { gather_lane_claims_f5(&line_plain, half, assignment ^ flips) },''')
s = s.replace('sum = sum.add(compose(&claims, &point)?);', '''match terminal_f5w24(public, &claims, &point, wide) {
                    Ok(term) => sum = sum.add(mask_at(d_coeffs, &point).add(wide[11].mul(term))),
                    Err(_) => { failure = Some(Error::Semantic); break; }
                }''')
s = s.replace('            values[sample as usize] = sum;', '''            if failure.is_some() { break; }
            values[sample as usize] = sum;''')
s = s.replace('        let poly = interpolate_28_f', '        if failure.is_some() { break; }\n        let poly = interpolate_28_f')
s = s.replace('            return Err(Error::Semantic);\n        }\n        let mut payload', '            failure = Some(Error::Semantic); break;\n        }\n        let mut payload')
s = s.replace('for c in &poly[2..] {', 'for k in 2..28 {\n            let c = poly[k];')
s = s.replace('let framed = encode_record_f5(row, &payload)?;', '''let framed = match encode_record_f5(row, &payload) {
            Ok(f) => f, Err(e) => { failure = Some(e); break; }
        };''')
s = s.replace('    Ok((point, running))', '    if let Some(e) = failure { return Err(e); }\n    Ok((point, running))')
s = s.replace('    let eval_f_col = |coeff: &[F; 1024]|', '    fn eval_f_col(basis: &[M31; 256], pt: Point<M31>, coeff: &[F; 1024])')
s = s.replace(' = eval_f_col(', ' = eval_f_col(&basis, pt, ')
s = s.replace('for (j, &b) in basis.iter().enumerate() {','for j in 0..256 {\n            let b = basis[j];')
s = s.replace('for (col_idx, coeff) in base_coeffs.iter().enumerate() {','for col_idx in 0..27 {\n        let coeff = &base_coeffs[col_idx];')

# Compute the public evaluations in lane order with owned accumulators.
a = s.index('    let extras:')
b = s.index('    debug_assert_eq!(mask_at', a)
extras = s[a:b].replace('let extras: [F; COLS] = core::array::from_fn(|l| {', 'let mut extras = [F::ZERO; COLS];\n    for l in 0..COLS {')
extras = extras.replace('        sum\n    });', '        extras[l] = sum;\n    }')
s = s[:a] + extras + s[b:]
a = s.index('    let eval_at_ood =')
b = s.index('    let ep0 =', a)
ood = s[a:b].replace('    let eval_at_ood = |pt: QuinticCirclePoint|', '''fn eval_at_ood(base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024], pt: QuinticCirclePoint)''')
ood = ood.replace('core::array::from_fn(|l| {', 'let mut out = [F::ZERO; COLS];\n        for l in 0..COLS {')
ood = ood.replace('            p0.add(pt.y.mul(p1))\n        })\n    };', '            out[l] = p0.add(pt.y.mul(p1));\n        }\n        out\n}')
s = s[:a] + s[b:] + '\n' + ood
s = s.replace(' = eval_at_ood(', ' = eval_at_ood(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, ')
# Select a field element by value instead of borrowing an array across a loop.
s = splice(s, 'let coeff: &[F; 1024] = if l == 27', 'for i in 0..10', '')
s = splice(s, 'let col: &[F; 1024] = if l == 27', 'for k in 0..512', '')
for expr in ['coeff[k]', 'col[2 * k]', 'col[2 * k + 1]']:
    k = expr.split('[')[1][:-1]
    s = s.replace('mul(coeff[k])' if k == 'k' else expr + '.mul(basis[k])',
                  ('mul(' if k == 'k' else '(') +
                  f'if l == 27 {{ h1_coeffs[{k}] }} else if l == 28 {{ h2_coeffs[{k}] }} else {{ d_coeffs[{k}] }}' +
                  (')' if k == 'k' else ').mul(basis[k])'))
s = splice(s, '    for c_row in &claims', '    let rec27', '''    for i in 0..3 {
        for j in 0..COLS { payload25.extend_from_slice(&claims[i][j].to_le_bytes()); }
    }
    for j in 0..COLS { payload25.extend_from_slice(&extras[j].to_le_bytes()); }
''')
s = s.replace('sample_ood_f_simul(state, &rec27, hash).ok_or(Error::Rejected)?;', '''match sample_ood_f_simul(state, &rec27, hash) {
        Some(x) => x, None => return Err(Error::Rejected)
    };''')
s = splice(s, '    for row in 5..16u8', '    let mask_sum', '''    fn empty_rows<H: Digest32>(hash: H, state: &mut [u8; 32],
        sem_bytes: &mut Vec<u8>, wide: &mut [F; 17]) -> Result<(), Error> {
        let mut row = 5;
        while row < 16 {
            match absorb_sample(row, &[], state, sem_bytes) {
                Ok(v) => wide[(row - 5) as usize] = v,
                Err(_) => break,
            }
            row += 1;
        }
        if row != 16 { return Err(Error::Semantic); }

        Ok(())
    }
    empty_rows(hash, &mut state, &mut sem_bytes, &mut wide)?;
''')
s = splice(s, '    for &query in &queries {', '        let (c1_leaf', '''    let mut qi = 0;
    while qi < QUERIES {
        let u = match FibreIndex::new(queries[qi] as usize) { Ok(u) => u, Err(_) => break };
''')
s = s.replace('    }\n\n    let c_indices =', '        qi += 1;\n    }\n    if qi != QUERIES { return Err(Error::Query); }\n\n    let c_indices =')
s = re.sub(r'let (mp_\w+) = (\w+_tree)\n',r'let \1 = match \2\n',s)
s = s.replace('        .ok_or(Error::Merkle)?;', '        { Some(mp) => mp, None => return Err(Error::Merkle) };')
s = splice(s, '    for (mp, cap) in [', '    debug_assert_eq!(prefix.len()', '''    fn append_slot(prefix: &mut Vec<u8>, mp: Vec<u8>, cap: usize) -> Result<(), Error> {
        let slot_bytes = cap * 32;
        if mp.len() > slot_bytes { return Err(Error::Merkle); }
        prefix.extend_from_slice(&mp);
        prefix.resize(prefix.len() + (slot_bytes - mp.len()), 0u8);
        Ok(())
    }
    append_slot(&mut prefix, mp_c1, SLOT_NODES[0])?;
    append_slot(&mut prefix, mp_c2, SLOT_NODES[1])?;
    append_slot(&mut prefix, mp_f, SLOT_NODES[2])?;
''')
# Give each transcript call its own borrow of the state.
s = s.replace('absorb_sample(', 'absorb_sample(hash, ')
s = s.replace('let absorb_sample = |row:', 'fn absorb_sample<H: Digest32>(hash: H, row:').replace(
    'buf: &mut Vec<u8>| -> Result<F, Error>', 'buf: &mut Vec<u8>) -> Result<F, Error>')
s = s.replace('fixture_secret(b"', 'fixture_secret(hash, seed, &public_bytes, b"')
s = s.replace('let fixture_secret = |dom: &[u8]|', 'fn fixture_secret<H: Digest32>(hash: H, seed: &[u8], public_bytes: &[u8], dom: &[u8])')
s = s.replace('dom, seed, &public_bytes,', 'dom, seed, public_bytes,')
for i in (1, 2):
    s = splice(s, f'        let mut out = Box::new([F::ZERO; 1024]);\n        for r in 0..1024 {{\n            out[r] = h{i}_active',
               '\n    };', f'        add_padding(&h{i}_active, &h{i}_pad_rows)')
s += '''
fn add_padding(active: &[F; 1024], padding: &[F; 1024]) -> Box<[F; 1024]> {
    let mut out = Box::new([F::ZERO; 1024]);
    for r in 0..1024 { out[r] = active[r].add(padding[r]); }
    out
}
'''

# No digest of borrowed slices survives into the fixed point of another loop.
def lift_loop(s, first, after, signature, result, call):
    i = s.index(first, s.index('fn prove_f5w24_attempt'))
    j = s.index(after, i)
    return s[:i] + '    ' + call + '\n' + s[j:] + '\nfn ' + signature + ' {\n' + s[i:j] + '    ' + result + '\n}\n'


coeffs = '''base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024]'''
args = '&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs'
s = lift_loop(s, '    let mut alpha_pows', '    let rec27',
              f'claim_payload({coeffs}, alpha: &[F; 10], claims: &[[F; COLS]; 3]) -> Vec<u8>',
              'payload25', f'let payload25 = claim_payload({args}, &alpha, &claims);')
s = lift_loop(s, '    let mut q = vec!', '    let w = PointWeights',
              f'combine({coeffs}, gp: &[G; COLS]) -> Vec<G>', 'q', f'let q = combine({args}, &gp);')
s = lift_loop(s, '    let mut inactive = G::ZERO;', '    debug_assert_eq!(inactive',
              'inactive_sum_g(w: &PointWeightsF5W24, q: &[G]) -> G', 'inactive',
              'let inactive = inactive_sum_g(&w, &q);')
s = lift_loop(s, '    let mut qi = 0;', '    let c_indices',
              f'''append_openings<H: Digest32>(hash: H, prefix: &mut Vec<u8>, queries: &[u32; QUERIES],
    {coeffs}, q1: &[G], c1_salt_seed: &[u8; 32],
    c2_salt_seed: &[u8; 32], folded_salt_seed: &[u8; 32]) -> Result<(), Error>''', 'Ok(())',
              f'''append_openings(hash, &mut prefix, &queries, {args},
        &q1, &c1_salt_seed, &c2_salt_seed, &folded_salt_seed)?;''')
s = s.replace('let flip_here = round == 6 || round == 7;',
              'let flip_here = match round { 6 | 7 => true, _ => false };')

# Split the attempt at commitment boundaries. Charon otherwise duplicates
# the cleanup paths through every fallible call in the same MIR body.
def stage(s, first, name, params):
    a = s.index(first, s.index('fn prove_f5w24_attempt'))
    sig = ',\n    '.join(key + ': ' + ty for key, ty in params)
    call = ', '.join(key.removeprefix('mut ') for key, _ in params)
    return s[:a] + f'''    {name}({call})
}}

fn {name}<H: Digest32 + Sync>(
    {sig},
) -> Result<(Vec<u8>, [usize; 4]), Error> {{
''' + s[a:]


common = [('public', '&PairForestTerminalStatement24'), ('hash', 'H'), ('fast_sha', 'bool'),
          ('shared1024', '&SharedLoPoints'), ('shared256', '&SharedLoPoints')]
salts = [(v + '_salt_seed', '[u8; 32]') for v in ('c1', 'c2', 'folded')]
base = 'Box<[[M31; 1024]; 27]>'
field = 'Box<[F; 1024]>'
first = [('c1_tree', 'PrunedArityTree'), ('base_coeffs', base), ('d_coeffs', field)]
second = [('c2_tree', 'PrunedArityTree'), ('h1_coeffs', field), ('h2_coeffs', field)]
s = stage(s, '    let c1_root = c1_tree.root();', 'commit_helpers', common + salts + first + [
    ('public_bytes', 'Vec<u8>'), ('noised', 'Box<Trace24>'), ('base_rows', base),
    ('d_rows', field), ('h1_pad_rows', field), ('h2_pad_rows', field)])
s = stage(s, '    let ep0 = eval_at_ood', 'prove_opening', common + salts + first + second + [
    ('sem_bytes', 'Vec<u8>'), ('state3', '[u8; 32]'), ('alpha', '[F; 10]'),
    *[(f'z{i}', 'QuinticCirclePoint') for i in range(3)]])
s = stage(s, '    let c_indices = distinct_sorted', 'append_paths', common + salts + first + second + [
    ('folded_tree', 'PrunedArityTree'), ('q1', 'Vec<G>'), ('queries', '[u32; QUERIES]'),
    ('ranks', '[usize; 4]'), ('mut prefix', 'Vec<u8>')])
prover.write_text(shifts(s))
