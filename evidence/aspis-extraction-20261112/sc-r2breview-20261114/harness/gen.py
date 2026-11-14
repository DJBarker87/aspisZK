# Generates the appendix test modules; old function text is taken verbatim from commit 2c4e41d232e.
import subprocess,re,sys
R='/Users/dominic/ZK'
def old(path):
    return subprocess.check_output(['git','-C',R,'show','2c4e41d232e:'+path]).decode()
def extract(src,name,which=0):
    idx=[m.start() for m in re.finditer(r'fn '+re.escape(name)+r'\b',src)][which]
    j=src.index('{',src.index(')',idx) if False else idx)
    # find the opening brace of the body: first '{' after the signature end ('->' type then ' {' at line end)
    # signature may contain '{' only inside const generic / struct-literal types: none in the targets.
    depth=0;k=j
    while True:
        c=src[k]
        if c=='{':depth+=1
        elif c=='}':
            depth-=1
            if depth==0:break
        k+=1
    return src[idx:k+1]
PRE='''
    extern crate std;
    fn run<T>(f: impl FnOnce() -> T) -> Result<T, std::string::String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|e| {
            if let Some(s) = e.downcast_ref::<std::string::String>() { s.clone() } else if let Some(s) = e.downcast_ref::<&str>() { std::string::String::from(*s) } else { std::string::String::from("?") }
        })
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn limb(s: &mut u64) -> u32 { match next(s) % 24 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } }
    fn bytes(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut o = std::vec::Vec::new();
        while o.len() < n { let z = next(s) % 3 == 0; for _ in 0..4 { let v = if z { 0 } else { limb(s) }; o.extend_from_slice(&v.to_le_bytes()); } }
        o.truncate(n); o
    }
'''
out={}
# ---- candidate.rs
c=old('crates/aspis-r1-cost-probe/src/candidate.rs')
out['candidate.rs']='''
#[cfg(test)]
mod r2b_review_extra {
    use super::*;'''+PRE+'''
    '''+extract(c,'parse_shape').replace('fn parse_shape','fn old_parse_shape')+'''
    '''+extract(c,'wide_view').replace('fn wide_view','fn old_wide_view')+'''
    #[test]
    fn parse_shape_and_wide_view_same() {
        let mut s = 41u64;
        let mut base = std::vec![0u8; compact::PROOF_BYTES];
        base[..8].copy_from_slice(compact::MAGIC);
        base[8] = Variant::S2.tag();
        let mut ok = 0;
        // every single-byte change in the first 20 bytes, every length class, both polarities
        for pos in 0..20 { for v in [0u8, 1, 2, 0x80, 0xff] {
            let mut p = base.clone(); p[pos] = v;
            let r = parse_shape(&p); if r.is_ok() { ok += 1; }
            assert_eq!(r, old_parse_shape(&p), "{pos} {v}");
        } }
        assert!(ok > 0);
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, compact::PROOF_BYTES - 1, compact::PROOF_BYTES + 1] {
            let p = base.get(..len.min(base.len())).map(|x| x.to_vec()).unwrap_or_default();
            let mut q = p.clone(); while q.len() < len { q.push(0); }
            assert_eq!(run(|| parse_shape(&q)), run(|| old_parse_shape(&q)), "len {len}");
        }
        for k in 0..4000 {
            let mut p = bytes(&mut s, compact::PROOF_BYTES);
            p[..8].copy_from_slice(compact::MAGIC); p[8] = Variant::S2.tag();
            if k % 2 == 0 { for x in &mut p[9..16] { *x = 0; } }
            if k % 5 == 0 { p[9 + (k % 7)] = 0; }
            assert_eq!(parse_shape(&p), old_parse_shape(&p));
        }
        // wide_view: full-length proofs with canonical / noncanonical inactive field, and every short length class
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 6 { 0 => compact::PROOF_BYTES, 1 => compact::OFF_INACTIVE, 2 => compact::OFF_ROUND0, 3 => compact::OFF_FOLDED_ROOT, 4 => compact::OFF_OPENINGS - 1, _ => compact::OFF_OPENINGS + 5 };
            let mut p = bytes(&mut s, n);
            if k % 2 == 0 && n >= compact::OFF_ROUND0 { for x in p[compact::OFF_INACTIVE + 3..compact::OFF_ROUND0].iter_mut().step_by(4) { *x &= 0x3f; } }
            let a = run(|| wide_view(&p, &[], &[]).map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.copied(), v.round1.to_vec(), v.final_message.to_vec(), v.query_bytes.len())));
            let b = run(|| old_wide_view(&p, &[], &[]).map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.copied(), v.round1.to_vec(), v.final_message.to_vec(), v.query_bytes.len())));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
}
'''
# ---- one_tx.rs
o=old('crates/aspis-r1-cost-probe/src/one_tx.rs')
out['one_tx.rs']='''
#[cfg(test)]
mod r2b_review_extra {
    use super::*;
    use sha2::{Digest, Sha256};'''+PRE+'''
    #[derive(Clone, Copy)]
    struct Sha;
    impl Digest32 for Sha { fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { let mut d = Sha256::new(); for p in parts { d.update(p); } d.finalize().into() } }
    '''+extract(o,'relation_view').replace('fn relation_view','fn old_relation_view')+'''
    '''+extract(o,'final_rounds').replace('fn final_rounds','fn old_final_rounds')+'''
    '''+extract(o,'parse_packed_shape').replace('fn parse_packed_shape','fn old_parse_packed_shape')+'''
    #[test]
    fn relation_view_same() {
        let mut s = 43u64;
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 6 { 0 => compact::OFF_OPENINGS, 1 => compact::OFF_INACTIVE, 2 => compact::OFF_ROUND0, 3 => compact::OFF_ROUND1, 4 => compact::OFF_OPENINGS - 1, _ => compact::OFF_OPENINGS + 9 };
            let mut p = bytes(&mut s, n);
            if k % 2 == 0 && n >= compact::OFF_ROUND0 { for x in p[compact::OFF_INACTIVE + 3..compact::OFF_ROUND0].iter_mut().step_by(4) { *x &= 0x3f; } }
            let f = |r: Result<View<'_>, Error>| r.map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.is_none(), v.round1.to_vec(), v.final_message.to_vec(), v.semantic.len(), v.y1.len()));
            let a = run(|| f(relation_view(&p)));
            let b = run(|| f(old_relation_view(&p)));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
    #[test]
    fn final_rounds_same() {
        let mut s = 47u64;
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 5 { 0 => 384, 1 => 383, 2 => 64, 3 => 0, _ => 385 };
            let mut cert = bytes(&mut s, n);
            if k % 2 == 0 { for x in cert.iter_mut().skip(3).step_by(4) { *x &= 0x3f; } }
            if k % 7 == 0 && n == 384 { let which = (next(&mut s) % 12) as usize; for x in &mut cert[32 * which + 16..32 * which + 32] { *x = 0; } }
            let start = E::from_le_bytes(&{ let mut b = bytes(&mut s, 32); for x in b.iter_mut().skip(3).step_by(4) { *x &= 0x3f; } b }).unwrap_or(E::ZERO);
            let mut t1 = Transcript::new(Sha, [7u8; 32], Variant::S2);
            let mut t2 = Transcript::new(Sha, [7u8; 32], Variant::S2);
            let a = run(|| final_rounds(&mut t1, &cert, start));
            let b = run(|| old_final_rounds(&mut t2, &cert, start));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
            // the transcript must be in the same state afterwards (a rejected round must not have absorbed more)
            if a.is_ok() { assert_eq!(t1.scalar_k(1, b"probe"), t2.scalar_k(1, b"probe")); }
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
    #[test]
    fn parse_packed_shape_same() {
        let mut s = 53u64;
        let mut base = std::vec![0u8; format::PROOF_BYTES];
        base[..8].copy_from_slice(format::MAGIC);
        base[8] = Variant::S2.tag();
        for pos in 0..20 { for v in [0u8, 1, 0xff] { let mut p = base.clone(); p[pos] = v; assert_eq!(parse_packed_shape(&p), old_parse_packed_shape(&p)); } }
        for len in [0usize, 1, 8, 9, 15, 16, format::PROOF_BYTES - 1, format::PROOF_BYTES + 1] {
            let q = std::vec![0u8; len];
            assert_eq!(run(|| parse_packed_shape(&q)), run(|| old_parse_packed_shape(&q)), "len {len}");
        }
        for _ in 0..2000 { let mut p = base.clone(); let i = 9 + (next(&mut s) % 7) as usize; p[i] = (next(&mut s) % 3) as u8; assert_eq!(parse_packed_shape(&p), old_parse_packed_shape(&p)); }
    }
}
'''
# ---- weights.rs
w=old('crates/aspis-r1-cost-probe/src/weights.rs')
out['weights.rs']='''
#[cfg(test)]
mod r2b_review_extra {
    use super::*;'''+PRE+'''
    fn old_scalar_factor(f:&[K;4],p:&[E;4])->E {
        (0..4).fold(E::ZERO,|v,s|v.add(p[PERM[s]].mul_qm31(f[s]))).mul_m31(QUARTER)
    }
    '''+extract(w,'factored_s2_libra_weights').replace('fn factored_s2_libra_weights','fn old_factored_s2_libra_weights').replace('#[inline(never)]','')+'''
    fn kq(s: &mut u64) -> K { let mut b = [0u8; 16]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(s).min(0x7fff_fffe).to_le_bytes()); } K::from_le_bytes(&b).unwrap() }
    fn eq(s: &mut u64) -> E { let mut b = [0u8; 32]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(s).min(0x7fff_fffe).to_le_bytes()); } E::from_le_bytes(&b).unwrap() }
    #[test]
    fn scalar_factor_and_libra_same() {
        let mut s = 59u64;
        for _ in 0..4000 {
            let f = [kq(&mut s), kq(&mut s), kq(&mut s), kq(&mut s)];
            let p = [eq(&mut s), eq(&mut s), eq(&mut s), eq(&mut s)];
            assert_eq!(Weights::scalar_factor(&f, &p), old_scalar_factor(&f, &p));
            let p1 = [eq(&mut s), eq(&mut s), eq(&mut s), eq(&mut s)];
            let extra = [kq(&mut s), kq(&mut s)];
            assert_eq!(factored_s2_libra_weights(&p, &p1, extra), old_factored_s2_libra_weights(&p, &p1, extra));
        }
    }
}
'''
# ---- state_only_poseidon.rs (expression-level)
out['state_only_poseidon.rs']='''
#[cfg(test)]
mod r2b_review_extra {
    use super::*;'''+PRE+'''
    #[test]
    fn full_low_internal_low_same() {
        let mut s = 61u64;
        for _ in 0..5000 {
            let mut local = [QM31::ZERO; STATE_ONLY_POSEIDON_BLOCK_ROWS];
            for x in local.iter_mut() { let mut b = [0u8; 16]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(&mut s).min(0x7fff_fffe).to_le_bytes()); } *x = QM31::from_le_bytes(&b).unwrap(); }
            let full_old = [1usize, 9, 10].into_iter().fold(QM31::ZERO, |sum, row| sum.add(local[row]));
            let internal_old = (2usize..=8).fold(QM31::ZERO, |sum, row| sum.add(local[row]));
            let full_new = QM31::ZERO.add(local[1]).add(local[9]).add(local[10]);
            let internal_new = QM31::ZERO.add(local[2]).add(local[3]).add(local[4]).add(local[5]).add(local[6]).add(local[7]).add(local[8]);
            assert_eq!(full_old, full_new);
            assert_eq!(internal_old, internal_new);
        }
    }
}
'''
# ---- r1_wire.rs decode_k (validated-decode)
r=old('crates/aspis-r1-cost-probe/src/r1_wire.rs')
# the second decode_k (validated-decode)
dk=extract(r,'decode_k',1)
out['r1_wire.rs']='''
#[cfg(all(test, feature = "validated-decode"))]
mod r2b_review_extra {
    use super::*;'''+PRE+'''
    impl<'a> ValidatedRecord<'a> {
        '''+dk.replace('fn decode_k','fn old_decode_k')+'''
    }
    #[test]
    fn decode_k_same() {
        let mut s = 67u64;
        for k in 0..6000 {
            let row = [13u8, 14, 15, 20, 29, 0][k % 6];
            let len = 32 * (next(&mut s) % 6) as usize;
            let framed = { let mut f = std::vec![0u8; 5]; f.extend(bytes(&mut s, len)); f };
            let rec = ValidatedRecord { row, framed: &framed };
            let offs = [0usize, 1, 2, 3, 5, usize::MAX, usize::MAX / 32, usize::MAX / 32 + 1, usize::MAX / 32 - 1, (usize::MAX >> 5) + 2, 1 << 59, 1 << 58];
            for off in offs {
                assert_eq!(run(|| rec.decode_k::<1>(off)), run(|| rec.old_decode_k::<1>(off)), "n1 {row} {len} {off}");
                assert_eq!(run(|| rec.decode_k::<2>(off)), run(|| rec.old_decode_k::<2>(off)), "n2 {row} {len} {off}");
                assert_eq!(run(|| rec.decode_k::<4>(off)), run(|| rec.old_decode_k::<4>(off)), "n4 {row} {len} {off}");
            }
        }
    }
}
'''
# ---- program crate: r1_pool_adapter.rs
a=old('programs/r1-cost-probe/src/r1_pool_adapter.rs')
dl=extract(a,'decode_lane_from_pool_release')
out['r1_pool_adapter.rs']='''
#[cfg(test)]
mod r2b_review_extra {
    use super::*;'''+PRE+'''
    '''+dl.replace('fn decode_lane_from_pool_release','fn old_decode_lane_from_pool_release')+'''
    #[test]
    fn decode_lane_header_same() {
        // a header-only reading: both functions on buffers of the account length whose header bytes are flipped one at a time
        let mut s = 71u64;
        let n = POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES;
        let mut base = std::vec![0u8; n];
        base[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_LANE_MAGIC);
        base[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
        base[6] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
        base[7] = POOL_V1_PAIR_TREE_DEPTH as u8;
        base[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
        base[40] = 1;
        let mut cases = 0;
        for pos in 0..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 8 { for v in [0u8, 1, 0x7f, 0xff] {
            let mut p = base.clone(); p[pos] = v;
            let a = run(|| decode_lane_from_pool_release(&p).map(|_| ()));
            let b = run(|| old_decode_lane_from_pool_release(&p).map(|_| ()));
            assert_eq!(a, b, "{pos} {v}"); cases += 1;
        } }
        for len in [0usize, 1, n - 1, n + 1, POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES, 73, 74] {
            let p = std::vec![0u8; len];
            assert_eq!(run(|| decode_lane_from_pool_release(&p).map(|_| ())), run(|| old_decode_lane_from_pool_release(&p).map(|_| ())));
        }
        for _ in 0..300 { let mut p = base.clone(); let i = 73 + (next(&mut s) as usize % (POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES - 73)); p[i] = 1;
            assert_eq!(run(|| decode_lane_from_pool_release(&p).map(|_| ())), run(|| old_decode_lane_from_pool_release(&p).map(|_| ()))); }
        assert!(cases > 100);
    }
    #[test]
    fn is_close_checkpoint_exhaustive() {
        fn old(data: &[u8]) -> bool {
            data.len() >= 3 && data[0] == crate::pool_route::CLOSE_CHECKPOINT_TAG && data[1] as usize == data.len() - 2 && (1..=32).contains(&data[1])
        }
        let mut t = 0u64;
        for b0 in 0..=255u8 { for b1 in 0..=255u8 { for tail in 0..40usize {
            let mut d = std::vec![b0, b1]; d.resize(2 + tail, 9);
            assert_eq!(crate::pool_route::is_close_checkpoint(&d), old(&d)); t += 1;
        } } }
        for d in [&[][..], &[7][..], &[7, 0][..], &[7, 1][..]] { assert_eq!(crate::pool_route::is_close_checkpoint(d), old(d)); }
        assert!(t > 2_000_000);
        // admitted()
        for b0 in 0..=255u8 { for b1 in 0..=255u8 { let d = [b0, b1]; let _ = crate::pool_route::admitted(&d); } }
    }
}
'''
for k,v in out.items(): open('append_'+k,'w').write(v)
print(list(out))
