//! r2h differential harness. Old = aspis-next 2fb55442b62 (aspis-core), new = cf9838a697c.
//! scan: bodies copied from the two commits' r0_transcript.rs (QueryScan is private).
use std::panic::{catch_unwind, AssertUnwindSafe};

const QUERY_COUNT: usize = 22;
const QUERY_BOUND: u32 = 1 << 18;
const QUERY_MAX_DRAWS: usize = 64;

fn block_rank(block: &[u8; 32]) -> [u32; 8] {
    core::array::from_fn(|i| { let j = 4 * i; u32::from_le_bytes([block[j], block[j+1], block[j+2], block[j+3]]) })
}
fn query_words(block: &[u8; 32]) -> [u32; 8] { block_rank(block).map(|word| word & (QUERY_BOUND - 1)) }

#[derive(Default, Clone, PartialEq, Debug)]
struct QueryScan { accepted: [u32; QUERY_COUNT], accepted_len: usize, draws: usize }

impl QueryScan {
    // VERBATIM old (2fb55442b62)
    fn scan_old(&mut self, block: &[u8; 32]) -> bool {
        for candidate in query_words(block) {
            if self.accepted_len == QUERY_COUNT || self.draws == QUERY_MAX_DRAWS {
                return true;
            }
            self.draws += 1;
            if !self.accepted[..self.accepted_len].contains(&candidate) {
                self.accepted[self.accepted_len] = candidate;
                self.accepted_len += 1;
            }
        }
        false
    }
    // VERBATIM new (cf9838a697c), including the one-line header and `i += 1; }`
    fn scan_new(&mut self, block: &[u8; 32]) -> bool {
        let words = query_words(block); let mut i = 0usize; while i < 8 { let candidate = words[i];
            if self.accepted_len == QUERY_COUNT || self.draws == QUERY_MAX_DRAWS {
                return true;
            }
            self.draws += 1;
            if !self.accepted[..self.accepted_len].contains(&candidate) {
                self.accepted[self.accepted_len] = candidate;
                self.accepted_len += 1;
            }
        i += 1; }
        false
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn u32(&mut self) -> u32 { (self.next() >> 16) as u32 }
}

fn payload(e: Box<dyn std::any::Any + Send>) -> String {
    e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default()
}
fn run_scan(f: fn(&mut QueryScan, &[u8; 32]) -> bool, st: &QueryScan, b: &[u8; 32]) -> (Result<bool, String>, QueryScan) {
    let mut s = st.clone();
    let r = catch_unwind(AssertUnwindSafe(|| f(&mut s, b))).map_err(payload);
    (r, s)
}
fn block_from_words(w: [u32; 8]) -> [u8; 32] { let mut b = [0u8; 32]; for i in 0..8 { b[4*i..4*i+4].copy_from_slice(&w[i].to_le_bytes()); } b }

fn scan_tests() -> (u64, u64) {
    let mut n = 0u64; let mut bad = 0u64;
    let mut check = |st: &QueryScan, b: &[u8; 32]| {
        let o = run_scan(QueryScan::scan_old, st, b); let w = run_scan(QueryScan::scan_new, st, b);
        n += 1; if o != w { bad += 1; if bad < 5 { eprintln!("SCAN DIFF {:?} {:?} {:?}", st, o, w); } }
    };
    let mut rng = Rng(0x9e3779b97f4a7c15);
    // (a) edge states: every accepted_len 0..=24 (>22 is unreachable: panic path), draws 0..=70 and near usize::MAX
    let draws_set: Vec<usize> = (0..=70).chain([usize::MAX - 8, usize::MAX - 7, usize::MAX - 1, usize::MAX]).collect();
    for len in 0..=24usize {
        for &d in &draws_set {
            let mut st = QueryScan::default(); st.accepted_len = len; st.draws = d;
            for i in 0..QUERY_COUNT { st.accepted[i] = (i as u32) * 3 + 1; }
            // blocks: all-new, all-dup of accepted, in-block duplicates, all zero, all max, random
            let mut blocks = vec![[0u8; 32], [0xffu8; 32]];
            blocks.push(block_from_words([1,4,7,10,13,16,19,22]));      // dups of accepted[0..8] (i*3+1)
            blocks.push(block_from_words([5,5,5,5,5,5,5,5]));
            blocks.push(block_from_words([5,6,5,6,5,6,5,6]));
            blocks.push(block_from_words([QUERY_BOUND-1, QUERY_BOUND, QUERY_BOUND+1, 0, u32::MAX, 1<<31, 7, 7]));
            for _ in 0..40 { let mut b = [0u8; 32]; for x in b.iter_mut() { *x = rng.u32() as u8; } blocks.push(b); }
            for b in &blocks { check(&st, b); }
        }
    }
    // (b) all equality patterns of 8 words (set partitions via restricted growth strings), with/without high bits, from several states
    fn rgs(prefix: &mut Vec<u32>, max: u32, out: &mut Vec<Vec<u32>>) { if prefix.len() == 8 { out.push(prefix.clone()); return; } for v in 0..=max { prefix.push(v); rgs(prefix, if v == max { max + 1 } else { max }, out); prefix.pop(); } }
    let mut pats = vec![]; rgs(&mut vec![], 0, &mut pats);
    for p in &pats {
        for hi in [0u32, 1 << 18, 0xdead_0000, u32::MAX & !(QUERY_BOUND - 1)] {
            let w: [u32; 8] = core::array::from_fn(|i| (p[i] * 977 + 3) | hi);
            let b = block_from_words(w);
            for (len, d) in [(0usize, 0usize), (0, 63), (1, 0), (5, 59), (21, 0), (21, 63), (22, 0), (21, 64), (0, 64), (10, 20)] {
                let mut st = QueryScan::default(); st.accepted_len = len; st.draws = d;
                for i in 0..len.min(22) { st.accepted[i] = ((i as u32) * 977 + 3) & (QUERY_BOUND - 1); }
                check(&st, &b);
            }
        }
    }
    // (c) whole-sampler runs from default and random reachable states
    for _ in 0..300_000 {
        let mut st = QueryScan::default();
        for _ in 0..8 {
            let mut b = [0u8; 32];
            // low-entropy words to force duplicates
            for i in 0..8 { let w = if rng.u32() % 3 == 0 { rng.u32() } else { rng.u32() % 12 }; b[4*i..4*i+4].copy_from_slice(&w.to_le_bytes()); }
            check(&st, &b);
            let _ = st.scan_old(&b); // advance by old; equality of state asserted above
            if st.accepted_len == QUERY_COUNT || st.draws == QUERY_MAX_DRAWS { break; }
        }
    }
    (n, bad)
}

// ---- from_le_bytes / try_inv ----
fn qm_str_old(v: Option<old::field::QM31>) -> String { format!("{:?}", v) }
fn qm_str_new(v: Option<new::field::QM31>) -> String { format!("{:?}", v) }

fn edge_limb(rng: &mut Rng) -> u32 {
    const E: [u32; 12] = [0, 1, 2, 0x7fff_fffe, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_fffe, 0xffff_ffff, 0x4000_0000, 0x3fff_ffff, 0xfff_ffff];
    match rng.u32() % 4 { 0 => E[(rng.u32() % 12) as usize], 1 => rng.u32(), 2 => rng.u32() & 0x7fff_ffff, _ => 0x7fff_ffff - (rng.u32() % 3) + (rng.u32() % 2) * 3 }
}

fn bytes_tests() -> (u64, u64) {
    let mut n = 0u64; let mut bad = 0u64; let mut some = 0u64; let mut none = 0u64; let mut pan = 0u64;
    let mut rng = Rng(0x1234_5678_9abc_def1);
    // CM31: lengths 0..=10 over edge limb pairs; QM31: lengths 0..=20
    let mut try_len = |buf: &[u8]| {
        let o = catch_unwind(AssertUnwindSafe(|| old::field::CM31::from_le_bytes(buf))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| new::field::CM31::from_le_bytes(buf))).map_err(payload);
        n += 1; if format!("{:?}", o) != format!("{:?}", w) { bad += 1; if bad < 5 { eprintln!("CM31 DIFF {:?} {:?} {:?}", buf, o, w); } }
        match &o { Ok(Some(_)) => some += 1, Ok(None) => none += 1, Err(_) => pan += 1 }
        let o = catch_unwind(AssertUnwindSafe(|| old::field::QM31::from_le_bytes(buf))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| new::field::QM31::from_le_bytes(buf))).map_err(payload);
        n += 1; if format!("{:?}", o) != format!("{:?}", w) { bad += 1; if bad < 5 { eprintln!("QM31 DIFF {:?} {:?} {:?}", buf, o, w); } }
        match &o { Ok(Some(_)) => some += 1, Ok(None) => none += 1, Err(_) => pan += 1 }
    };
    std::panic::set_hook(Box::new(|_| {}));
    for len in 0..=20usize {
        for _ in 0..60_000 {
            let mut buf = vec![0u8; len];
            let mut i = 0; while i + 4 <= len { buf[i..i+4].copy_from_slice(&edge_limb(&mut rng).to_le_bytes()); i += 4; }
            while i < len { buf[i] = rng.u32() as u8; i += 1; }
            try_len(&buf);
        }
    }
    // exhaustive position of the single non-canonical limb among 4 limbs in a 16-byte buffer
    for pos in 0..4 { for bad_limb in [0x7fff_ffffu32, 0x8000_0000, 0xffff_ffff] { for fill in [0u32, 1, 0x7fff_fffe] {
        let mut buf = [0u8; 16]; for k in 0..4 { buf[4*k..4*k+4].copy_from_slice(&(if k == pos { bad_limb } else { fill }).to_le_bytes()); } try_len(&buf);
    }}}
    // ---- try_inv, CM31 / QM31 / WideExact incl. non-canonical raw limbs
    use old::r0::scalar::CodeField as OC; use new::r0::scalar::CodeField as NC;
    let (mut ti_n, mut ti_bad, mut ti_none, mut ti_some) = (0u64, 0u64, 0u64, 0u64);
    for it in 0..2_000_000u32 {
        let l: [u32; 8] = core::array::from_fn(|_| match it % 5 { 0 => rng.u32() % 3, 1 => edge_limb(&mut rng), 2 => if rng.u32() % 4 == 0 { 0 } else { rng.u32() & 0x7fff_ffff }, 3 => 0x7fff_ffff * (rng.u32() % 2), _ => rng.u32() });
        let ocm = |a, b| old::field::CM31 { a: old::field::M31(a), b: old::field::M31(b) };
        let ncm = |a, b| new::field::CM31 { a: new::field::M31(a), b: new::field::M31(b) };
        // CM31
        let o = catch_unwind(AssertUnwindSafe(|| OC::try_inv(ocm(l[0], l[1])))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| NC::try_inv(ncm(l[0], l[1])))).map_err(payload);
        ti_n += 1; if format!("{:?}", o) != format!("{:?}", w) { ti_bad += 1; if ti_bad < 5 { eprintln!("CM31 inv DIFF {:?} {:?} {:?}", l, o, w); } }
        match &o { Ok(None) => ti_none += 1, Ok(Some(_)) => ti_some += 1, _ => {} }
        // QM31
        let oq = old::field::QM31 { c0: ocm(l[0], l[1]), c1: ocm(l[2], l[3]) };
        let nq = new::field::QM31 { c0: ncm(l[0], l[1]), c1: ncm(l[2], l[3]) };
        let o = catch_unwind(AssertUnwindSafe(|| OC::try_inv(oq))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| NC::try_inv(nq))).map_err(payload);
        ti_n += 1; if format!("{:?}", o) != format!("{:?}", w) { ti_bad += 1; if ti_bad < 5 { eprintln!("QM31 inv DIFF {:?} {:?} {:?}", l, o, w); } }
        match &o { Ok(None) => ti_none += 1, Ok(Some(_)) => ti_some += 1, _ => {} }
        // WideExact (constructor canonicalises raw limbs)
        let oq2 = old::field::QM31 { c0: ocm(l[4], l[5]), c1: ocm(l[6], l[7]) };
        let nq2 = new::field::QM31 { c0: ncm(l[4], l[5]), c1: ncm(l[6], l[7]) };
        let o = catch_unwind(AssertUnwindSafe(|| OC::try_inv(old::field::WideExact::new(oq, oq2)))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| NC::try_inv(new::field::WideExact::new(nq, nq2)))).map_err(payload);
        ti_n += 1; if format!("{:?}", o) != format!("{:?}", w) { ti_bad += 1; if ti_bad < 5 { eprintln!("Wide inv DIFF {:?} {:?} {:?}", l, o, w); } }
        match &o { Ok(None) => ti_none += 1, Ok(Some(_)) => ti_some += 1, _ => {} }
    }
    // structured zero / near-zero: norm zero in CM31 needs a^2+b^2=0 mod P: only (0,0) since -1 non-residue; QM31 norm zero only at zero; also raw P representatives
    for (a, b) in [(0u32, 0u32), (0x7fff_ffff, 0), (0, 0x7fff_ffff), (0x7fff_ffff, 0x7fff_ffff), (0xffff_ffff, 0xffff_ffff), (0x8000_0000, 0), (1, 0), (0, 1)] {
        let o = catch_unwind(AssertUnwindSafe(|| OC::try_inv(old::field::CM31 { a: old::field::M31(a), b: old::field::M31(b) }))).map_err(payload);
        let w = catch_unwind(AssertUnwindSafe(|| NC::try_inv(new::field::CM31 { a: new::field::M31(a), b: new::field::M31(b) }))).map_err(payload);
        ti_n += 1; if format!("{:?}", o) != format!("{:?}", w) { ti_bad += 1; eprintln!("CM31 struct DIFF {a} {b} {:?} {:?}", o, w); }
        println!("  CM31 try_inv({a:#x},{b:#x}) old={:?} new={:?}", o, w);
    }
    let _ = (qm_str_old as fn(_) -> _, qm_str_new as fn(_) -> _);
    println!("from_le_bytes: {n} compares, {bad} differences (old outcomes: {some} Some, {none} None, {pan} panic)");
    println!("try_inv: {ti_n} compares, {ti_bad} differences (old outcomes: {ti_some} Some, {ti_none} None)");
    (bad, ti_bad)
}

fn main() {
    let probe = std::hint::black_box(usize::MAX);
    let wraps = catch_unwind(|| { std::hint::black_box(probe + 1) }).is_ok();
    println!("overflow checks: {}", if wraps { "OFF (wrapping)" } else { "ON (panics)" });
    let (n, bad) = scan_tests();
    println!("scan: {n} compares (result, full state, panic message), {bad} differences");
    let (a, b) = bytes_tests();
    if bad + a + b != 0 { std::process::exit(1); }
}
