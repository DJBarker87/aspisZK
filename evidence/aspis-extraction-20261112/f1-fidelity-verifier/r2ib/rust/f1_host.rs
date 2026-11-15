//! F1 (fidelity run of ASPIS-PIN-RULES section 3, verifier program). TEST ONLY: an example placed in a copy of
//! the candidate tree (programs/r1-cost-probe/examples/), never in the repository's source tree. It is the host
//! Rust run of the same entries the emitted Lean is run on, built at the deployed configuration
//! (`--release --features aspis`, overflow checks off, the devnet deployment ids in the build environment):
//!
//!   f1_host selftest <out>                    the cases of F1.SelfTest (pkg/F1/SelfTest.lean) through the Rust
//!                                             items, from the same SplitMix64 draws in the same order
//!   f1_host program <out.json> <fixture.f1px> `process_r1_cost_probe_instruction` on one program-level fixture,
//!                                             with syscall stubs for the clock (F1_CLOCK) and the return data;
//!                                             the program's log lines are its stdout (`sol_log` on the host)
//!   f1_host verify <list> <out> [digest dir]  `one_tx::verify_unobserved` with a SHA-256 `Digest32` (the host
//!                                             path of `SolanaDigest`: `hashv`) that records every call
use aspis_core::field::M31;
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use aspis_statement::pool_v1::pair_terminal::PoolV1PairVerifiedAfterstateV1;
use aspis_statement::pool_v1::pair_tree_profile::{PoolV1PairLatePublicStatementV1, PoolV1PairLiveSnapshotV1};
use aspis_statement::pool_v1::payment_relation::{PoolV1PrivateTransferPublicV1, PoolV1WithdrawalPublicV1};
use solana_program::{
    account_info::AccountInfo,
    clock::Clock,
    hash::hashv,
    program_error::ProgramError,
    program_stubs::{set_syscall_stubs, SyscallStubs},
    pubkey::{PubkeyError, Pubkey},
};
use std::{cell::{Cell, RefCell}, env, fs, io::Write, sync::Mutex, time::Instant};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

// ---------------------------------------------------------------- SplitMix64, as F1.Test.Rng
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let s = self.0;
        let z = (s ^ (s >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| (self.next() % 256) as u8).collect()
    }
}

/// The two account write boundaries, verbatim bodies of programs/r1-cost-probe/src/r1_pool_adapter.rs 1093-1106
/// (private there, so restated here for the byte-contract test of F1.SelfTest).
fn write_zero_data(account: &AccountInfo<'_>) -> Result<(), ProgramError> {
    let mut data = match account.try_borrow_mut_data() { Ok(data) => data, Err(err) => return Err(err) };
    data.fill(0);
    Ok(())
}
fn write_lamports(account: &AccountInfo<'_>, lamports: u64) -> Result<(), ProgramError> {
    let mut handle = match account.try_borrow_mut_lamports() { Ok(handle) => handle, Err(err) => return Err(err) };
    **handle = lamports;
    Ok(())
}

fn key_result(r: Result<Pubkey, PubkeyError>) -> String {
    match r {
        Ok(k) => format!("Ok({})", hex(&k.to_bytes())),
        Err(e) => format!("Err({e:?})"),
    }
}

fn set_return_data_v1(data: &[u8]) {
    solana_program::program::set_return_data(data);
}

fn selftest(out: &str) {
    let mut o: Vec<String> = vec![];
    set_syscall_stubs(Box::new(Stubs { clock: None }));
    for n in [0usize, 1, 792, 1024] {
        let b: Vec<u8> = (0..n).map(|i| (i % 256) as u8).collect();
        set_return_data_v1(&b);
        o.push(format!("return-v1\t{}\t()", n));
    }
    for b in RETURN_DATA.lock().unwrap().iter() { eprintln!("F1REC\treturn\t{}", hex(b)); }
    RETURN_DATA.lock().unwrap().clear();
    let mut r = Rng(0x46314649444c5459);
    let fips: [(&str, &str); 4] = [
        ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
         "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
        ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
         "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
    ];
    for (m, d) in fips {
        let h = hex(&hashv(&[m.as_bytes()]).to_bytes());
        o.push(format!("fips\t{}\t{}\t{}", m.len(), h, if h == d { "match" } else { "MISMATCH" }));
    }
    let million = vec![97u8; 1_000_000];
    let hm = hex(&hashv(&[&million]).to_bytes());
    o.push(format!("fips-million-a\t{}\t{}", hm,
        if hm == "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" { "match" } else { "MISMATCH" }));
    for n in 0..201usize {
        let msg: Vec<u8> = (0..n).map(|i| (i * 31 + 7) as u8).collect();
        let k = r.below(4);
        let cut = if n == 0 { 0 } else { (n * k) / 4 };
        o.push(format!("hashv-pattern\t{}\t{}", n, hex(&hashv(&[&msg[..cut], &msg[cut..n]]).to_bytes())));
    }
    for i in 0..40 {
        let n = r.below(5000);
        let msg = r.bytes(n);
        o.push(format!("hashv-random\t{}\t{}\t{}", i, n, hex(&hashv(&[&msg]).to_bytes())));
    }
    for i in 0..300 {
        let b = r.bytes(32);
        o.push(format!("curve\t{}\t{}\t{}", i, hex(&b), solana_program::pubkey::bytes_are_curve_point(&b)));
    }
    for i in 0..200 {
        let count = r.below(18);
        let mut seeds: Vec<Vec<u8>> = vec![];
        for _ in 0..count {
            let len = r.below(34);
            let len2 = r.below(4);
            seeds.push(r.bytes(if len2 == 0 { len } else { len % 33 }));
        }
        let pid = Pubkey::new_from_array(r.bytes(32).try_into().unwrap());
        let refs: Vec<&[u8]> = seeds.iter().map(|s| &s[..]).collect();
        o.push(format!("pda\t{}\t{}\t{}", i, count, key_result(Pubkey::create_program_address(&refs, &pid))));
    }
    for i in 0..100 {
        let base = Pubkey::new_from_array(r.bytes(32).try_into().unwrap());
        let len = r.below(35);
        let seed: String = r.bytes(len).iter().map(|x| (97 + x % 26) as char).collect();
        let ob = r.bytes(32);
        let marker = r.below(4);
        let owner: Vec<u8> = if marker == 0 { [&ob[..11], b"ProgramDerivedAddress"].concat() } else { ob };
        let owner = Pubkey::new_from_array(owner.try_into().unwrap());
        o.push(format!("seed\t{}\t{}", i, key_result(Pubkey::create_with_seed(&base, &seed, &owner))));
    }
    let alphabet: [u8; 25] = [0x00, 0x41, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0,
        0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff];
    for i in 0..2000 {
        let len = r.below(9);
        let b: Vec<u8> = (0..len).map(|_| alphabet[r.below(alphabet.len())]).collect();
        let res = match core::str::from_utf8(&b) {
            Ok(_) => "Ok(_)".to_string(),
            Err(e) => format!("Err({},{})", e.valid_up_to(), e.error_len().map(|l| l.to_string()).unwrap_or("None".into())),
        };
        o.push(format!("utf8\t{}\t{}\t{}", i, hex(&b), res));
    }
    for i in 0..200 {
        let len = r.below(6);
        let s = r.bytes(len);
        let a: [u8; 4] = r.bytes(4).try_into().unwrap();
        let same = r.below(3);
        let s: Vec<u8> = if same == 0 { a[..len.min(4)].to_vec() } else { s };
        let sl: &[u8] = &s;
        o.push(format!("arreq\t{}\t{}\t{}\t{}", i, *sl == a, *sl != a, sl == a));
        let nl = r.below(6);
        let needle: Vec<u8> = if same == 1 { a[..nl.min(4)].to_vec() } else { s.clone() };
        o.push(format!("startswith\t{}\t{}", i, a.starts_with(&needle)));
    }
    o.push(format!("bpf-loader-upgradeable\t{}", hex(&solana_program::bpf_loader_upgradeable::id().to_bytes())));
    for e in [PubkeyError::MaxSeedLengthExceeded, PubkeyError::InvalidSeeds, PubkeyError::IllegalOwner] {
        o.push(format!("from-pubkey-error\t{:?}\t{:?}", e.clone(), ProgramError::from(e)));
    }
    for (lb, db) in [(0i32, 0i32), (-1, 0), (0, -1), (1, 1)] {
        let (key, owner) = (Pubkey::new_from_array([7; 32]), Pubkey::new_from_array([9; 32]));
        let (mut lamports, mut data) = (4242u64, b"xyz".to_vec());
        let a = AccountInfo::new(&key, false, true, &mut lamports, &mut data, &owner, false, 0);
        let (tl, td);
        {
            let _gl_mut = if lb < 0 { Some(a.try_borrow_mut_lamports().unwrap()) } else { None };
            let _gl = if lb > 0 { Some(a.try_borrow_lamports().unwrap()) } else { None };
            let _gd_mut = if db < 0 { Some(a.try_borrow_mut_data().unwrap()) } else { None };
            let _gd = if db > 0 { Some(a.try_borrow_data().unwrap()) } else { None };
            tl = match a.try_lamports() { Ok(v) => format!("Ok({v})"), Err(e) => format!("Err({e:?})") };
            td = match a.try_borrow_data() { Ok(v) => format!("Ok({})", hex(&v)), Err(e) => format!("Err({e:?})") };
        }
        o.push(format!("account\t{lb}\t{db}\t{tl}\t{td}"));
    }
    for (lb, db) in [(0i32, 0i32), (-1, 0), (0, -1), (1, 1)] {
        let (key, owner) = (Pubkey::new_from_array([7; 32]), Pubkey::new_from_array([9; 32]));
        let (mut lamports, mut data) = (4242u64, b"xyz".to_vec());
        let (wl, wz);
        {
            let a = AccountInfo::new(&key, false, true, &mut lamports, &mut data, &owner, false, 0);
            let _gl_mut = if lb < 0 { Some(a.try_borrow_mut_lamports().unwrap()) } else { None };
            let _gl = if lb > 0 { Some(a.try_borrow_lamports().unwrap()) } else { None };
            let _gd_mut = if db < 0 { Some(a.try_borrow_mut_data().unwrap()) } else { None };
            let _gd = if db > 0 { Some(a.try_borrow_data().unwrap()) } else { None };
            wl = format!("{:?}", write_lamports(&a, 77));
            wz = format!("{:?}", write_zero_data(&a));
        }
        o.push(format!("write\t{lb}\t{db}\t{wl}\t{wz}\t{lamports}\t{}", hex(&data)));
        o.push(format!("write-realisation\t{lb}\t{db}\t{wl}\t{wz}"));
    }
    for n in [0usize, 10, 1000000, 9223372036854775808, 18446744073709551615] {
        let mut v: Vec<u8> = Vec::new();
        let res = match v.try_reserve_exact(n) {
            Ok(()) => "Ok(())".to_string(),
            Err(e) => {
                let t = format!("{e:?}");
                format!("Err({})", if t.contains("CapacityOverflow") { "CapacityOverflow" } else if t.contains("AllocError") { "AllocError" } else { "OTHER" })
            }
        };
        o.push(format!("try-reserve-exact\t{n}\t{res}"));
    }
    for n in [0usize, 2, 3, 4] {
        let v: Vec<u8> = (0..n as u8).collect();
        let b: Box<[u8]> = v.into_boxed_slice();
        let res = match <Box<[u8; 3]>>::try_from(b) { Ok(a) => format!("Ok({})", hex(&a[..])), Err(s) => format!("Err({})", hex(&s)) };
        o.push(format!("box-try-from\t{n}\t{res}"));
    }
    let arr: [u32; 5] = [1, 2, 3, 4, 4294967295];
    o.push(format!("array-map\t{}", arr.map(|x| x.wrapping_mul(3).wrapping_add(1)).iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")));
    for i in 0..20 {
        let len = r.below(8);
        let b = r.bytes(len);
        let mut it = b.iter();
        let mut calls = 0usize;
        let found = it.any(|&x| { calls += 1; x > 200 });
        o.push(format!("slice-any\t{}\t{}\t{},{}", i, hex(&b), found, len - it.len()));
    }
    let st = 100u32;
    o.push(format!("unwrap-or-else\t{}\t{}", Ok::<u32, u8>(5).unwrap_or_else(|e| st + e as u32), Err::<u32, u8>(6).unwrap_or_else(|e| st + e as u32)));
    let (n0, s1, s1b, s2): (Option<u8>, Option<u8>, Option<u8>, Option<u8>) = (None, Some(1), Some(1), Some(2));
    o.push(format!("option-eq\t{}\t{}\t{}\t{}", n0 == None, s1 == None, s1 == s1b, s1 == s2));
    let f = |s: &[u8]| s.first().map(|v| v.to_string()).unwrap_or("None".into());
    o.push(format!("slice-first\t{}\t{}", f(b"AB"), f(b"")));
    let _ = Cell::new(0);
    fs::write(out, o.iter().map(|l| format!("{l}\n")).collect::<String>()).unwrap();
    println!("selftest lines {}", o.len());
}

/// The crafted-block test of `queries_from_pairs` (pkg/F1/ScanTest.lean, the same cases in the same order).
fn scan(out: &str) {
    fn block_of(ws: &[u32], hi: u32) -> [u8; 32] {
        let mut b = [0u8; 32];
        for (i, w) in ws.iter().enumerate() {
            let v = (w % 262144) + (hi % 16384) * 262144;
            b[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
        }
        b
    }
    let seq = |a: u32, n: u32| (0..n).map(|i| a + i).collect::<Vec<u32>>();
    let mut cases: Vec<(String, Vec<Vec<u32>>)> = vec![];
    let mut r = Rng(0x5343414e32484e31);
    for c in 0..40 {
        let bl: Vec<Vec<u32>> = (0..8).map(|_| (0..8).map(|_| r.below(262144) as u32).collect()).collect();
        cases.push((format!("random-{c}"), bl));
    }
    let z = vec![0u32; 8];
    cases.push(("dup-inside".into(), vec![vec![5, 5, 6, 7, 5, 8, 9, 10], seq(100, 8), seq(200, 8), seq(300, 8), seq(400, 8), seq(500, 8), seq(600, 8), seq(700, 8)]));
    cases.push(("dup-across".into(), vec![seq(10, 8), vec![10, 11, 30, 31, 32, 33, 34, 35], seq(40, 8), seq(50, 8), seq(60, 8), seq(70, 8), seq(80, 8), seq(90, 8)]));
    cases.push(("early-word7".into(), (0..8).map(|k| seq(8 * k, 8)).collect()));
    cases.push(("last-word".into(), vec![seq(0, 8), seq(8, 8), vec![16, 17, 18, 19, 16, 17, 20, 21], seq(24, 8), seq(32, 8), seq(40, 8), seq(48, 8), seq(56, 8)]));
    cases.push(("draw-64".into(), vec![z.clone(), z.clone(), z.clone(), z.clone(), z.clone(), vec![0, 0, 0, 1, 2, 3, 4, 5], seq(6, 8), seq(14, 8)]));
    cases.push(("exhausted-21".into(), vec![z.clone(), z.clone(), z.clone(), z.clone(), z.clone(), vec![0, 0, 0, 0, 1, 2, 3, 4], seq(5, 8), seq(13, 8)]));
    cases.push(("all-equal".into(), vec![vec![7u32; 8]; 8]));
    let mut o = String::new();
    for (ci, (name, bl)) in cases.iter().enumerate() {
        let blocks: [[u8; 32]; 8] = core::array::from_fn(|k| block_of(&bl[k], ci as u32 + 3));
        let advances: [[u8; 32]; 8] = core::array::from_fn(|k| core::array::from_fn(|i| (k * 37 + i) as u8));
        let res = match aspis_core::r0_transcript::queries_from_pairs(&blocks, &advances) {
            Ok((q, st)) => format!("Ok({};{})", q.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","), hex(&st)),
            Err(e) => format!("Err({})", match e {
                aspis_core::transcript::QuerySampleError::BoundNotPowerOfTwo { bound } => format!("BoundNotPowerOfTwo {bound}"),
                aspis_core::transcript::QuerySampleError::CountExceedsBound { count, bound } => format!("CountExceedsBound {count} {bound}"),
                aspis_core::transcript::QuerySampleError::DrawLimitExhausted { accepted, max_draws } => format!("DrawLimitExhausted {accepted} {max_draws}"),
            }),
        };
        o.push_str(&format!("scan\t{name}\t{res}\n"));
    }
    fs::write(out, o).unwrap();
    println!("scan lines {}", cases.len());
}

// ---------------------------------------------------------------- fixtures
struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn bytes(&mut self, n: usize) -> &'a [u8] { let s = &self.b[self.p..self.p + n]; self.p += n; s }
    fn le(&mut self, n: usize) -> u64 { self.bytes(n).iter().enumerate().fold(0u64, |a, (i, &x)| a | (x as u64) << (8 * i)) }
    fn k32(&mut self) -> [u8; 32] { self.bytes(32).try_into().unwrap() }
    fn m31(&mut self) -> M31 { M31(self.le(4) as u32) }
    fn digest(&mut self) -> [M31; 8] { core::array::from_fn(|_| self.m31()) }
    fn frontier(&mut self) -> [[M31; 8]; 20] { core::array::from_fn(|_| self.digest()) }
    fn magic(&mut self, m: &[u8; 4]) { assert_eq!(self.bytes(4), m, "fixture magic"); assert_eq!(self.le(4), 1, "fixture version"); }
}

static RETURN_DATA: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());
struct Stubs { clock: Option<Clock> }
impl SyscallStubs for Stubs {
    fn sol_get_clock_sysvar(&self, var_addr: *mut u8) -> u64 {
        match &self.clock {
            Some(c) => { unsafe { std::ptr::write(var_addr as *mut Clock, c.clone()) }; 0 }
            None => 17u64 << 32, // UNSUPPORTED_SYSVAR, what the default host stub returns
        }
    }
    fn sol_set_return_data(&self, data: &[u8]) { RETURN_DATA.lock().unwrap().push(data.to_vec()); }
}

struct Acc { key: Pubkey, owner: Pubkey, lamports: u64, rent_epoch: u64, signer: bool, writable: bool, exec: bool, data: Vec<u8> }

fn program(out: &str, path: &str) {
    let blob = fs::read(path).unwrap();
    let mut rd = Rd { b: &blob, p: 0 };
    rd.magic(b"F1PX");
    let program_id = Pubkey::new_from_array(rd.k32());
    let n = rd.le(4) as usize;
    let mut accs: Vec<Acc> = (0..n).map(|_| {
        let key = Pubkey::new_from_array(rd.k32());
        let owner = Pubkey::new_from_array(rd.k32());
        let lamports = rd.le(8);
        let rent_epoch = rd.le(8);
        let (signer, writable, exec) = (rd.le(1) != 0, rd.le(1) != 0, rd.le(1) != 0);
        let (lb, db) = (rd.le(1), rd.le(1));
        assert!(lb == 0 && db == 0, "held borrows are exercised in selftest only");
        let dn = rd.le(4) as usize;
        Acc { key, owner, lamports, rent_epoch, signer, writable, exec, data: rd.bytes(dn).to_vec() }
    }).collect();
    let dn = rd.le(4) as usize;
    let data = rd.bytes(dn).to_vec();
    assert_eq!(rd.p, blob.len(), "trailing fixture bytes");
    let clock = env::var("F1_CLOCK").ok().map(|s| {
        let v: Vec<i64> = s.trim().split(',').map(|t| t.parse().unwrap()).collect();
        Clock { slot: v[0] as u64, epoch_start_timestamp: v[1], epoch: v[2] as u64, leader_schedule_epoch: v[3] as u64, unix_timestamp: v[4] }
    });
    set_syscall_stubs(Box::new(Stubs { clock }));
    let before: Vec<(u64, Vec<u8>)> = accs.iter().map(|a| (a.lamports, a.data.clone())).collect();
    let t0 = Instant::now();
    let res = {
        let infos: Vec<AccountInfo<'_>> = accs.iter_mut().map(|a| {
            let Acc { key, owner, lamports, rent_epoch, signer, writable, exec, data } = a;
            AccountInfo::new(key, *signer, *writable, lamports, data, owner, *exec, *rent_epoch)
        }).collect();
        aspis_r1_cost_probe_program::process_r1_cost_probe_instruction(&program_id, &infos, &data)
    };
    let ms = t0.elapsed().as_millis();
    std::io::stdout().flush().unwrap();
    let rets = RETURN_DATA.lock().unwrap().clone();
    let mut writes = vec![];
    for (a, (l, d)) in accs.iter().zip(before) {
        if a.lamports != l { writes.push(format!("{{\"key\":\"{}\",\"kind\":\"lamports\",\"value\":{}}}", hex(&a.key.to_bytes()), a.lamports)); }
        if a.data != d { writes.push(format!("{{\"key\":\"{}\",\"kind\":\"data\",\"sha256\":\"{}\",\"zero\":{}}}", hex(&a.key.to_bytes()), hex(&hashv(&[&a.data]).to_bytes()), a.data.iter().all(|&x| x == 0))); }
    }
    let after: Vec<String> = accs.iter().map(|a| format!("{{\"key\":\"{}\",\"lamports\":{},\"data_sha256\":\"{}\",\"zero\":{}}}",
        hex(&a.key.to_bytes()), a.lamports, hex(&hashv(&[&a.data]).to_bytes()), a.data.iter().all(|&x| x == 0))).collect();
    let ret = rets.last().map(|r| format!("\"{}\"", hex(r))).unwrap_or("null".into());
    let line = format!("{{\"fixture\":\"{}\",\"mode\":\"program\",\"result\":\"{:?}\",\"return_data\":{},\"return_data_sets\":{},\"return_sequence\":[{}],\"writes\":[{}],\"after\":[{}],\"ms\":{}}}\n",
        path.rsplit('/').next().unwrap(), res, ret, rets.len(), rets.iter().map(|b| format!("\"{}\"", hex(b))).collect::<Vec<_>>().join(","), writes.join(","), after.join(","), ms);
    fs::write(out, line).unwrap();
}

thread_local! {
    static DIGESTS: RefCell<Vec<(Vec<Vec<u8>>, [u8; 32])>> = const { RefCell::new(Vec::new()) };
    static RECORD: Cell<bool> = const { Cell::new(false) };
}
/// The host path of `SolanaDigest` (`hashv(parts).to_bytes()`), recording each call when asked.
#[derive(Clone, Copy)]
struct RecordingSha;
impl aspis_core::Digest32 for RecordingSha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let h = hashv(parts).to_bytes();
        if RECORD.with(|r| r.get()) {
            DIGESTS.with(|d| d.borrow_mut().push((parts.iter().map(|p| p.to_vec()).collect(), h)));
        }
        h
    }
}

fn verify(list: &str, out: &str, dir: Option<&str>) {
    let mut lines = String::new();
    for path in fs::read_to_string(list).unwrap().lines().filter(|l| !l.is_empty()) {
        let blob = fs::read(path).unwrap();
        let mut rd = Rd { b: &blob, p: 0 };
        rd.magic(b"F1VX");
        let tag = rd.le(1);
        let (pool, deployment_domain, anchor_sequence) = (rd.k32(), rd.k32(), rd.le(8));
        let (anchor_root, nullifier, asset_id) = (rd.digest(), rd.digest(), rd.m31());
        let late = |rd: &mut Rd| {
            let (pool, deployment_domain, sequence, next_pair_index) = (rd.k32(), rd.k32(), rd.le(8), rd.le(8));
            let (current_root, frontier) = (rd.digest(), rd.frontier());
            let live_snapshot = PoolV1PairLiveSnapshotV1 { pool, deployment_domain, sequence, next_pair_index, current_root, frontier };
            let (next_pair_index, next_root, next_frontier) = (rd.le(8), rd.digest(), rd.frontier());
            PoolV1PairLatePublicStatementV1 { live_snapshot, candidate_afterstate: PoolV1PairVerifiedAfterstateV1 { next_pair_index, next_root, next_frontier } }
        };
        let (transfer, withdrawal, lt);
        let public = if tag == 0 {
            let (recipient_commitment, change_commitment) = (rd.digest(), rd.digest());
            transfer = PoolV1PrivateTransferPublicV1 { pool, deployment_domain, anchor_sequence, anchor_root, nullifier, asset_id, recipient_commitment, change_commitment };
            lt = late(&mut rd);
            Public::Transfer(&transfer, &lt)
        } else {
            let amount = rd.le(4) as u32;
            let destination_token_account = rd.k32();
            let change_commitment = rd.digest();
            withdrawal = PoolV1WithdrawalPublicV1 { pool, deployment_domain, anchor_sequence, anchor_root, nullifier, asset_id, amount, destination_token_account, change_commitment };
            lt = late(&mut rd);
            Public::Withdrawal(&withdrawal, &lt)
        };
        let pn = rd.le(4) as usize;
        let proof = rd.bytes(pn).to_vec();
        assert_eq!(rd.p, blob.len(), "trailing fixture bytes");
        DIGESTS.with(|d| d.borrow_mut().clear());
        RECORD.with(|r| r.set(dir.is_some()));
        let t0 = Instant::now();
        let res = one_tx::verify_unobserved(public, &proof, RecordingSha);
        let ms = t0.elapsed().as_millis();
        RECORD.with(|r| r.set(false));
        let name = path.rsplit('/').next().unwrap();
        let res = match res { Ok(()) => "Ok(())".to_string(), Err(e) => format!("Err({e:?})") };
        let mut extra = String::new();
        if let Some(dir) = dir {
            let text: String = DIGESTS.with(|d| d.borrow().iter().map(|(ps, h)| {
                format!("{}\t{}\n", ps.iter().map(|p| hex(p)).collect::<Vec<_>>().join(","), hex(h))
            }).collect());
            fs::write(format!("{dir}/{name}.digests"), &text).unwrap();
            extra = format!(",\"digests\":{},\"digests_sha256\":\"{}\"", DIGESTS.with(|d| d.borrow().len()), hex(&hashv(&[text.as_bytes()]).to_bytes()));
        }
        lines.push_str(&format!("{{\"fixture\":\"{name}\",\"mode\":\"verify\",\"result\":\"{res}\"{extra},\"ms\":{ms}}}\n"));
    }
    fs::write(out, lines).unwrap();
}

fn main() {
    assert!(!cfg!(debug_assertions), "release build only");
    let a: Vec<String> = env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("selftest") => selftest(&a[2]),
        Some("scan") => scan(&a[2]),
        Some("program") => program(&a[2], &a[3]),
        Some("verify") => verify(&a[2], &a[3], a.get(4).map(|s| s.as_str())),
        _ => { eprintln!("usage: f1_host selftest <out> | program <out.json> <fixture> | verify <list> <out> [dir]"); std::process::exit(2) }
    }
}
