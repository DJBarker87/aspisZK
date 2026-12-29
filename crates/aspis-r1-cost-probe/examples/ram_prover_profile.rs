//! Counting global allocator heap profiler for Aspis V2 prover (F5H-A4T / F5H-A2T).
//!
//! Records exact live heap bytes, per-phase peak heap bytes, cumulative allocated
//! bytes, allocation counts, and every large allocation site (>= 16 KiB) grouped
//! by (phase, size) without altering any prover allocation.
//!
//! Usage: ram_prover_profile [withdrawal|transfer]

use aspis_core::field::M31;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{PROOF_BYTES, TREE_ARITY, TREE_LEVELS};
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;
use aspis_r1_cost_probe::ram_prof::{self, NUM_PHASES, PHASE_NAMES};
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_auth_key_24, split_owner, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use sha2::{Digest as _, Sha256};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

const BUCKET_CAP: usize = 512;
const LARGE_THRESHOLD: usize = 16_384;

#[derive(Clone, Copy)]
struct LargeBucket {
    used: bool,
    phase: usize,
    size: usize,
    count: u64,
    total_bytes: u64,
    peak_live_after: usize,
}

impl LargeBucket {
    const EMPTY: Self = Self {
        used: false,
        phase: 0,
        size: 0,
        count: 0,
        total_bytes: 0,
        peak_live_after: 0,
    };
}

static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_PHASE: AtomicUsize = AtomicUsize::new(0);
static TOTAL_ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);
static TOTAL_ALLOC_CALLS: AtomicU64 = AtomicU64::new(0);
static TRACKING: AtomicBool = AtomicBool::new(false);

static PHASE_ENTER_LIVE: [AtomicUsize; NUM_PHASES] = [const { AtomicUsize::new(0) }; NUM_PHASES];
static PHASE_EXIT_LIVE: [AtomicUsize; NUM_PHASES] = [const { AtomicUsize::new(0) }; NUM_PHASES];
static PHASE_PEAK_LIVE: [AtomicUsize; NUM_PHASES] = [const { AtomicUsize::new(0) }; NUM_PHASES];
static PHASE_ALLOC_BYTES: [AtomicU64; NUM_PHASES] = [const { AtomicU64::new(0) }; NUM_PHASES];
static PHASE_DEALLOC_BYTES: [AtomicU64; NUM_PHASES] = [const { AtomicU64::new(0) }; NUM_PHASES];
static PHASE_ALLOC_CALLS: [AtomicU64; NUM_PHASES] = [const { AtomicU64::new(0) }; NUM_PHASES];
static PHASE_TIME_US: [AtomicU64; NUM_PHASES] = [const { AtomicU64::new(0) }; NUM_PHASES];
static LAST_PHASE: AtomicUsize = AtomicUsize::new(0);
static LAST_TICK_NS: AtomicU64 = AtomicU64::new(0);

static BUCKET_LOCK: AtomicBool = AtomicBool::new(false);
static mut BUCKETS: [LargeBucket; BUCKET_CAP] = [LargeBucket::EMPTY; BUCKET_CAP];
static mut START_INSTANT: Option<Instant> = None;

fn elapsed_ns() -> u64 {
    unsafe {
        match START_INSTANT {
            Some(t) => t.elapsed().as_nanos() as u64,
            None => 0,
        }
    }
}

fn on_phase_enter(new_phase: usize) {
    if !TRACKING.load(Ordering::Relaxed) {
        return;
    }
    let now = elapsed_ns();
    let prev = LAST_PHASE.swap(new_phase, Ordering::Relaxed);
    let prev_tick = LAST_TICK_NS.swap(now, Ordering::Relaxed);
    let live = LIVE_BYTES.load(Ordering::Relaxed);
    if prev < NUM_PHASES {
        PHASE_EXIT_LIVE[prev].store(live, Ordering::Relaxed);
        PHASE_TIME_US[prev].fetch_add(now.saturating_sub(prev_tick) / 1000, Ordering::Relaxed);
    }
    if new_phase < NUM_PHASES {
        if PHASE_ENTER_LIVE[new_phase].load(Ordering::Relaxed) == 0 {
            PHASE_ENTER_LIVE[new_phase].store(live, Ordering::Relaxed);
        }
        PHASE_PEAK_LIVE[new_phase].fetch_max(live, Ordering::Relaxed);
    }
}

fn record_large_bucket(phase: usize, size: usize, live_after: usize) {
    while BUCKET_LOCK
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {}
    unsafe {
        for slot in BUCKETS.iter_mut() {
            if slot.used && slot.phase == phase && slot.size == size {
                slot.count += 1;
                slot.total_bytes += size as u64;
                if live_after > slot.peak_live_after {
                    slot.peak_live_after = live_after;
                }
                break;
            } else if !slot.used {
                slot.used = true;
                slot.phase = phase;
                slot.size = size;
                slot.count = 1;
                slot.total_bytes = size as u64;
                slot.peak_live_after = live_after;
                break;
            }
        }
    }
    BUCKET_LOCK.store(false, Ordering::Release);
}

struct CountingAlloc;

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc(layout);
        if !ptr.is_null() && TRACKING.load(Ordering::Relaxed) {
            let sz = layout.size();
            let ph = ram_prof::current().min(NUM_PHASES - 1);
            let live = LIVE_BYTES.fetch_add(sz, Ordering::Relaxed) + sz;
            let prev_peak = PEAK_LIVE_BYTES.fetch_max(live, Ordering::Relaxed);
            if live > prev_peak {
                PEAK_PHASE.store(ph, Ordering::Relaxed);
            }
            TOTAL_ALLOC_BYTES.fetch_add(sz as u64, Ordering::Relaxed);
            TOTAL_ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            PHASE_PEAK_LIVE[ph].fetch_max(live, Ordering::Relaxed);
            PHASE_ALLOC_BYTES[ph].fetch_add(sz as u64, Ordering::Relaxed);
            PHASE_ALLOC_CALLS[ph].fetch_add(1, Ordering::Relaxed);
            if sz >= LARGE_THRESHOLD {
                record_large_bucket(ph, sz, live);
            }
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc_zeroed(layout);
        if !ptr.is_null() && TRACKING.load(Ordering::Relaxed) {
            let sz = layout.size();
            let ph = ram_prof::current().min(NUM_PHASES - 1);
            let live = LIVE_BYTES.fetch_add(sz, Ordering::Relaxed) + sz;
            let prev_peak = PEAK_LIVE_BYTES.fetch_max(live, Ordering::Relaxed);
            if live > prev_peak {
                PEAK_PHASE.store(ph, Ordering::Relaxed);
            }
            TOTAL_ALLOC_BYTES.fetch_add(sz as u64, Ordering::Relaxed);
            TOTAL_ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            PHASE_PEAK_LIVE[ph].fetch_max(live, Ordering::Relaxed);
            PHASE_ALLOC_BYTES[ph].fetch_add(sz as u64, Ordering::Relaxed);
            PHASE_ALLOC_CALLS[ph].fetch_add(1, Ordering::Relaxed);
            if sz >= LARGE_THRESHOLD {
                record_large_bucket(ph, sz, live);
            }
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if TRACKING.load(Ordering::Relaxed) {
            let sz = layout.size();
            let ph = ram_prof::current().min(NUM_PHASES - 1);
            LIVE_BYTES.fetch_sub(sz, Ordering::Relaxed);
            PHASE_DEALLOC_BYTES[ph].fetch_add(sz as u64, Ordering::Relaxed);
        }
        System.dealloc(ptr, layout);
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = System.realloc(ptr, layout, new_size);
        if !new_ptr.is_null() && TRACKING.load(Ordering::Relaxed) {
            let old_sz = layout.size();
            let ph = ram_prof::current().min(NUM_PHASES - 1);
            let live = if new_size >= old_sz {
                let d = new_size - old_sz;
                let l = LIVE_BYTES.fetch_add(d, Ordering::Relaxed) + d;
                let prev_peak = PEAK_LIVE_BYTES.fetch_max(l, Ordering::Relaxed);
                if l > prev_peak {
                    PEAK_PHASE.store(ph, Ordering::Relaxed);
                }
                PHASE_PEAK_LIVE[ph].fetch_max(l, Ordering::Relaxed);
                PHASE_ALLOC_BYTES[ph].fetch_add(d as u64, Ordering::Relaxed);
                TOTAL_ALLOC_BYTES.fetch_add(d as u64, Ordering::Relaxed);
                l
            } else {
                let d = old_sz - new_size;
                let l = LIVE_BYTES.fetch_sub(d, Ordering::Relaxed).saturating_sub(d);
                PHASE_DEALLOC_BYTES[ph].fetch_add(d as u64, Ordering::Relaxed);
                l
            };
            TOTAL_ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            PHASE_ALLOC_CALLS[ph].fetch_add(1, Ordering::Relaxed);
            if new_size >= LARGE_THRESHOLD {
                record_large_bucket(ph, new_size, live);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static ALLOC: CountingAlloc = CountingAlloc;

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % aspis_core::field::P)
    }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO {
            d[9] = M31::ONE;
        }
        d
    }
}

fn sha_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn read_proc_status_kib(key: &str) -> u64 {
    let Ok(text) = std::fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(key) {
            if let Some(num) = rest.split_whitespace().next() {
                if let Ok(v) = num.parse::<u64>() {
                    return v;
                }
            }
        }
    }
    0
}

fn main() {
    let kind = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "withdrawal".to_string());

    let mut rng = Rng(0x24f5_2026_1213_0002);
    for _ in 0..880 {
        rng.u64();
    }

    let pool = [0x41u8; 32];
    let domain = [0x55u8; 32];
    let asset_id = M31(77);
    let nk = rng.digest24();
    let owner = split_owner(&derive_auth_key_24(&nk), &nk);
    let in_salt = rng.digest24();
    let in_val = 1000u32;
    let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
    let pair_leaf = PairLeafWitness24::single_output(in_cm).unwrap();
    let leaf_digest = pair_leaf.leaf_digest();

    let (lane_tree, _) = IncrementalMerkleTree24::empty().append_one(leaf_digest).unwrap();
    let input_lane = 3u8;
    let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
    lane_roots[usize::from(input_lane)] = lane_tree.root;
    let global_root = pair_forest_global_root_24(&lane_roots);
    let h01 = merkle_node_compress_24(&lane_roots[0], &lane_roots[1]);
    let h45 = merkle_node_compress_24(&lane_roots[4], &lane_roots[5]);
    let h67 = merkle_node_compress_24(&lane_roots[6], &lane_roots[7]);
    let super_sibs = [lane_roots[2], h01, merkle_node_compress_24(&h45, &h67)];
    let mem_sibs: [Digest24; 20] = core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]);

    let input_w = PairInputNoteWitness24 {
        auth_secret: nk,
        nullifier_key: nk,
        value: in_val,
        salt: in_salt,
        pair_leaf,
        selected_second: false,
        membership_siblings: mem_sibs,
        membership_index: 0,
        input_lane,
        super_root_siblings: super_sibs,
    };
    let nullifier = derive_nullifier_24(&nk, &in_salt);

    let mut live_tree = IncrementalMerkleTree24::empty();
    for _ in 0..5 {
        let d = rng.digest24();
        live_tree = live_tree.append_one(d).unwrap().0;
    }
    let snapshot = PairLiveSnapshot24 {
        pool,
        deployment_domain: domain,
        sequence: live_tree.next_leaf_index,
        next_pair_index: live_tree.next_leaf_index,
        current_root: live_tree.root,
        frontier: live_tree.frontier,
    };

    let (trace, stmt) = if kind == "transfer" {
        let rec_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 600,
            salt: rng.digest24(),
        };
        let chg_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 363,
            salt: rng.digest24(),
        };
        let pub_t = PrivateTransferPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &rec_w.salt),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xaa; 32],
        };
        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, 2, 1).unwrap()
    } else {
        let chg_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 263,
            salt: rng.digest24(),
        };
        let pub_w = WithdrawalPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: 700,
            destination_token_account: [0x88; 32],
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xbb; 32],
        };
        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, 2, 1).unwrap()
    };

    // Enable counting allocator right before prover entry so fixture setup is excluded.
    unsafe {
        START_INSTANT = Some(Instant::now());
    }
    LAST_TICK_NS.store(0, Ordering::Relaxed);
    LAST_PHASE.store(ram_prof::PHASE_SETUP, Ordering::Relaxed);
    ram_prof::set_hook(on_phase_enter);
    TRACKING.store(true, Ordering::Release);

    let t0 = Instant::now();
    let (proof, ranks, attempt) =
        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])
            .expect("prove_f5w24_fixture_with_ranks failed");
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // Close final phase timer and disable tracking before printing JSON.
    let now = elapsed_ns();
    let prev = LAST_PHASE.load(Ordering::Relaxed);
    let prev_tick = LAST_TICK_NS.load(Ordering::Relaxed);
    if prev < NUM_PHASES {
        PHASE_EXIT_LIVE[prev].store(LIVE_BYTES.load(Ordering::Relaxed), Ordering::Relaxed);
        PHASE_TIME_US[prev].fetch_add(now.saturating_sub(prev_tick) / 1000, Ordering::Relaxed);
    }
    TRACKING.store(false, Ordering::Release);

    assert_eq!(proof.len(), PROOF_BYTES);
    let digest = sha_hex(&proof);
    let hwm_kib = read_proc_status_kib("VmHWM:");
    let peak_live = PEAK_LIVE_BYTES.load(Ordering::Relaxed);
    let peak_ph = PEAK_PHASE.load(Ordering::Relaxed);
    let final_live = LIVE_BYTES.load(Ordering::Relaxed);
    let total_alloc = TOTAL_ALLOC_BYTES.load(Ordering::Relaxed);
    let total_calls = TOTAL_ALLOC_CALLS.load(Ordering::Relaxed);

    println!("{{");
    println!(
        "  \"kind\": \"{}\", \"arity\": {}, \"levels\": {}, \"proof_bytes\": {}, \"attempt\": {}, \"joint_ranks\": [{},{},{}], \"sha256\": \"{}\",",
        kind, TREE_ARITY, TREE_LEVELS, proof.len(), attempt, ranks[0], ranks[1], ranks[2], digest
    );
    println!(
        "  \"wall_ms\": {:.3}, \"vm_hwm_kib\": {}, \"peak_live_bytes\": {}, \"peak_phase\": \"{}\", \"final_live_bytes\": {}, \"total_alloc_bytes\": {}, \"total_alloc_calls\": {},",
        wall_ms, hwm_kib, peak_live, PHASE_NAMES[peak_ph], final_live, total_alloc, total_calls
    );
    println!("  \"phases\": [");
    for p in 1..NUM_PHASES {
        let comma = if p + 1 < NUM_PHASES { "," } else { "" };
        println!(
            "    {{\"id\": {}, \"name\": \"{}\", \"enter_live\": {}, \"exit_live\": {}, \"peak_live\": {}, \"alloc_bytes\": {}, \"dealloc_bytes\": {}, \"alloc_calls\": {}, \"time_ms\": {:.3}}}{}",
            p,
            PHASE_NAMES[p],
            PHASE_ENTER_LIVE[p].load(Ordering::Relaxed),
            PHASE_EXIT_LIVE[p].load(Ordering::Relaxed),
            PHASE_PEAK_LIVE[p].load(Ordering::Relaxed),
            PHASE_ALLOC_BYTES[p].load(Ordering::Relaxed),
            PHASE_DEALLOC_BYTES[p].load(Ordering::Relaxed),
            PHASE_ALLOC_CALLS[p].load(Ordering::Relaxed),
            PHASE_TIME_US[p].load(Ordering::Relaxed) as f64 / 1000.0,
            comma
        );
    }
    println!("  ],");
    println!("  \"large_allocs\": [");
    let mut rows: Vec<LargeBucket> = Vec::new();
    unsafe {
        for b in BUCKETS.iter() {
            if b.used {
                rows.push(*b);
            }
        }
    }
    rows.sort_by(|a, b| b.total_bytes.cmp(&a.total_bytes));
    for (idx, b) in rows.iter().enumerate() {
        let comma = if idx + 1 < rows.len() { "," } else { "" };
        println!(
            "    {{\"phase\": \"{}\", \"size_bytes\": {}, \"count\": {}, \"total_bytes\": {}, \"peak_live_after\": {}}}{}",
            PHASE_NAMES[b.phase], b.size, b.count, b.total_bytes, b.peak_live_after, comma
        );
    }
    println!("  ]");
    println!("}}");
}
