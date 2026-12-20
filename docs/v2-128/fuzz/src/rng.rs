//! Shared deterministic PRNG, mutation helpers, coverage tracker, and crash
//! minimisation utilities for the Aspis V2 fuzz targets.

use std::fs;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

pub const P_M31: u32 = (1u32 << 31) - 1;

/// Interesting 32-bit values targeting M31 canonicality, length checks, and overflow edges.
pub const INTERESTING_U32: &[u32] = &[
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    10,
    16,
    20,
    21,
    24,
    27,
    28,
    29,
    30,
    32,
    40,
    96,
    127,
    128,
    184,
    200,
    429,
    433,
    512,
    513,
    848,
    888,
    928,
    1024,
    (1 << 20) - 1,
    1 << 20,
    (1 << 29) - 1,
    1 << 29,
    (1 << 30) - 1,
    1 << 30,
    P_M31 - 2,
    P_M31 - 1,
    P_M31,
    P_M31 + 1,
    P_M31 + 2,
    0x8000_0000,
    0xffff_fffe,
    u32::MAX,
];

/// Fast deterministic xoshiro256** PRNG seeded through SplitMix64.
#[derive(Clone, Debug)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn from_seed(seed: u64) -> Self {
        let mut x = seed;
        let mut next = || {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        Self {
            s: [next(), next(), next(), next()],
        }
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline(always)]
    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    #[inline(always)]
    pub fn next_u8(&mut self) -> u8 {
        (self.next_u64() >> 56) as u8
    }

    #[inline(always)]
    pub fn usize(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() % (upper as u64)) as usize
    }

    #[inline(always)]
    pub fn bool(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    #[inline(always)]
    pub fn interesting_u32(&mut self) -> u32 {
        match self.usize(4) {
            0 => INTERESTING_U32[self.usize(INTERESTING_U32.len())],
            1 => self.next_u32() % P_M31,
            2 => P_M31.wrapping_add(self.usize(16) as u32),
            _ => self.next_u32(),
        }
    }

    #[inline(always)]
    pub fn canonical_m31(&mut self) -> u32 {
        match self.usize(16) {
            0 => 0,
            1 => 1,
            2 => P_M31 - 1,
            3 => P_M31 - 2,
            4 => 1 << 30,
            5 => (1 << 29) - 1,
            _ => self.next_u32() % P_M31,
        }
    }

    pub fn fill_bytes(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}

/// Lightweight deterministic outcome/branch coverage tracker.
#[derive(Clone, Debug)]
pub struct Coverage {
    bits: Vec<u64>,
    hits: u64,
    total_buckets: usize,
}

impl Coverage {
    pub fn new(total_buckets: usize) -> Self {
        let words = (total_buckets + 63) / 64;
        Self {
            bits: vec![0u64; words],
            hits: 0,
            total_buckets,
        }
    }

    #[inline(always)]
    pub fn mark(&mut self, bucket: usize) -> bool {
        if bucket >= self.total_buckets {
            return false;
        }
        let word = bucket / 64;
        let mask = 1u64 << (bucket % 64);
        if (self.bits[word] & mask) == 0 {
            self.bits[word] |= mask;
            self.hits += 1;
            return true;
        }
        false
    }

    pub fn hit_count(&self) -> u64 {
        self.hits
    }

    pub fn total(&self) -> usize {
        self.total_buckets
    }
}

/// Apply 1..=max_ops havoc mutations in place to `buf`, optionally splicing from `corpus`.
pub fn mutate_bytes(rng: &mut Rng, buf: &mut Vec<u8>, corpus: &[Vec<u8>], max_len: usize, max_ops: usize) {
    let ops = 1 + rng.usize(max_ops.max(1));
    for _ in 0..ops {
        let choice = rng.usize(10);
        match choice {
            // Single bit flip
            0 if !buf.is_empty() => {
                let i = rng.usize(buf.len());
                buf[i] ^= 1u8 << rng.usize(8);
            }
            // Byte overwrite (random or boundary)
            1 if !buf.is_empty() => {
                let i = rng.usize(buf.len());
                buf[i] = match rng.usize(6) {
                    0 => 0x00,
                    1 => 0xff,
                    2 => 0x7f,
                    3 => 0x80,
                    4 => buf[i].wrapping_add(1),
                    _ => rng.next_u8(),
                };
            }
            // Write an interesting u32 (often M31 boundary) at a 4-byte-aligned or arbitrary offset
            2 if buf.len() >= 4 => {
                let base = if rng.bool() && buf.len() >= 8 {
                    (rng.usize((buf.len() - 4) / 4 + 1)) * 4
                } else {
                    rng.usize(buf.len() - 3)
                };
                let v = rng.interesting_u32();
                buf[base..base + 4].copy_from_slice(&v.to_le_bytes());
            }
            // Byte arithmetic +/- 1..=16
            3 if !buf.is_empty() => {
                let i = rng.usize(buf.len());
                let delta = (1 + rng.usize(16)) as u8;
                buf[i] = if rng.bool() {
                    buf[i].wrapping_add(delta)
                } else {
                    buf[i].wrapping_sub(delta)
                };
            }
            // Overwrite a short range with 0x00 or 0xff or 0xee
            4 if !buf.is_empty() => {
                let start = rng.usize(buf.len());
                let len = (1 + rng.usize(32)).min(buf.len() - start);
                let fill = match rng.usize(3) {
                    0 => 0x00,
                    1 => 0xff,
                    _ => 0xee,
                };
                buf[start..start + len].fill(fill);
            }
            // Splice a chunk from another corpus item
            5 if !buf.is_empty() && !corpus.is_empty() => {
                let other = &corpus[rng.usize(corpus.len())];
                if !other.is_empty() {
                    let src = rng.usize(other.len());
                    let dst = rng.usize(buf.len());
                    let len = (1 + rng.usize(64))
                        .min(other.len() - src)
                        .min(buf.len() - dst);
                    buf[dst..dst + len].copy_from_slice(&other[src..src + len]);
                }
            }
            // Truncate
            6 if buf.len() > 1 => {
                let new_len = if rng.usize(4) == 0 {
                    buf.len() - 1
                } else {
                    rng.usize(buf.len())
                };
                buf.truncate(new_len);
            }
            // Extend
            7 if buf.len() < max_len => {
                let add = (1 + rng.usize(16)).min(max_len - buf.len());
                for _ in 0..add {
                    buf.push(rng.next_u8());
                }
            }
            // Swap two slices/bytes
            8 if buf.len() >= 2 => {
                let a = rng.usize(buf.len());
                let b = rng.usize(buf.len());
                buf.swap(a, b);
            }
            // Single-byte insert/delete
            _ => {
                if rng.bool() && buf.len() < max_len {
                    let i = rng.usize(buf.len() + 1);
                    buf.insert(i, rng.next_u8());
                } else if !buf.is_empty() {
                    let i = rng.usize(buf.len());
                    buf.remove(i);
                }
            }
        }
    }
}

/// Delta-minimise a crashing byte buffer while preserving `is_crash(candidate)`.
pub fn minimize_bytes<F: Fn(&[u8]) -> bool>(mut best: Vec<u8>, is_crash: F) -> Vec<u8> {
    if !is_crash(&best) {
        return best;
    }
    // Phase 1: chunk removal
    let mut step = (best.len() / 2).max(1);
    while step >= 1 && !best.is_empty() {
        let mut improved = false;
        let mut pos = 0;
        while pos < best.len() {
            let end = (pos + step).min(best.len());
            let mut cand = Vec::with_capacity(best.len() - (end - pos));
            cand.extend_from_slice(&best[..pos]);
            cand.extend_from_slice(&best[end..]);
            if is_crash(&cand) {
                best = cand;
                improved = true;
            } else {
                pos += step;
            }
        }
        if !improved {
            if step == 1 {
                break;
            }
            step /= 2;
        }
    }
    // Phase 2: zero non-zero bytes
    for i in 0..best.len() {
        if best[i] != 0 {
            let saved = best[i];
            best[i] = 0;
            if !is_crash(&best) {
                best[i] = saved;
            }
        }
    }
    best
}

/// Parse common CLI flags: `--execs N --max-secs S --seed K --corpus DIR --crash-dir DIR --json PATH`.
#[derive(Clone, Debug)]
pub struct FuzzConfig {
    pub execs: u64,
    pub max_secs: u64,
    pub seed: u64,
    pub corpus_dir: Option<String>,
    pub crash_dir: String,
    pub json_out: Option<String>,
}

impl FuzzConfig {
    pub fn from_args(default_execs: u64, default_secs: u64, default_seed: u64) -> Self {
        let mut cfg = Self {
            execs: default_execs,
            max_secs: default_secs,
            seed: default_seed,
            corpus_dir: None,
            crash_dir: "crashes".to_string(),
            json_out: None,
        };
        let args: Vec<String> = std::env::args().collect();
        let mut i = 1;
        while i < args.len() {
            match args[i].as_str() {
                "--execs" if i + 1 < args.len() => {
                    cfg.execs = args[i + 1].parse().expect("invalid --execs");
                    i += 2;
                }
                "--max-secs" if i + 1 < args.len() => {
                    cfg.max_secs = args[i + 1].parse().expect("invalid --max-secs");
                    i += 2;
                }
                "--seed" if i + 1 < args.len() => {
                    cfg.seed = args[i + 1].parse().expect("invalid --seed");
                    i += 2;
                }
                "--corpus" if i + 1 < args.len() => {
                    cfg.corpus_dir = Some(args[i + 1].clone());
                    i += 2;
                }
                "--crash-dir" if i + 1 < args.len() => {
                    cfg.crash_dir = args[i + 1].clone();
                    i += 2;
                }
                "--json" if i + 1 < args.len() => {
                    cfg.json_out = Some(args[i + 1].clone());
                    i += 2;
                }
                other => {
                    panic!("unknown argument: {other}");
                }
            }
        }
        cfg
    }
}

pub fn load_corpus(dir: Option<&str>) -> Vec<(String, Vec<u8>)> {
    let Some(dir) = dir else {
        return Vec::new();
    };
    let path = Path::new(dir);
    let Ok(entries) = fs::read_dir(path) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_file() {
            if let Ok(bytes) = fs::read(&p) {
                let name = p
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("seed")
                    .to_string();
                out.push((name, bytes));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

pub fn save_crash(crash_dir: &str, name: &str, bytes: &[u8]) -> std::io::Result<String> {
    fs::create_dir_all(crash_dir)?;
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let path = format!("{crash_dir}/{name}-{ts}.bin");
    fs::write(&path, bytes)?;
    Ok(path)
}
