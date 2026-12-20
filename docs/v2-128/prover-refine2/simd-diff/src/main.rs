//! Differential harness for the pinned SHA-256 kernels of speed_kernels.rs.
//!
//! The same source is compiled twice: for x86_64 (the `cfg(not(wasm32+simd128))`
//! host fallback, the code that AspisV2Prover/Funs.lean extracts) and for
//! wasm32-wasip1 with `+simd128` (the browser 4-lane kernel). Each build reads the
//! case file named by argv[1] and writes one hex line per case to argv[2].
//! `kernel.rs` is produced by gen_kernel.py from the pinned file, unmodified.
//!
//! Case lines (all integers decimal, byte strings hex):
//!   c1 TAG SEED START N LEAVES     hash_c1_leaves_batch        (512-byte leaves)
//!   c2 TAG SEED START N LEAVES     hash_c2_leaves_batch        (160-byte leaves)
//!   fa SEED START N LEAVES         hash_folded_active_batch    (80-byte leaves)
//!   fi SEED START N                hash_folded_inactive_batch
//!   ga SEED START N LEAVES         hash_folded_active_g_batch  (160-byte leaves)
//!   gi SEED START N                hash_folded_inactive_g_batch
//!   rb NEXT BUF                    reduce_binary_level_inplace (prints buf[0..NEXT])
//!   r4 NEXT BUF                    reduce_4ary_level_inplace   (prints buf[0..NEXT])
//!   rs ARITY KEEP BUF              reduce_subtree_root_fast    (prints the root)
//!   ms                             inactive_folded_midstate, inactive_folded_g_midstate
mod kernel;

use std::io::Write;

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0);
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn hex(out: &mut String, b: &[u8]) {
    const D: &[u8; 16] = b"0123456789abcdef";
    for x in b {
        out.push(D[(x >> 4) as usize] as char);
        out.push(D[(x & 15) as usize] as char);
    }
}

fn seed(s: &str) -> [u8; 32] {
    unhex(s).try_into().unwrap()
}

fn blocks(buf: &[u8]) -> Vec<[u8; 32]> {
    buf.chunks_exact(32).map(|c| c.try_into().unwrap()).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let input = std::fs::read_to_string(&args[1]).unwrap();
    let mut f = std::io::BufWriter::new(std::fs::File::create(&args[2]).unwrap());
    let mut line_out = String::new();
    for line in input.lines() {
        let t: Vec<&str> = line.split(' ').collect();
        line_out.clear();
        match t[0] {
            "c1" | "c2" => {
                let tag: u8 = t[1].parse().unwrap();
                let sd = seed(t[2]);
                let start: usize = t[3].parse().unwrap();
                let n: usize = t[4].parse().unwrap();
                let leaves = unhex(t[5]);
                let mut out = vec![[0u8; 32]; n];
                if t[0] == "c1" {
                    assert_eq!(leaves.len(), n * kernel::C1_LEAF_BYTES_K);
                    kernel::hash_c1_leaves_batch(tag, &sd, start, &leaves, &mut out);
                } else {
                    assert_eq!(leaves.len(), n * kernel::C2_LEAF_BYTES_K);
                    kernel::hash_c2_leaves_batch(tag, &sd, start, &leaves, &mut out);
                }
                for d in &out {
                    hex(&mut line_out, d);
                }
            }
            "fa" | "ga" => {
                let sd = seed(t[1]);
                let start: usize = t[2].parse().unwrap();
                let n: usize = t[3].parse().unwrap();
                let leaves = unhex(t[4]);
                let mut out = vec![[0u8; 32]; n];
                if t[0] == "fa" {
                    assert_eq!(leaves.len(), n * kernel::FOLDED_LEAF_BYTES_K);
                    kernel::hash_folded_active_batch(&sd, start, &leaves, &mut out);
                } else {
                    assert_eq!(leaves.len(), n * kernel::FOLDED_G_LEAF_BYTES_K);
                    kernel::hash_folded_active_g_batch(&sd, start, &leaves, &mut out);
                }
                for d in &out {
                    hex(&mut line_out, d);
                }
            }
            "fi" | "gi" => {
                let sd = seed(t[1]);
                let start: usize = t[2].parse().unwrap();
                let n: usize = t[3].parse().unwrap();
                let mut out = vec![[0u8; 32]; n];
                if t[0] == "fi" {
                    kernel::hash_folded_inactive_batch(&sd, start, &mut out);
                } else {
                    kernel::hash_folded_inactive_g_batch(&sd, start, &mut out);
                }
                for d in &out {
                    hex(&mut line_out, d);
                }
            }
            "rb" | "r4" => {
                let next: usize = t[1].parse().unwrap();
                let mut buf = blocks(&unhex(t[2]));
                if t[0] == "rb" {
                    assert_eq!(buf.len(), 2 * next);
                    kernel::reduce_binary_level_inplace(&mut buf, next);
                } else {
                    assert_eq!(buf.len(), 4 * next);
                    kernel::reduce_4ary_level_inplace(&mut buf, next);
                }
                for d in &buf[..next] {
                    hex(&mut line_out, d);
                }
            }
            "rs" => {
                let arity: usize = t[1].parse().unwrap();
                let keep: usize = t[2].parse().unwrap();
                let mut buf = blocks(&unhex(t[3]));
                assert_eq!(buf.len(), arity.pow(keep as u32));
                let root = kernel::reduce_subtree_root_fast(&mut buf, arity, keep);
                hex(&mut line_out, &root);
            }
            "ms" => {
                for w in kernel::inactive_folded_midstate()
                    .iter()
                    .chain(kernel::inactive_folded_g_midstate().iter())
                {
                    hex(&mut line_out, &w.to_be_bytes());
                }
            }
            other => panic!("unknown case {other}"),
        }
        line_out.push('\n');
        f.write_all(line_out.as_bytes()).unwrap();
    }
    f.flush().unwrap();
    let simd = cfg!(all(target_arch = "wasm32", target_feature = "simd128"));
    eprintln!("kernel={} cases={}", if simd { "wasm32-simd128" } else { "host-fallback" }, input.lines().count());
}
