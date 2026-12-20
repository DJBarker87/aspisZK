#!/usr/bin/env python3
"""Prover-only fresh-seed overlay for Aspis V2 (ZK128.md change 1).

Applies on top of the frozen design-of-record workspace produced by
`prepare_v2_record.sh`. Leaves the verifier, wire format, transcript,
statement, core field arithmetic, and on-chain programs untouched.

Changes:
1. Adds `dep:getrandom` to the `prover` feature and defines an explicit
   test-only feature `deterministic-test-seed = []` in
   `crates/aspis-r1-cost-probe/Cargo.toml`.
2. Adds compile-time guards in `crates/aspis-r1-cost-probe/src/lib.rs`
   forbidding `deterministic-test-seed` on `wasm32`, `solana`, and
   non-`prover` builds (including verifier-only `program-build` targets such
   as `programs/r1-cost-probe`). On native hosts, the crate's `aspis` feature
   enables `program-build` alongside `prover` for host test harnesses, so
   `deterministic-test-seed` is allowed only when explicitly requested in a
   native host `prover` test build.
3. Replaces the production prover entrypoints in
   `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` with CSPRNG-seeded
   `prove_f5w24_with_ranks` / `prove_f5w24` backed by `getrandom::fill`
   (returning `Error::Entropy` on RNG failure), and gates the deterministic
   fixture entrypoints strictly behind
   `#[cfg(all(feature = "deterministic-test-seed", not(target_arch = "wasm32"), not(target_os = "solana")))]`.
4. Wires `speed_wasm_lib.rs` and `speed_chrome_worker.js` to
   `crypto.getRandomValues` via an imported `env.host_getrandom` host call
   (copying from a non-shared `Uint8Array` into `SharedArrayBuffer`, catching
   any thrown exception to return `-1`, and wiping the temporary in `finally`),
   and updates `speed_bench.rs` and `v2_record_fixture.rs` to call the
   production CSPRNG prover.
"""

from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    text = path.read_text()
    count = text.count(old)
    assert count == 1, f"{label}: expected 1 match in {path}, found {count}"
    path.write_text(text.replace(old, new, 1))


def patch_cargo_toml(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/Cargo.toml"
    old = 'prover = ["private-leaf-salts", "dep:aspis-prover", "dep:serde_json", "dep:sha2"]'
    new = (
        'prover = ["private-leaf-salts", "dep:aspis-prover", "dep:serde_json", "dep:sha2", "dep:getrandom"]\n'
        '# Opt-in test-only deterministic seeding for native host fixture harnesses.\n'
        '# Never enabled by default, by `prover`, by `aspis`, or by program crates;\n'
        '# compile-time guarded off on `wasm32`, `solana`, and non-`prover` builds\n'
        '# (including verifier-only `program-build` targets).\n'
        'deterministic-test-seed = []'
    )
    replace_once(p, old, new, "Cargo.toml prover + deterministic-test-seed")


def patch_lib_rs(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/lib.rs"
    text = p.read_text()
    guard = (
        '\n#[cfg(all(feature = "deterministic-test-seed", target_arch = "wasm32"))]\n'
        'compile_error!("`deterministic-test-seed` is test-only and cannot be enabled on wasm32/browser builds");\n'
        '#[cfg(all(feature = "deterministic-test-seed", target_os = "solana"))]\n'
        'compile_error!("`deterministic-test-seed` is test-only and cannot be enabled on Solana SBF builds");\n'
        '#[cfg(all(feature = "deterministic-test-seed", not(feature = "prover")))]\n'
        'compile_error!("`deterministic-test-seed` is test-only and requires the native `prover` feature");\n'
    )
    assert "deterministic-test-seed" not in text, "lib.rs already patched"
    p.write_text(text + guard)


def patch_prover_rs(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    old = '''/// Complete native-F5 fixture prover with active F-linear rank guard and deterministic retry.
pub fn prove_f5w24_fixture_with_ranks(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 3], u8), Error> {
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let hash = LegacyHashFn(raw_hash);
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    for attempt in 0..MAX_ATTEMPTS {
        let seed = if attempt == 0 {
            *fixture_seed
        } else {
            raw_hash(&[b"UNPROVED:V2:F5W24:RETRY", fixture_seed, &[attempt]])
        };
        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, raw_hash, &seed) {
            Ok((proof, ranks)) => return Ok((proof, ranks, attempt)),
            Err(Error::Rejected) => continue,
            Err(e) => return Err(e),
        }
    }
    Err(Error::AttemptsExhausted)
}

pub fn prove_f5w24_fixture(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<Vec<u8>, Error> {
    prove_f5w24_fixture_with_ranks(public, trace, variant, raw_hash, fixture_seed).map(|(p, _, _)| p)
}'''

    new = '''fn prove_f5w24_with_master_seed(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
    master_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 3], u8), Error> {
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let hash = LegacyHashFn(raw_hash);
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    for attempt in 0..MAX_ATTEMPTS {
        let seed = if attempt == 0 {
            *master_seed
        } else {
            raw_hash(&[b"UNPROVED:V2:F5W24:RETRY", master_seed, &[attempt]])
        };
        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, raw_hash, &seed) {
            Ok((proof, ranks)) => return Ok((proof, ranks, attempt)),
            Err(Error::Rejected) => continue,
            Err(e) => return Err(e),
        }
    }
    Err(Error::AttemptsExhausted)
}

/// Production native/wasm32 V2 prover: draws a fresh 32-byte master seed from
/// the platform CSPRNG (`getrandom` / `crypto.getRandomValues`) on every call.
pub fn prove_f5w24_with_ranks(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
) -> Result<(Vec<u8>, [usize; 3], u8), Error> {
    let mut master_seed = [0u8; 32];
    getrandom::fill(&mut master_seed).map_err(|_| Error::Entropy)?;
    prove_f5w24_with_master_seed(public, trace, variant, raw_hash, &master_seed)
}

/// Production native/wasm32 V2 prover returning the 65,372-byte proof.
pub fn prove_f5w24(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
) -> Result<Vec<u8>, Error> {
    prove_f5w24_with_ranks(public, trace, variant, raw_hash).map(|(p, _, _)| p)
}

/// Test-only deterministic prover entrypoint gated behind `deterministic-test-seed`.
/// Available only in explicit native host `prover` test builds (rejected at compile
/// time on `wasm32`, `solana`, and non-`prover` builds including verifier-only
/// `program-build` targets; native `aspis` test builds enable `program-build`
/// alongside `prover`).
#[cfg(all(
    feature = "deterministic-test-seed",
    not(target_arch = "wasm32"),
    not(target_os = "solana")
))]
pub fn prove_f5w24_fixture_with_ranks(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 3], u8), Error> {
    prove_f5w24_with_master_seed(public, trace, variant, raw_hash, fixture_seed)
}

#[cfg(all(
    feature = "deterministic-test-seed",
    not(target_arch = "wasm32"),
    not(target_os = "solana")
))]
pub fn prove_f5w24_fixture(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<Vec<u8>, Error> {
    prove_f5w24_fixture_with_ranks(public, trace, variant, raw_hash, fixture_seed).map(|(p, _, _)| p)
}'''

    replace_once(p, old, new, "f5w24_prover.rs production CSPRNG entrypoints")


def patch_v2_record_fixture(path: Path) -> None:
    if not path.exists():
        return
    replace_once(
        path,
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;",
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_ranks;",
        f"{path.name} import",
    )
    replace_once(
        path,
        '    let (proof, joint_ranks, attempt) =\n'
        '        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])\n'
        '            .expect("prove_f5w24_fixture_with_ranks failed");',
        '    let (proof, joint_ranks, attempt) =\n'
        '        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH)\n'
        '            .expect("prove_f5w24_with_ranks failed");',
        f"{path.name} prove call",
    )


def patch_speed_bench(path: Path) -> None:
    if not path.exists():
        return
    replace_once(
        path,
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;",
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_ranks;",
        f"{path.name} import",
    )
    replace_once(
        path,
        '    let (proof, ranks, attempt) =\n'
        '        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])\n'
        '            .expect("prover failed");',
        '    let (proof, ranks, attempt) =\n'
        '        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH)\n'
        '            .expect("prover failed");',
        f"{path.name} prove call",
    )


def patch_wasm_lib(path: Path) -> None:
    if not path.exists():
        return
    replace_once(
        path,
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;",
        "use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_ranks;",
        f"{path.name} import",
    )
    old_rng = '''#[cfg(target_arch = "wasm32")]
#[no_mangle]
unsafe extern "Rust" fn __getrandom_v03_custom(
    _dest: *mut u8,
    _len: usize,
) -> Result<(), getrandom::Error> {
    Err(getrandom::Error::UNSUPPORTED)
}'''
    new_rng = '''#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "env")]
extern "C" {
    fn host_getrandom(dest: *mut u8, len: usize) -> i32;
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
unsafe extern "Rust" fn __getrandom_v03_custom(
    dest: *mut u8,
    len: usize,
) -> Result<(), getrandom::Error> {
    if len == 0 {
        return Ok(());
    }
    if dest.is_null() {
        return Err(getrandom::Error::UNEXPECTED);
    }
    if host_getrandom(dest, len) == 0 {
        Ok(())
    } else {
        Err(getrandom::Error::UNEXPECTED)
    }
}'''
    replace_once(path, old_rng, new_rng, f"{path.name} custom getrandom host bridge")
    replace_once(
        path,
        "    match prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32]) {",
        "    unsafe {\n        LAST_PROOF.clear();\n        LAST_ATTEMPT = 0;\n    }\n    match prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH) {",
        f"{path.name} prove call",
    )
    replace_once(
        path,
        "        Err(Error::Merkle) => -5,\n        Err(_) => -9,",
        "        Err(Error::Merkle) => -5,\n        Err(Error::Entropy) => -6,\n        Err(_) => -9,",
        f"{path.name} Error::Entropy code",
    )


def patch_chrome_worker(path: Path) -> None:
    if not path.exists():
        return
    old_top = '''let inst = null;
let sharedMem = null;

self.onmessage = async (e) => {
  const msg = e.data;
  try {
    if (msg.role === "coord_init") {
      sharedMem = msg.memory;
      inst = new WebAssembly.Instance(msg.module, { env: { memory: sharedMem } });'''
    new_top = '''let inst = null;
let sharedMem = null;

const hostGetRandom = (ptr, len) => {
  const n = len >>> 0;
  if (n === 0) return 0;
  let tmp = null;
  try {
    if (typeof crypto === "undefined" || typeof crypto.getRandomValues !== "function") {
      return -1;
    }
    // crypto.getRandomValues rejects SharedArrayBuffer views directly; fill a local
    // non-shared Uint8Array in <=65536-byte chunks, copy into linear memory, and wipe.
    tmp = new Uint8Array(n);
    for (let off = 0; off < n; off += 65536) {
      crypto.getRandomValues(tmp.subarray(off, Math.min(off + 65536, n)));
    }
    new Uint8Array(sharedMem.buffer, ptr >>> 0, n).set(tmp);
    return 0;
  } catch (_) {
    return -1;
  } finally {
    if (tmp !== null) {
      tmp.fill(0);
    }
  }
};

self.onmessage = async (e) => {
  const msg = e.data;
  try {
    if (msg.role === "coord_init") {
      sharedMem = msg.memory;
      inst = new WebAssembly.Instance(msg.module, {
        env: { memory: sharedMem, host_getrandom: hostGetRandom },
      });'''
    replace_once(path, old_top, new_top, f"{path.name} coord_init host_getrandom")
    replace_once(
        path,
        '    } else if (msg.role === "helper") {\n'
        '      sharedMem = msg.memory;\n'
        '      inst = new WebAssembly.Instance(msg.module, { env: { memory: sharedMem } });',
        '    } else if (msg.role === "helper") {\n'
        '      sharedMem = msg.memory;\n'
        '      inst = new WebAssembly.Instance(msg.module, {\n'
        '        env: { memory: sharedMem, host_getrandom: hostGetRandom },\n'
        '      });',
        f"{path.name} helper host_getrandom",
    )


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    patch_cargo_toml(root)
    patch_lib_rs(root)
    patch_prover_rs(root)
    patch_v2_record_fixture(root / "crates/aspis-r1-cost-probe/examples/v2_record_fixture.rs")
    patch_v2_record_fixture(root / "v2_record_fixture.rs")
    patch_speed_bench(root / "crates/aspis-r1-cost-probe/examples/speed_bench.rs")
    patch_speed_bench(root / "speed_bench.rs")
    patch_wasm_lib(root / "speed_wasm_lib.rs")
    patch_wasm_lib(root / "speed_wasm_harness/src/lib.rs")
    patch_chrome_worker(root / "speed_chrome_worker.js")
    patch_chrome_worker(root / "domain2_chrome/worker.js")
    print("v2_zkfix_seed.py applied cleanly")


if __name__ == "__main__":
    main()
