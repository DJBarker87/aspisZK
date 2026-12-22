# Program-ID binding in the deployed V2-PIN-5 devnet verifier

The Aspis V2-PIN-5 verifier deployed on Solana devnet at `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp` has SHA-256 `99c17c09f9978f041f5b4127c73822293c29ec8fbf57059a2ee6c4e3a5273702`, whereas the canonical pinned binary recorded in [V2-PIN-5.md](V2-PIN-5.md) has SHA-256 `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`. Both binaries measure `1,761,064` bytes. On 22 December 2026 we dumped the deployed program from `https://api.devnet.solana.com`, rebuilt the canonical `V2-PIN-5` ELF from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` on `BUILD_HOST`, and compared every byte. The two binaries differ in exactly `128` bytes at file offsets `[0xf0, 0x170)` inside `.rodata`. Those `128` bytes are the four 32-byte static slots holding the Pool and Registry program addresses; zero bytes differ in `.text`, the ELF headers, the program headers, `.shstrtab`, or the remainder of `.rodata`.

Target not yet established. The overall Aspis V2 objective of more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units per single-transaction verification and settlement still requires completing the remaining `V2-PIN-5` formal-proof ports and proving correspondence across the Rust source, the sBPFv3 compiler output, and the Solana runtime boundary (see [V2-PIN-5.md](V2-PIN-5.md) and [DEVNET5.md](DEVNET5.md)). This note establishes the exact byte-level relation between the canonical and deployed verifier binaries and confirms that the `V2-PIN-5` Aeneas translation keeps the embedded program addresses opaque.

All binary hashes, byte offsets, section bounds, symbol addresses, timings, and memory figures below are **measured** on `BUILD_HOST` or from the public devnet RPC endpoint.

## 1. How program IDs enter the verifier build

In the reconstructed `V2-PIN-5` source tree, `programs/r1-cost-probe/src/deployment_ids.rs` defines a `const fn deployment_id(value: Option<&str>, default: [u8; 32]) -> [u8; 32]` that decodes a base58-encoded 32-byte address at compile time or returns `default` when `value` is `None`. Two adapter modules instantiate this helper with `option_env!("ASPIS_R1_POOL_PROGRAM_ID")` (default `[0x41; 32]`, base58 `5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx`) and `option_env!("ASPIS_R1_REGISTRY_PROGRAM_ID")` (default `[0x44; 32]`, base58 `5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5`):

- `programs/r1-cost-probe/src/r1_pool_adapter.rs:79-86` declares `AUDIT_POOL_PROGRAM` in `#[link_section = ".rodata.aspis_pool_program_id"]` and `AUDIT_REGISTRY_PROGRAM` in `#[link_section = ".rodata.aspis_registry_program_id"]`.
- `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs:69-76` declares `AUDIT_POOL_PROGRAM_W24` and `AUDIT_REGISTRY_PROGRAM_W24` without `#[link_section]` attributes. Even without those section attributes, the sBPFv3 linker places all four 32-byte statics contiguously at `.rodata+0x08` through `.rodata+0x87`.

Each module reads its two statics through `*core::hint::black_box(&...)` inside `pool_program_id()` and `registry_program_id()` (`r1_pool_adapter.rs:89-96`, `r1_pool_adapter_w24.rs:79-86`). Passing the static address through `black_box` prevents LLVM from folding the 32-byte values into `.text` instruction immediates, so substituting the deployment addresses changes only `.rodata` data bytes while leaving every `.text` instruction unchanged. No other file in `programs/r1-cost-probe/`, `crates/aspis-r1-cost-probe/`, `crates/aspis-statement/`, or `crates/aspis-core/` reads `ASPIS_R1_POOL_PROGRAM_ID` or `ASPIS_R1_REGISTRY_PROGRAM_ID`.

Neither `docs/v2-128/devnet5/run_devnet5.py` nor `docs/v2-128/ops/deploy_v2.py` invokes `cargo-build-sbf`. Both scripts accept a prebuilt ELF path via `--verifier-so`, check that the ELF header reports `e_flags == 0x3`, record the ELF SHA-256, and upload the supplied bytes. As recorded in [DEVNET5.md](DEVNET5.md), the operator built the canonical ELF with both environment variables unset and then ran an incremental rebuild with `ASPIS_R1_POOL_PROGRAM_ID` set to the devnet Pool address (`E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`) and `ASPIS_R1_REGISTRY_PROGRAM_ID` set to the devnet Registry address (`9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`) before invoking `run_devnet5.py`.

## 2. Byte-for-byte diff between canonical and devnet ELFs

We dumped `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp` via `solana -u https://api.devnet.solana.com program dump`, reconstructed a clean `V2-PIN-5` verifier-pool tree with `bash docs/v2-128/pin5/prepare_v2_pin5.sh`, and built `programs/r1-cost-probe/Cargo.toml` with `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3 --offline --features aspis -- --locked -j 3`) inside a `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope with both program-ID environment variables unset. The canonical build finished in `43.45` s (`636,500` KiB peak RSS, `0` swaps, exit `0`) and produced `1,761,064` bytes with SHA-256 `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`, matching `pin5/pin5-elf.tsv`.

In the canonical ELF (`readelf -SW`), `.rodata` sits at virtual address `0x0`, file offset `0xe8`, size `0xb1d8` (`[0x0000e8, 0x00b2c0)`), and `.text` sits at virtual address `0x100000000`, file offset `0xb2c0`, size `0x1a2b48` (`[0x00b2c0, 0x1ade08)`). Comparing the canonical ELF against the devnet dump yields `128` differing bytes in a single contiguous range `[0xf0, 0x170)` (decimal `240..367` inclusive). Matching virtual addresses from `readelf -sW` on the unstripped release ELF (`sbf-target/sbpfv3-solana-solana/release/aspis_r1_cost_probe_program.so`) identifies the four 32-byte slots exactly:

| File range (`.rodata` offset) | Unstripped symbol | Canonical 32 bytes (placeholder) | Deployed 32 bytes (devnet ID) |
|---|---|---|---|
| `[0x00f0, 0x0110)` (`+0x08`) | `r1_pool_adapter::AUDIT_POOL_PROGRAM` | `41` repeated `32` times (`5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx`) | `c2ff43486894119d4c84edf60220c7dab5e3da8c9f6c92048ab457e7963e2a23` (`E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`) |
| `[0x0110, 0x0130)` (`+0x28`) | `r1_pool_adapter::AUDIT_REGISTRY_PROGRAM` | `44` repeated `32` times (`5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5`) | `7f06c6679574ded3fb9886bcfc536a4139b8d618124eeb18354dbcecf78f7cc6` (`9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`) |
| `[0x0130, 0x0150)` (`+0x48`) | `r1_pool_adapter_w24::AUDIT_POOL_PROGRAM_W24` | `41` repeated `32` times (`5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx`) | `c2ff43486894119d4c84edf60220c7dab5e3da8c9f6c92048ab457e7963e2a23` (`E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`) |
| `[0x0150, 0x0170)` (`+0x68`) | `r1_pool_adapter_w24::AUDIT_REGISTRY_PROGRAM_W24` | `44` repeated `32` times (`5bV6jUfhDHCQVA1WfKBUnXUsboJgoKgkzkKcxr3joew5`) | `7f06c6679574ded3fb9886bcfc536a4139b8d618124eeb18354dbcecf78f7cc6` (`9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`) |

No other byte differs anywhere in the `1,761,064`-byte file. The byte immediately before the first slot (`0xe8..0xef`) is eight zero bytes, and the bytes immediately following the fourth slot (`0x170..0x179`) start the string `src/lib.rs`. The deployed verifier contains zero occurrences of `0x41 * 32`, zero occurrences of `0x44 * 32`, and zero occurrences of the verifier or upload program IDs.

As a second check on the same clean build tree, we exported `ASPIS_R1_POOL_PROGRAM_ID=E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e` and `ASPIS_R1_REGISTRY_PROGRAM_ID=9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP` and ran an incremental `cargo-build-sbf` rebuild under the same `6G/8G` scope (`1.53` s, `216,132` KiB peak RSS, `0` swaps, exit `0`). The rebuilt ELF matched the dumped devnet binary bit for bit (`99c17c09f9978f041f5b4127c73822293c29ec8fbf57059a2ee6c4e3a5273702`).

## 3. Opaque treatment in the V2-PIN-5 Lean translation

The extraction script `docs/v2-128/pin5/emit_v2_pin5.sh:62-65` passes `--opaque` to Charon for all four program-ID accessors (`crate::r1_pool_adapter::pool_program_id`, `crate::r1_pool_adapter::registry_program_id`, `crate::r1_pool_adapter_w24::pool_program_id`, and `crate::r1_pool_adapter_w24::registry_program_id`) and unsets both environment variables at line `144`. Inspecting the pinned `AspisV2/FunsExternal_Template.lean` (`55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181`, lines `353-367`) confirms that Aeneas emits four opaque axioms with no byte values attached:

- `axiom r1_pool_adapter_w24.registry_program_id : Result (Array Std.U8 32#usize)`
- `axiom r1_pool_adapter_w24.pool_program_id : Result (Array Std.U8 32#usize)`
- `axiom r1_pool_adapter.registry_program_id : Result (Array Std.U8 32#usize)`
- `axiom r1_pool_adapter.pool_program_id : Result (Array Std.U8 32#usize)`

Inspecting the pinned `AspisV2/Funs.lean` (`323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`) confirms zero definitions of `deployment_id`, `AUDIT_POOL_PROGRAM*`, `AUDIT_REGISTRY_PROGRAM*`, or `ASPIS_R1_*`, and six call sites referring solely to those four axioms: lines `51070` and `51085` inside `r1_pool_adapter_w24.authenticate_registry_w24`, line `51849` inside `r1_pool_adapter_w24.process_w24`, lines `53325` and `53340` inside `r1_pool_adapter.owned.authenticate_invariant_release_registry`, and line `55284` inside `r1_pool_adapter.owned.stage2_owned_borrowed`. In the Pool composition layer (`docs/v2-128/funds5p/Pin3VerifierCpi.lean:224`), the hypothesis reads `r1_pool_adapter_w24.pool_program_id = Result.ok poolId` for an arbitrary `poolId` rather than pinning a placeholder array. Consequently, the `V2-PIN-5` Lean proofs over `AspisV2/Funs.lean` (`323ccaad`) cover the ID-bound devnet binary identically to the canonical binary apart from the four 32-byte `.rodata` addresses, subject to the separate open obligation connecting the Lean translation to compiled sBPFv3 machine code.

## 4. Reproducible check script

`docs/v2-128/devnet5/check_id_binding.sh` automates the full check from a clean `V2-PIN-5` source tree without deploying or sending transactions:

```bash
bash docs/v2-128/devnet5/check_id_binding.sh
```

By default the script dumps `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp` from `https://api.devnet.solana.com`, reconstructs the `V2-PIN-5` tree through `pin5/prepare_v2_pin5.sh`, builds the canonical ELF in a `6G/8G` `systemd-run --user --scope` with both program-ID environment variables unset, verifies the canonical hash against `pin5/pin5-elf.tsv`, parses `.rodata`, `.text`, and the four static symbols from `readelf`, fails on any byte difference outside those four 32-byte `.rodata` slots or any difference inside `.text`, and runs the incremental ID-bound rebuild requiring bit-for-bit equality with the dumped binary. Passing `--dumped-elf <PATH>` runs the same comparison against a locally saved dump, and `--verifier`, `--pool`, `--registry`, and `--rpc-url` override the devnet defaults.

We verified `bash -n docs/v2-128/devnet5/check_id_binding.sh`, ran the embedded Python verification block on the measured canonical, unstripped, and devnet binaries on `BUILD_HOST` (passing with `128` differing bytes across the four `.rodata` slots and `0` differing `.text` bytes), and tested a one-byte flip at file offset `0xb2c0` inside `.text` (rejected with non-zero exit status reporting both the unexpected range `[0xb2c0, 0xb2c1)` and `1` differing `.text` byte). After collecting these measurements we deleted our temporary build directory on `BUILD_HOST`.

## 5. Where this comes from

All findings live on branch `v2-128-idbind` in `docs/v2-128/IDBIND.md` and `docs/v2-128/devnet5/check_id_binding.sh`, anchored to `V2-PIN-5` (`docs/v2-128/V2-PIN-5.md`), the devnet deployment record (`docs/v2-128/DEVNET5.md`), base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, and `AspisV2/Funs.lean` (`323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`).
