# What I assume in Aspis V2

Every assumption used by the Aspis V2 formal proofs and deployment pipeline is collected on this page. Standard cryptographic primitives are separated from Solana runtime contracts, Rust standard-library contracts, witness-only liveness conditions, and the compiler and translator toolchain.

## Cryptographic assumptions

I model SHA-256 as a single classical random oracle across the Fiat-Shamir transcript, the three 21-level binary Merkle commitment trees, and the prover's private expansion streams. Every fresh byte string receives an independent uniform 256-bit digest, and repeated queries return the original digest. Collision and target-binding security sit at the standard `2^128` SHA-256 birthday scale.

Inside the payment circuit and pool Merkle forest, Aspis V2 uses the standard 128-bit instance of Plonky3 0.6.1 Poseidon2 over M31 (`p = 2^31 - 1`, width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, and 10-limb 40-byte digests; [`poseidon24.rs`](../../crates/aspis-statement/src/poseidon24.rs#L187-L397)). For historical note conservation, redirect resistance, and Faerie Gold salt uniqueness, I assume standard 128-bit security for this fixed permutation across the protocol's hash interfaces. Distinct valid inputs are assumed not to collide under owner-key hashing (`0x4153_0001`), nullifier derivation (`0x4153_0002`), note commitment (`0x4153_0003`), internal Merkle node compression (`0x4153_1005`), or the three-branch derived salt family covering on-chain deposits (`0x4153_0006`) and parallel circuit output squeezes (`0x4153_0007` and `0x4153_0008`). Under explicit second-slot occupancy, pair leaves use domain tweak `0x4153_1006` with the occupancy bit in lane 22. Because every accepted spend opens the selected 10-limb child as a valid `note_commitment_24` sponge output, UTXO note conservation assumes collision resistance (`PairLeafCR`) and zero-preimage resistance (`PairLeafZeroPreimage`) restricted to pairs that carry a valid note opening for at least one child ([`Occupancy.lean`](funds10/Occupancy.lean#L27-L33), [pair-leaf occupancy analysis](SENTINEL.md)). In the composed redirect-resistance theorem ([`Security.lean`](compose/Security.lean#L133-L138)), recovering a uniform spending key from a public owner digest or distinguishing the joint owner, nullifier, and derived-salt interface from random is bounded at the 128-bit design level (`min(1, v / 2^128)` at work `v`).

When wallet keys are derived from a master seed, the redirect-resistance transfer assumes HKDF-SHA256 acts as a PRF across four domain-separated derivations with distinguishing loss at most `4(t + q) / 2^128` at work `t` and `q` queries ([`Withdrawal.lean`](compose/Withdrawal.lean#L89-L95)). The privacy theorems assume fresh, independent uniform 32-byte master seeds from the platform entropy source (`getrandom::fill` natively or `crypto.getRandomValues` in browsers; [`CSPRNGUniform`](multirho/Aborts.lean#L138-L144)), and the redirect-resistance theorems assume independent uniform wallet spending keys ([`WalletKeysIndependentUniform`](redirect2/Bound.lean#L39-L44)). Network metadata outside the proof transcript, such as a user identifying themselves to a relayer over the network, sits outside the cryptographic experiment.

## Owner-adopted Solana runtime and cross-crate contracts

The Pool accounting, custody, and composed security theorems model Solana's execution environment through explicit runtime contracts passed as theorem hypotheses rather than unstated axioms. Every contract in the table below is an owner-adopted runtime or cross-crate specification.

| Contract | What it specifies | Lean definition |
| --- | --- | --- |
| `AdoptedV1SdkRows24` | System program ID distinct from Pool; `Pubkey::eq` decides Lean equality; `Pubkey::to_bytes` and `Pubkey::new_from_array` form a 32-byte bijection; `try_borrow_data`, `Ref::deref`, `data_len`, `lamports`, and `data_is_empty` agree with the physical account cells; `AccountInfo::clone` preserves the account. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L95-L154), [`L282-L293`](funds2/RuntimeRows24.lean#L282-L293) |
| `PreprocessFeePayerOwnerRow24`, `FailedTransactionRollbackRow24` | Fee-payer preprocessing and failed-transaction rollback leave every account owner and data byte fixed, and change lamports only on system-owned accounts. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L200-L231) |
| `AtomPoolOwnerWriteRow24` | Non-Pool instructions preserve owners and data bytes on Pool-owned accounts and never decrease their lamports. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L213-L219) |
| `ClusterRentMinRow24` | The cluster `Rent` sysvar satisfies rent-exemption monotonicity against `minimum_balance`. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L236-L244) |
| `WriteAccountDataEffect24`, `WriteRootPageEffectLink24` | Bounded in-place account writes splice the written bytes at `[start, stop)`, preserving owner, lamports, length, and every other account. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L161-L173), [`NativePoolHandlers24.lean`](funds4/NativePoolHandlers24.lean#L1012) |
| `TransferLamportsEffect24` | Native lamport transfer between distinct accounts debits the source and credits the destination by the exact amount without overflow, preserving owners, data, and other accounts. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L181-L193) |
| `SignedCopyCpiReadbackRow24`, `SignedCopyOwnerAndAccountReadbackRow24`, guarded `SignedReadback` | Signed CPI helpers return the immediate post-CPI physical account state; for `ASQ2` SPL settlement, `SignedReadback` additionally enforces distinct keys, writable metadata, and non-executable target accounts. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L250-L267), [`Custody.lean`](funds10/Custody.lean#L114-L120) |
| `UnsignedCopyTwoCallReadbackProposed24` | Adopted strictly for `AS2D` deposits: on an unsigned deposit CPI with distinct keys and writable metadata, the second returned copy equals the immediate post-call vault state. | [`PrepVault.lean`](funds5p/PrepVault.lean#L2163) |
| `StdBoxArrayFromVec8Preserve24` | Converting a `Vec<T>` via `into_boxed_slice` and `Box<[T; 8]>::try_from` preserves the element sequence. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L272-L276) |
| `JointExternalAgreement24` | The ten identical-signature SDK and standard-library functions duplicated across the `AspisV2Pool` and `AspisV2` translations (`Ref::deref`, `from_utf8`, `Hash::to_bytes`, `set_return_data`, `Pubkey::eq`, `Pubkey::as_ref`, `Pubkey::new_from_array`, `Pubkey::to_bytes`, `bpf_loader_upgradeable::id`, and `hashv`) have identical interpretations in both crates. | [`Joint.lean`](funds10/Joint.lean#L12-L38) |

For token pools, custody relies on the Solana legacy SPL Token program executing checked transfers as specified, and the accounting proofs cover native SOL and legacy SPL vaults.

## Named library contracts in the verifier and prover refinements

In the pure pointwise verifier equivalence and soundness theorems ([`TopIff.lean`](refine/iff/TopIff.lean#L120-L128)), the only standard-library assumption is `VerifierAllocations` ([`Allocation.lean`](refine/Allocation.lean#L15-L18), [`RevFormat.lean`](refine/rev/RevFormat.lean#L109-L112)), which states that `Vec::try_reserve_exact` succeeds and preserves empty vectors at the three exact verifier sizes of 120, 64, and 60 quintic field elements. The host-dispatch wrappers additionally assume that `solana_sha256_hasher::hashv` and `Hash::to_bytes` compute the modelled hash function (`SHA H`).

In the translated prover refinement ([`Contracts7.lean`](prover7/Contracts7.lean#L39-L97), [`Contracts8.lean`](prover8/Contracts8.lean#L16-L37), [`Contracts11.lean`](prover11/Contracts11.lean#L13-L28)), Lean uses eighteen named library contracts.

| Group | Contracts | What they specify |
| --- | --- | --- |
| Hashing (2) | `FastSHA`, `HostHashvIsSha256` | `speed_kernels::sha256_fast::sha256` matches the oracle on a byte slice, and `aspis_prover::host_hashv` hashes concatenated slices in order. |
| Sorting and deduplication (4) | `Sort32`, `SliceSortUnstableU16Spec`, `Dedup32`, `VecDedupSpec` | `slice::sort_unstable` terminates with a nondecreasing permutation at `u32` and `u16`, and `Vec::dedup` keeps one element per consecutive run in order at `u32` and `u16`. |
| Bit reversal, comparisons, and iteration (5) | `Reverse32`, `Reverse8`, `ArrayLess`, `Contains`, `IteratorAnySpec` | Exact `u32::reverse_bits` and `u8::reverse_bits`, lexicographic comparison on `[u64; 4]`, half-open `Range<usize>::contains`, and short-circuit `Iterator::any`. |
| Collections, memory, and results (7) | `FreshInsert`, `Zeroizing`, `Box27`, `Reserve`, `Truncate`, `Clear`, `IsErr` | Fresh `BTreeSet::insert` on an empty set, `zeroize::Zeroizing` wrap, deref, `as_ref`, and wipe, 27-column `Vec::into_boxed_slice` and `Box<[T; 27]>::try_from`, bounded `Vec::try_reserve_exact` on the five V2-PIN-5 prover element types (`u32`/`M31`, `Point<M31>`, `PoolV1PairCopyRowLinkV1`, `Quintic`, and `[u8; 32]`) when `(v.len() + n) * size_of::<T>() ≤ 2^18` bytes (`262,144` bytes, well below `isize::MAX` on `wasm32`) without altering contents ([RESERVE.md](RESERVE.md)), `Vec::truncate`, `Vec::clear`, and `Result::is_err`. |

Lean proves in [the pure reference implementation](prover11/Contracts11.lean#L72-L81) (`V2.Prover11.reference_ok`) that all eighteen contracts are jointly satisfiable for any oracle. For WebAssembly SIMD proving in the browser wallet, the accelerated SIMD SHA-256 kernels are assumed to agree with scalar SHA-256 on valid inputs (`BrowserSha256Equiv`).

## Witness-only liveness rows

A program that always fails or runs out of memory trivially satisfies soundness and custody, so demonstrating a concrete accepting execution requires liveness assumptions that security theorems never use. The non-vacuity witnesses for the recorded withdrawal ([`compose/NonVacuity.lean`](compose/NonVacuity.lean#L21-L82), [the recorded withdrawal witness](compose5/Withdrawal.lean#L32-L54)) use four witness-only liveness assumptions:

- `stackHeightLivenessRow`, stating that a top-level Pool invocation observes stack height `1`, matching `TRANSACTION_LEVEL_STACK_HEIGHT`;
- `clearReturnDataLivenessRow`, stating that clearing zero bytes of return data at Pool entry succeeds;
- `sysvarLivenessRow`, stating that reading the `Clock` and `Rent` sysvars succeeds with the recorded slot and rent parameters;
- opaque `Rc`, `RefCell`, and `Ref` handle projections matching the recorded entry bytes alongside successful execution of the four concrete external calls on that withdrawal (marker creation, two checked SPL transfers, the 888-byte verifier CPI return, and the four lane, root-page, and marker writes).

Both [the composition isolation probe](compose/Isolation.lean) and [the witness isolation probe](compose5/Isolation.lean) check the security statements before importing any witness module, confirming that no witness-only liveness row enters any security theorem.

## Toolchain boundary

I rely on the Lean 4 (`4.36.0-rc2`) kernel and its three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). In the clean replay of all 1,758 modules, every active headline theorem passes `#print axioms` against [`replay/ALLOWLIST.tsv`](replay/ALLOWLIST.tsv) with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler` ([the clean Lean replay](REPLAY5.md)). Running `#check` on a theorem shows every hypothesis passed as a parameter, and running `#print axioms` shows the logical axioms and opaque external declarations referenced by the proof.

I rely on Charon (`0.1.315` with `rustc nightly-2026-09-17`) and Aeneas (`0d21a9ec`) to preserve Rust semantics when translating the verifier (`AspisV2`), pool (`AspisV2Pool`), and prover (`AspisV2Prover`) crates into Lean 4. External Rust functions that Charon leaves opaque (such as `solana_sha256_hasher::hashv`, `Vec::try_reserve_exact`, `getrandom::fill`, and Solana CPI wrappers) are enumerated in [`replay/ALLOWLIST.tsv`](replay/ALLOWLIST.tsv) and constrained by the runtime and library contracts above.

I rely on `rustc` (`1.94.1`), Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`), the sBPF v3 loader, and the Agave runtime to compile and execute the on-chain binaries faithfully. Both SBF v3 program binaries (`aspis_r1_cost_probe_program.so` at 1,761,064 bytes and `aspis_pool.so` at 505,272 bytes) and all twelve emitted Lean modules rebuild byte-identically from the unified workspace crates ([the relocated workspace record](V2-PIN-5R.md), [the unified workspace record](V2-PIN-5R2.md)).
