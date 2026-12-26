# What I assume in Aspis V2

Every assumption used by the Aspis V2 formal proofs and deployment pipeline is collected on this page. Standard cryptographic primitives are separated from Solana runtime contracts, explicit allocation premises, witness-only liveness conditions, and the compiler and translator toolchain.

## Cryptographic assumptions

I model SHA-256 as a single classical random oracle across the Fiat-Shamir transcript, the three 21-level binary Merkle commitment trees, and the prover's private expansion streams. Every fresh byte string receives an independent uniform 256-bit digest, and repeated queries return the original digest. Collision and target-binding security sit at the standard 128-bit SHA-256 birthday scale.

Inside the payment circuit and pool Merkle forest, Aspis V2 uses the standard 128-bit instance of Plonky3 0.6.1 Poseidon2 over M31 (`p = 2^31 - 1`, width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, and 10-limb 40-byte digests, [`poseidon24.rs`](../../crates/aspis-statement/src/poseidon24.rs#L187-L397)). For historical note conservation, redirect resistance, and Faerie Gold salt uniqueness, I assume standard 128-bit security for this fixed permutation across the protocol's hash interfaces. Distinct valid inputs are assumed not to collide under owner-key hashing (`0x4153_0001`), nullifier derivation (`0x4153_0002`), note commitment (`0x4153_0003`), internal Merkle node compression (`0x4153_1005`), or the three-branch derived salt family covering on-chain deposits (`0x4153_0006`) and parallel circuit output squeezes (`0x4153_0007` and `0x4153_0008`). Under explicit second-slot occupancy, pair leaves use domain tweak `0x4153_1006` with the occupancy bit in lane 22. The [qualitative note argument](funds10/Occupancy.lean#L27-L33) restricts pair collision and zero-preimage resistance to pairs with a valid opening for at least one child.

For the [PIN-6 pool theorems](AUDIT6.md#chronology-and-the-two-work-meters) I assume the quantitative ledger game on the full list of created and spent pair leaves. For redirect resistance I assume that the probabilities of recovering any sampled spending key and of finding a distinct input with any scheduled nullifier are each at most `min(1, v / 2^128)` at metered work `v`. The algorithm receives the schedule, owner digests and nullifiers.

When wallet keys are derived from a master seed, the redirect-resistance transfer assumes HKDF-SHA256 acts as a PRF across four domain-separated derivations with distinguishing loss at most `4(t + q) / 2^128` at work `t` and `q` queries ([`Withdrawal.lean`](compose/Withdrawal.lean#L89-L95)). The privacy theorems assume fresh, independent uniform 32-byte master seeds from the platform entropy source (`getrandom::fill` natively or `crypto.getRandomValues` in browsers), and the redirect-resistance theorems assume independent uniform wallet spending keys. Network metadata outside the proof transcript, such as a user identifying themselves to a relayer over the network, sits outside the cryptographic experiment.

### Encrypted invoice notices

For [one public invoice](NOTICE128.md#one-public-invoice) I assume [X-Wing draft 11](https://datatracker.ietf.org/doc/html/draft-connolly-cfrg-xwing-kem-11#section-6) IND-CCA security with no opening queries, [HKDF-SHA256](https://www.rfc-editor.org/rfc/rfc5869.html) pseudorandomness for 44 derived bytes and [ChaCha20-Poly1305](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8) ciphertext indistinguishability from uniform for a single 40-byte message. The respective bounds K, R and A apply for `1 ≤ Q ≤ 2^96` and `t = Q + 2^48` including reduction costs. I assume fresh independent coins and an honestly generated invoice key in the packet game.

For [adaptive observations](NOTICES.md#conditional-privacy-bound) I also assume X-Wing recipient-key privacy, the HKDF key-tree comparisons and authenticated opening bounds at `Q = 2^96` with up to `2^20` encapsulations and `2^20` opening attempts. The [numerical curves](unlink/Assumptions.lean#L54-L83) are assumptions applied to notice lengths and contexts. The [published component reductions](NOTICE128.md#what-follows-from-the-component-reductions) leave primitive advantages as parameters.

## Adopted Solana and legacy SPL Token runtime contracts

The Pool accounting, custody, and end-to-end soundness theorems model Solana's execution environment through explicit `Prop` contracts passed as theorem hypotheses rather than unstated global axioms. For the ten shared operations in [Joint.lean](funds10/Joint.lean#L42) cross-crate agreement holds by reflexivity. The [external declaration list](audit6/axioms.tsv) distinguishes the Pool and verifier versions of the clock, borrow and address operations.

| Contract | What it specifies | Lean definition |
| --- | --- | --- |
| `AdoptedV1SdkRows24`, `PoolAccountMetaRow24` | System program ID distinct from Pool; `Pubkey::eq` decides Lean equality; `Pubkey::to_bytes` and `Pubkey::new_from_array` form a 32-byte bijection; `AccountMeta::new` preserves key, signer, and writable flags; `try_borrow_data`, `Ref::deref`, `data_len`, `lamports`, and `data_is_empty` agree with physical account cells; `AccountInfo::clone` preserves the account; `Vec::into_boxed_slice` and `Box<[T; 8]>::try_from` preserve the element sequence. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L95-L154), [`RuntimeLinks.lean`](funds11/RuntimeLinks.lean#L225) |
| `PreprocessFeePayerOwnerRow24`, `FailedTransactionRollbackRow24` | Fee-payer preprocessing and failed-transaction rollback leave every account owner and data byte fixed, and change lamports only on system-owned accounts. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L200-L231) |
| `AtomPoolOwnerWriteRow24`, `NonPoolNoPoolOwnedForgeRow24` | Non-Pool instructions preserve owners and data bytes on existing Pool-owned accounts, never decrease Pool-owned lamports, and leave any newly Pool-owned account filled with zero bytes so no non-Pool step can forge a checkpoint or lane account. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L213-L219), [`RuntimeLinks.lean`](funds11/RuntimeLinks.lean#L242) |
| `ClusterRentMinRow24` | The cluster `Rent` sysvar satisfies rent-exemption monotonicity against `minimum_balance`. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L236-L244) |
| `WriteAccountDataEffect24`, `TransferLamportsEffect24` | Bounded in-place account writes splice bytes at `[start, stop)` while preserving owner, lamports, length, and other accounts; native lamport transfers debit the source and credit the destination without overflow. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L161-L193) |
| `SignedCopyCpiReadbackRow24`, `NativeInitVaultReadback24`, `UnsignedCopyTwoCallReadbackProposed24`, `UnseededWritableFrameRow24` | Signed and deposit CPI helpers return immediate post-CPI physical account state on distinct writable accounts, and unseeded writable CPI frames leave unrelated accounts unchanged. | [`RuntimeRows24.lean`](funds2/RuntimeRows24.lean#L250-L267), [`RuntimeLinks.lean`](funds11/RuntimeLinks.lean#L219), [`L848`](funds11/RuntimeLinks.lean#L848) |
| `SPL-R1`..`SPL-R5`, `NonPoolSplMintDecimalsRow24` | Legacy SPL Token CPI readback, owner-write discipline, Pool token-custody updates, non-Pool token-custody protection, root PDA non-signer protection, and immutability of initialised legacy SPL Mint decimals across non-Pool instructions and token CPIs. | [`RuntimeLinks.lean`](funds11/RuntimeLinks.lean#L153-L218), [`L251`](funds11/RuntimeLinks.lean#L251) |
| `Asq2VerifierCpiRow24` (including `ForwardedLaneBorrowAgree24`) | Attributes `ASQ2` verifier CPI return data to the forwarded verifier program running `process_w24` on the forwarded readonly accounts, with Pool and verifier observing the same lane bytes. | [`RuntimeLinks.lean`](funds11/RuntimeLinks.lean#L416) |

The end-to-end soundness theorems also state two interface premises explicitly. `PreGenesisDeployment24` ([`OrderedHistory.lean`](funds11/OrderedHistory.lean#L10190-L10198)) states that a freshly deployed Pool program owns no accounts prior to `AS2I` initialisation alongside static legacy SPL deployment key checks. `VerifierRoLogged24` ([`CpiContext.lean`](funds12/CpiContext.lean#L1242)) expresses the standard random-oracle modelling boundary that ties the verifier's SHA-256 calls to the experiment's oracle trace. For token pools, custody covers legacy SPL Token only.

## Explicit allocation premises and proved standard-library facts

In the verifier equivalence and soundness theorems, the sole standard-library premise is `VerifierAllocations` ([`RevFormat.lean`](refine/rev/RevFormat.lean#L109-L112)): `Vec::try_reserve_exact` succeeds and preserves empty vectors at the three verifier sizes of 120, 64, and 60 quintic field elements.

For the translated prover and client privacy proofs, all thirteen value-only Rust standard-library contracts used by the prover (`ArrayLess`, `Contains`, `Zeroizing`, `Truncate`, `Clear`, `IsErr`, `Sort32`, `Dedup32`, `Reverse32`, `Reverse8`, `IteratorAnySpec`, `SliceSortUnstableU16Spec`, and `VecDedupSpec`) are proved unconditionally in Lean with zero external axioms against faithful definitions in the shared external files ([`ArithStdLib.lean`](arith/ArithStdLib.lean)). Unifying external definitions and proving `Result::is_err` and bit reversal also eliminated `ZeroizingNewTransparent`, `BitReversalTotal`, and `CrossTypeParametricity` from the client theorems ([`BitReversal8.lean`](clientproof8/BitReversal8.lean#L16), [`IsoBase8.lean`](clientproof8/IsoBase8.lean#L41)).

Only explicit heap-allocation premises remain for an honest device (`HonestDeviceAllocations` in [`ArithDecision.lean`](arith/ArithDecision.lean#L103) and `HonestDeviceAllocations8` in [`HonestPremises8.lean`](clientproof8/HonestPremises8.lean#L84)):

- `FreshInsert`: creating an empty `BTreeSet` and inserting one element succeeds.
- `Box27`: converting a 27-column `Vec` via `into_boxed_slice` and `Box<[T; 27]>::try_from` succeeds without altering elements.
- `Reserve` and `TryReserveAllocations`: `Vec::try_reserve_exact` succeeds without altering contents up to `2^18 = 262,144` bytes across the five prover element types (`u32`/`M31`, `Point<M31>`, `PoolV1PairCopyRowLinkV1`, `Quintic`, and `[u8; 32]`), including the exact client-prover reservations on `Point<M31>` (256 or 1,024 elements) and `PoolV1PairCopyRowLinkV1` (72 elements).
- `SharedLoPoints`: constructing the two precomputed circle-domain tables at 1,024 and 256 points succeeds.

For browser execution outside the Rust translation, the wallet proofs assume:

- X-Wing and `ChaCha20-Poly1305` note-envelope and OPFS encryption hide note plaintexts and spending keys, and callers keep key-indexed wrapper parameters independent of secret keys;
- the browser OPFS nonce store (`nonces.v2.bin` via `nonces.pending`) flushes every `(statement, nonce)` reservation synchronously under an exclusive Web Lock and fails closed on write errors;
- the thin JavaScript worker and `demoRpcBridge` layer forwards RPC responses and public `AS2REL01` bodies faithfully without leaking local secrets or private prover attempt counts;
- WebAssembly SIMD SHA-256 kernels agree with scalar SHA-256 on valid inputs;
- the browser enforces W3C Subresource Integrity (`WASM_INTEGRITY`) on every worker and page WebAssembly fetch.

For rolled-back pool transactions in the pool journal replay, pre-rollback syscall logs enter as an explicit premise (`PreRollbackCall`) because failed-transaction rollback constrains account state rather than emitting a syscall trace in Aeneas's pure monad.

## Witness-only liveness rows

A program that always fails or runs out of memory trivially satisfies soundness and custody, so demonstrating a concrete accepting execution requires liveness assumptions that security theorems never use. The non-vacuity witnesses for the recorded withdrawal ([`compose/NonVacuity.lean`](compose/NonVacuity.lean#L21-L82), [`compose5/Withdrawal.lean`](compose5/Withdrawal.lean#L32-L54)) use four witness-only liveness assumptions:

- `stackHeightLivenessRow`, stating that a top-level Pool invocation observes stack height `1`;
- `clearReturnDataLivenessRow`, stating that clearing zero bytes of return data at Pool entry succeeds;
- `sysvarLivenessRow`, stating that reading the `Clock` and `Rent` sysvars succeeds with the recorded slot and rent parameters;
- opaque `Rc`, `RefCell`, and `Ref` handle projections matching the recorded entry bytes alongside successful execution of the four concrete external calls on the withdrawal (marker creation, two checked SPL transfers, the 888-byte verifier CPI return, and the lane, root-page, and marker writes).

Isolation probes ([`funds11/Isolation.lean`](funds11/Isolation.lean), [`funds12/Isolation.lean`](funds12/Isolation.lean), [`compose/Isolation.lean`](compose/Isolation.lean), and [`compose5/Isolation.lean`](compose5/Isolation.lean)) verify that no witness-only liveness row enters any security theorem.

## Toolchain boundary

I rely on the Lean 4 (`4.36.0-rc2`) kernel and its three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). Audited headline theorems pass `#print axioms` with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`. Running `#check` on a theorem shows every hypothesis passed as a parameter, and running `#print axioms` shows the logical axioms and opaque external declarations referenced by the proof.

I rely on Charon (`0.1.315` with `rustc nightly-2026-09-17`) and Aeneas (`0d21a9ec`) to preserve Rust semantics when translating the verifier (`AspisV2`), pool (`AspisV2Pool`), prover (`AspisV2Prover`), client (`AspisV2Client`), and browser wrapper (`AspisV2Wrap4`) crates into Lean 4. External Rust functions that Charon leaves opaque (such as `solana_sha256_hasher::hashv`, `Vec::try_reserve_exact`, `getrandom::fill`, and Solana CPI wrappers) share one unified set of external definitions across crates and are constrained by the runtime and allocation contracts above.

I rely on `rustc` (`1.94.1`), Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`), the sBPF v3 loader, and the Agave runtime to compile and execute the on-chain binaries faithfully. The [PIN-6 manifest](pin18/pin18-elf.tsv) lists the four current binary sizes and hashes. In the earlier PIN-5 build all four sBPF v3 program binaries (`aspis_r1_cost_probe_program.so` at 1,761,064 bytes, `aspis_pool.so` at 505,272 bytes, `aspis_registry.so` at 182,736 bytes, and `aspis_upload.so` at 22,152 bytes) rebuilt byte-identically from the unified workspace, and the corresponding devnet verifier matched the canonical verifier everywhere outside the 128 bytes in `.rodata` holding the deployed Pool and Registry program addresses.
