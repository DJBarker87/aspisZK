# Checking Aspis

This guide gives everything needed to verify the V2-PIN-9 release pin, rebuild the Solana programs and wallets, replay all 3,255 Lean 4 compilations from scratch, inspect every headline theorem and `#print axioms` output, and check the LiteSVM, devnet and post-quantum Edgenet test records. Assumptions are documented in [TRUST.md](TRUST.md) and itemised coverage is in [docs/COVERAGE.md](docs/COVERAGE.md).

## The release pin

All proofs, tests and live deployments target **V2-PIN-9** ([V2-PIN-9.md](proofs/v2/V2-PIN-9.md)), paired with the **client R16** key tree and **client R17** relayer-independent wallets ([NORELAY.md](proofs/v2/NORELAY.md)). V2-PIN-9 compiles `red_u64` and `red1` in `crates/aspis-core/src/field/quintic.rs` as `(x % P_U64) as u32` (one `mod64` instruction on sBPF v3) with `v9` verifier bindings on the 139-link, 215-row split-key circuit (`v2-f5h-a2t-gaff-b21-q21-nk1`), while keeping the Pool, Registry and Upload binaries byte-identical to V2-PIN-7 and V2-PIN-8. Client R16 implements pool-scoped HKDF keys, `aspis1...` v4 addresses, `aspisfvk2:` and `aspisivk2:` viewing keys, payment splitting, 900-slot expiry and parallel proof staging, and client R17 adds default Automatic relayer selection, built-in self-submission, destination-paid withdrawals, Kora gateway integration and zero-owner-host mainnet defaults with zero on-chain changes.

Building the four canonical sBPF v3 programs with Rust `1.94.1` and `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`) reproduces these exact digests ([`pin9-elf.tsv`](proofs/v2/pin9/receipts/pin9-elf.tsv)):

| Program | Bytes | SHA-256 |
| :--- | ---: | :--- |
| Verifier | 857,224 | `6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447` |
| Pool | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Registry | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

The Client R17 production WebAssembly module `v2_browser_wallet_bg.wasm` is 2,451,013 bytes with SHA-256 `f5e204d70d5d94ee9ac79d6c8392ac9d2b121d869e60ae337bdab735e4747f2d` and SRI `sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0=` ([`wasm-prod-r17.tsv`](proofs/v2/r17/evidence/wasm-prod-r17.tsv); V2-PIN-9 R16 module in [`wasm-prod.tsv`](proofs/v2/pin9/receipts/wasm-prod.tsv)). The deployed devnet verifier (`Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4`, SHA-256 `428ed315aab0ab9444b3001e8627a135dd7bc99a0decda3e1e31cc1dbe0f44aa`) differs from the canonical verifier only in 64 bytes at file offsets `0xf0` to `0x12f` storing the devnet pool and registry program IDs.

Charon `0.1.315` (`nightly-2026-09-17`) and Aeneas `0d21a9ec` translate the pinned Rust crates into Lean `4.36.0-rc2` ([`pin9-raw-lean.sha256`](proofs/v2/pin9/pin9-raw-lean.sha256), [REPLAY9.md](proofs/v2/REPLAY9.md)):

| Translation | SHA-256 of raw `Funs.lean` |
| :--- | :--- |
| Verifier (`AspisV2Pin8`) | `3d002b039fd81ff479ad1a66649edd24e620019865d221ed18a4b8084f9f6394` |
| Prover (`AspisV2ProverPin8`) | `1e91640d42f73d15ffe054d1a80339f4dee16cb151444a01837725c6c4de911c` |
| Client (`AspisV2ClientPin8`) | `86239948ea7590d5cf89b66eba6a802f3f4af3fc299448a48483eb5b36c74a98` |
| Pool (`AspisV2Pool`, unchanged from PIN-7/PIN-8) | `25c09b9f14654ad6422a063f819a745f17bdbb1bcbfe38569c3e22592219f8f4` |
| R16 key tree (`AspisTree16`) | `69a40d876f03fbc38af008f15b90d722d70293e6dd534f3c30d8b45771e24ce0` |

Verify all 797 Rust-side files ([`main-files.sha256`](proofs/v2/relocate/main-files.sha256)), the 39 V2-PIN-9 files ([`pin9-sources.sha256`](proofs/v2/pin9/pin9-sources.sha256)), the 16 Client R17 client files ([`r17-sources.sha256`](proofs/v2/r17/r17-sources.sha256)), the seven PIN-7 pool files ([`src6.sha256`](proofs/v2/vaultbump/src6.sha256)), the 292 relocated Lean sources ([`replay9-lean-hashmap.tsv`](proofs/v2/relocate/replay9-lean-hashmap.tsv)), the 3,251-module manifest and all public theorem links:

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin_check9.sh .
bash proofs/v2/pin_check_r17.sh .
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

Pass `--elf-dir DIR`, `--emission-dir DIR` or `--wasm-dir DIR` to compare independently rebuilt artefacts against the pinned digests.

## Replaying the Lean proofs

[`replay/replay_pin9.py`](proofs/v2/replay/replay_pin9.py) compiles all 3,251 closure modules one by one into fresh object directories inside memory-capped scopes (6 GiB high, 8 GiB max, zero swap, up to three workers), and [`replay/collect_pin9.py`](proofs/v2/replay/collect_pin9.py) compiles the four standalone audit modules (`AuditArith`, `AuditBase`, `AuditJoint`, `AuditPin9`). Prebuilt inputs are Lean `4.36.0-rc2`, the Aeneas Lean backend with Mathlib, and `BCHLink` containing the [ArkLib](https://github.com/Verified-zkEVM/ArkLib) proof of BCH+25 Theorem 4.6. With `BCHLINK_LIB` and `AENEAS_LEAN` set and Lean `4.36.0-rc2` first on `PATH`, run:

```sh
python3 -B proofs/v2/replay/replay_pin9.py "$MAIN" "$BROWSER" "$JOINT" "$B3MODEL" "$B3RANK" "$PIN9_EMIT" "$OUT" --workers 3
python3 -B proofs/v2/replay/collect_pin9.py "$OUT" --revision "$(git rev-parse HEAD)"
```

The [recorded clean-room replay](proofs/v2/REPLAY9.md#measured-replay-results) at revision `179ed6e674fb3f600cb673b9f25c690931dece12` compiled all 3,255 targets with exit status 0 and zero swap in 6,958.47 seconds elapsed (20,401.55 worker-seconds across three workers, peak single-module RSS 6.82 GiB / 7,155,684 KiB). Receipts and axiom tables live in [`runs-pin9.tsv`](proofs/v2/replay/runs-pin9.tsv), [`axioms-pin9.tsv`](proofs/v2/replay/axioms-pin9.tsv) and [`SUMMARY-pin9.txt`](proofs/v2/replay/SUMMARY-pin9.txt), with zero declarations using `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

## The headline theorems

Every Lean theorem states its assumptions as explicit hypotheses (`#check` prints the full signature; see [TRUST.md](TRUST.md)).

| Claim | Lean declaration | What is proved | Explicit hypotheses |
| :--- | :--- | :--- | :--- |
| **V2-PIN-9 `mod64` equivalence** | [`eq_pin9_red_u64`](proofs/v2/nkrefine/Pin9VerifierArith.lean#L137), [`red1_eq_of_lt`](proofs/v2/nkrefine/Pin9VerifierArith.lean#L173), [`eq_pin9_red_u64`](proofs/v2/nkwallet/arith/Pin9ProverArith.lean#L137), [`red1_eq_of_lt`](proofs/v2/nkwallet/arith/Pin9ProverArith.lean#L173) | Single-instruction `(x % P_U64) as u32` reductions in the translated verifier and prover equal exact M31 reduction on every `u64` (`red_u64`) and every canonical `< p · 2^31` input (`red1`), porting all theorems onto V2-PIN-9 | Standard Lean axioms only |
| **Reachable-state completeness** | [`reachable_honest_payment_accepts_and_settles_pin8`](proofs/v2/complete9/Complete9.lean#L89), [`reachable_step_completeness_pin8`](proofs/v2/complete9/Complete9.lean#L199), [`reachable_wallet_realOut_step_bound_pin8`](proofs/v2/complete9/Complete9.lean#L246), [`v2_pin8_sol_and_spl_realisable9`](proofs/v2/complete9/Complete9.lean#L313) ([COMPLETE9.md](proofs/v2/COMPLETE9.md)) | From any reachable honest wallet state on a native SOL or legacy SPL pool, spending any unspent note fails with probability below `42078 / 10^13` (`4.21 × 10^-9`) and settles through the translated verifier, adapter and pool in one transaction | Collision-free history, verifier and device allocations, standard Aeneas library rows, and named Solana syscall and staging context |
| **Per-proof code-level pool security** | [`native_pool8_code`](proofs/v2/nkrefine/Single8Code.lean#L435), [`spl_pool8_code`](proofs/v2/nkrefine/Single8Code.lean#L450), [`single8_code`](proofs/v2/nkrefine/Single8Code.lean#L397) ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)) | Unauthorised settlement without an extracted split-key witness has probability below `2^-133` per proof; full viewing keys detect spends without spend power; wallet proofs stay within `2^-130.24` (`2^-142.98` single payment) of simulation | Random oracle, runtime contracts, verifier and device allocations, execution links and Poseidon2/HKDF bounds |
| **Composed code-level pool security** | [`native_pool8_general_code`](proofs/v2/nkrefine/Single8Code.lean#L325), [`spl_pool8_general_code`](proofs/v2/nkrefine/Single8Code.lean#L339), [`pool8_code`](proofs/v2/nkrefine/Single8Code.lean#L260) ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)) | Composes vault custody, note conservation, nullifier uniqueness, external and viewer redirect resistance, viewer non-spendability, slot expiry and wallet privacy per pool with explicit query and birthday terms | Initialised pool history, runtime contracts, allocations, execution links, and work-metered Poseidon2 and HKDF games |
| **Verifier refinement and extraction** | [`verifier_pin8_accepts_implies_acceptsNK`](proofs/v2/nkrefine/VerifierNK.lean#L2361), [`verifier_pin8_extracts_nk`](proofs/v2/nkrefine/VerifierNK.lean#L2406) | Acceptance by the translated V2-PIN-9 Rust verifier implies model acceptance on the 139-link split-key circuit and extracts `(sk, nk, ak, owner, nf)` | Three verifier vector reservations, clean oracle trace and valid transcript staging |
| **Wallet privacy and prover coupling** | [`wallet_privacy`](proofs/v2/nkrefine/WalletCodeNK.lean#L117), [`browser_privacy`](proofs/v2/nkrefine/WalletCodeNK.lean#L124), [`client7_nk`](proofs/v2/nkwallet/join/Client7NK.lean#L141), [`marginal_nk`](proofs/v2/nkwallet/join/Wallet7NK.lean#L197) | Statistical distance between published proofs from the translated prover/client and simulation is below `2^-130.24` (`2^-142.98` per single payment), backed by rank certificates over `GF(2^31 - 1)` | Valid wallet inputs, device allocations, durable publication, execution link and SHA-256 random oracle |
| **Full viewing keys** | [`KeyTreeNK.lean`](proofs/v2/nkmodel/KeyTreeNK.lean), [`ViewerGames.lean`](proofs/v2/nkmodel/ViewerGames.lean), [`KeyTreeCodeNK.lean`](proofs/v2/nkrefine/KeyTreeCodeNK.lean) | `aspisfvk2:` derived from `AspisTree16` recovers all deposit, issued and change notes and their exact nullifiers while keeping `sk` independent and bounding viewer spend probability | HKDF PRF, Poseidon2 owner-compression, auth-preimage and salt PR bounds, distinct labels |
| **Stored SPL vault bump** | [`physicalCustody_code`](proofs/v2/nkrefine/PoolCodeNK.lean#L259) ([V2-PIN-7.md](proofs/v2/V2-PIN-7.md#master-records-custody-and-registry)) | SPL initialisation stores the canonical vault authority bump in byte 50 of the v5 master, checkpoints preserve byte 50, and every SPL payout signs with that bump | Public-key equality, canonical PDA search and SDK account rows |
| **Proximity and interactive soundness** | [`v2_proximity`](proofs/v2/bchlink/BCHLink/Proximity.lean#L8-L10), [`v2_payment_interactive_proved`](proofs/v2/bchlink/BCHLink/Soundness.lean#L32-L38), [`perProofStarkBound_le_pow`](proofs/v2/compose/SoundPerProof.lean#L67-L74) | BCH+25 Theorem 4.6 over `G` (ported from [ArkLib](https://github.com/Verified-zkEVM/ArkLib)), yielding interactive soundness error below `2^-133.5` per proof without grinding | Standard Lean axioms for proximity; random-oracle protocol model for soundness |
| **Base verifier equivalence** | [`verify_iff_model_recorded_pure`](proofs/v2/refine/iff/TopIff.lean#L120-L128), [accept](proofs/v2/refine/iff/AcceptingFixture.lean#L73-L77) / [reject](proofs/v2/refine/iff/AcceptingFixture.lean#L284-L289) | Base translated verifier accepts if and only if the model accepts; verified on a recorded 65,372-byte withdrawal and a 1-byte corrupted root | Verifier reservations, caller framing and clean trace |
| **Unique note salts and slot expiry** | [`pin5Family`](proofs/v2/fgred/Reduction.lean#L129-L132), [`d1Privacy`](proofs/v2/fgred/Privacy.lean#L169-L172), [`terminal_accepted_not_expired`](proofs/v2/expiry6/PoolExpiry6.lean#L91-L101), [`terminal_expired_error`](proofs/v2/expiry6/PoolExpiry6.lean#L140), [`process_instruction_asq2_not_expired`](proofs/v2/expiry6/SettlementExpiry6.lean#L37) | Duplicate owner-salt pairs or nullifiers reduce to Poseidon2 collisions; expired settlements return `PaymentExpired` with state unchanged | Poseidon2 salt-family bounds; translated pool code |

Joint witnesses ([`Joint.lean`](proofs/v2/jointwit/Joint.lean), [JOINTWIT.md](proofs/v2/JOINTWIT.md)) construct concrete executions on recorded SOL and SPL payments discharging all composed hypotheses together.

## The names printed by `#print axioms`

Across all 236 audited declarations in [`replay/axioms-pin9.tsv`](proofs/v2/replay/axioms-pin9.tsv), `#print axioms` reports the exact 86 names of [`auditfix/axioms-pin6.tsv`](proofs/v2/auditfix/axioms-pin6.tsv) with zero additions:

- **3 standard Lean axioms:** `propext`, `Classical.choice` and `Quot.sound` (the sole axioms used by the V2-PIN-9 `mod64` equivalences, `v2_proximity` and `v2_pin8_sol_and_spl_realisable9`).
- **83 equation-free Aeneas externals:** Solana SDK syscalls and types, eight pool account-write helpers, two build-time program IDs, two prover SHA-256 functions, Rust `core`/`alloc` helpers (`Vec` reservation, `BTreeSet`, `RefCell`, slice equality, UTF-8) and one client type. None has any defining equation; all behavioural properties enter exclusively through theorem hypotheses.

## Rust tests, compute ceiling, devnet and Edgenet

- **Compute ceiling and LiteSVM ([V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements)):** All 28 traced CUCEIL9 cases reconcile with zero instruction or compute discrepancy against the sBPF ELF control-flow graph, with an adversarial peak of **1,194,118 CU** and an unconditional static ceiling of **1,225,810 CU** (poset sort; **1,226,674 CU** naive sort) inside the 1,300,000 CU single-transaction limit. All 199 signed negative checks ([`negative.json`](proofs/v2/pin9/receipts/negative.json)) and the LiteSVM wallet lifecycle ([`wallet9-litesvm.json`](proofs/v2/pin9/receipts/wallet9-litesvm.json), 1,160,023 to 1,167,638 CU, FVK nullifier tracking and seed restores) pass.
- **Solana devnet ([DEVNET9.md](proofs/v2/DEVNET9.md), [RELAYFACTS.md](proofs/v2/RELAYFACTS.md)):** All 8 matrix payments (peak 1,171,875 CU), 8 CLI payments (peak 1,172,966 CU) and browser flows (peak 1,170,249 CU) settled on native SOL and SPL pools, alongside relayer-free CLI (1,151,549 CU), relayer-free browser (1,154,969 CU), dual third-party relayers (1,158,055 and 1,157,904 CU) and Kora v3.1.0 (1,149,968 CU). Watch-only `aspisfvk2:` profiles tracked all spends and rejected spend attempts, and all 13 forged split-key proofs plus replay, destination, expiry and retired-instruction probes failed with state unchanged.
- **Post-quantum Edgenet ([EDGENET9.md](proofs/v2/EDGENET9.md), [EDGENETPQ.md](proofs/v2/EDGENETPQ.md)):** With all five active programs under the ML-DSA-44 upgrade authority [`EpK5o1nH…`](https://explorer.solana.com/address/EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) and 100% ML-DSA-44 v2 signing (zero Ed25519 signers across 204 audited matrix transactions and 21 browser transactions), all 8 SOL and SPL payments settled (peak **1,174,120 CU**), headless Chromium proved a transfer in **3.39 s** on 8 threads and settled at **1,157,427 CU** in **8.42 s** total, and all 13 ML-DSA-44 negative checks rejected cleanly.
