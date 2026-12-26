# Checking Aspis

This guide explains how to confirm that the binaries and Lean translations in the repository are the ones the proofs are about, how to replay the Lean proofs, what each headline theorem states and assumes, and where the Rust and devnet evidence is recorded. The trust boundary is described in [TRUST.md](TRUST.md) and the full list of proved, tested and measured items in [docs/COVERAGE.md](docs/COVERAGE.md).

## The release pin

The [PIN-7 Pool](proofs/v2/V2-PIN-7.md) stores the SPL authority bump in byte 50 of the version 5 master. The [R13 overlay](proofs/v2/pin21/client-delta.sha256) updates the wallet readers and keeper. The [earlier deployment](proofs/v2/DEVNET6.md) used PIN-6.

| Program | Bytes | SHA-256 |
| :--- | ---: | :--- |
| Verifier | 979,976 | `2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660` |
| Pool | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Registry | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

I used Charon 0.1.315 and Aeneas `0d21a9ec` for the [Lean translations](proofs/v2/pin21/pin21-lean.sha256). The [client input comparison](proofs/v2/V2-PIN-7.md#reproduction) identifies the shared codec change.

| Translation | SHA-256 of `Funs.lean` |
| :--- | :--- |
| Verifier (`AspisV2`) | `34321ed909a7ea23639d095feae5a0a0613556cc2159d7cb9e0ee598abd3ef4e` |
| Prover (`AspisV2Prover`) | `16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267` |
| Pool (`AspisV2Pool`) | `25c09b9f14654ad6422a063f819a745f17bdbb1bcbfe38569c3e22592219f8f4` |

Run both commands at the repository root.

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin20/pin_check20.sh .
```

The first command compares the Rust files with the [main manifest](proofs/v2/relocate/main-files.sha256) and checks the master codec, Pool and wallet changes against the PIN-7 hashes. The second checks client R13 and the default expiry of 900 slots. Pass `--elf-dir DIR` or `--lean-dir DIR` to compare independently rebuilt files.

## Replaying the Lean proofs

See the [PIN-7 replay](proofs/v2/PIN7CLOSE.md) for the source selection, commands, measurements and axiom comparison.

## The headline theorems

A Lean theorem in this repository takes its assumptions as explicit hypotheses, so `#check` on a declaration shows every hypothesis. For each headline the table gives the conclusion and the hypotheses. Hypotheses about the Solana runtime and the cryptographic primitives are explained in [TRUST.md](TRUST.md).

| Claim | Lean declaration | What the theorem states | What the theorem assumes |
| :--- | :--- | :--- | :--- |
| Proximity | [`v2_proximity`](proofs/v2/bchlink/BCHLink/Proximity.lean#L8-L10) | BCH+25 Theorem 4.6 (list correlated agreement on a common set) holds over the decic field `G`, which bounds the exceptional challenges on the circle domain and on both folds | Nothing beyond Lean's three standard axioms |
| Per-proof soundness | [`v2_payment_interactive_proved`](proofs/v2/bchlink/BCHLink/Soundness.lean#L32-L38) and [`perProofStarkBound_le_pow`](proofs/v2/compose/SoundPerProof.lean#L67-L74) | For every prover of the interactive payment protocol, the probability of an acceptance from which no valid witness is extracted is at most `R`, with `R` below `2^-133.5`; in the random-oracle form the bound is `Q · 2^-133.6 + k · 2^-133.5`, and the SHA-256 collision term `(C(Q,2) + Q(Q+1))/2^256` is added in the composed theorems | The exact-field model of the protocol, with SHA-256 as a random oracle |
| The Rust verifier computes the model | [`verify_iff_model_recorded_pure`](proofs/v2/refine/iff/TopIff.lean#L120-L128), with [acceptance](proofs/v2/refine/iff/AcceptingFixture.lean#L73-L77) and [rejection](proofs/v2/refine/iff/AcceptingFixture.lean#L284-L289) witnesses | The translated Rust verifier accepts a proof exactly when the mathematical model accepts the same proof; on a recorded 65,372-byte withdrawal both sides accept, and both reject the same proof with one byte of a commitment root changed | The three verifier vector reservations succeed (`VerifierAllocations`), the caller passes the bytes of the statement it claims (`CommonCaller`), and the recorded hash trace is consistent (`CleanTrace`) |
| End-to-end soundness and custody | [`v2_theoremA5_pin5`](proofs/v2/funds12/ComposedSoundness.lean#L138-L163) | Over every finite history of pool transactions on a native SOL or legacy SPL pool, starting from a real pool initialisation: every settled spend yields a valid extracted spend witness except with probability `Q · 2^-133.6 + k · 2^-133.5 + (C(Q,2) + Q(Q+1))/2^256`; note conservation fails with at most that probability plus the Poseidon2 term; nullifier markers are unique and retained; the final vault balance is at least the initial balance plus deposits minus payouts, and every decrease of the vault is a positive payout authorised by an accepted proof | The adopted runtime rows; `VerifierAllocations`; that the history begins with the pool initialisation on a freshly deployed program and that each step is a run of the translated pool entry point under the runtime rows; that the verifier's SHA-256 calls are the oracle calls of the experiment (`VerifierRoLogged24`); that each settled spend was one of the `k` submissions; that the chronological event list matches the pool's authenticated history; the Poseidon2 collision and zero-preimage game with a work meter, and that the experiment's ledger fits the meter's budget |
| Soundness, redirect resistance and privacy together | [`v2_theoremB6_pin5`](proofs/v2/funds12/ComposedSoundness.lean#L199-L218) | The conclusions of the theorem above, together with redirect resistance (an attacker who sees honest users' proofs spends one of their notes in a payment of the attacker's choice with probability at most the simulation overhead plus the Poseidon2 owner-key and nullifier game bounds at the attacker's work) and the privacy bound below `2^-130.24` | The hypotheses above, the honest prover's distribution (`Coupling`), the accounting of the attacker's work, and the owner-key preimage and nullifier collision games for Poseidon2 |
| Composed security for the real wallet | [`v2_composed_security_real_wallet`](proofs/v2/clientproof10/RealWalletCoupling10.lean#L177-L193) | Soundness, no double spend, conservation of the vault and of notes, authorisation of every payout, redirect resistance (`Q · 2^-133.6 + k · 2^-133.5` plus the SHA-256 term plus `3 · min(1, (t + c)/2^128)`, where `t` is the attacker's work and `c` the extractor's overhead) and privacy below `2^-130.24`, with the honest side played by the translated client functions of the browser wallet | The runtime premise of the pool, the verifier allocations, the serial reduction and its Poseidon2 and HKDF games, that the experiment's observations are those of the translated wallet driver (`RealWalletExecution`), the honest device's heap allocations, and durable publication by the wallet's callbacks |
| Privacy of the real wallet | [`real_wallet_privacy10`](proofs/v2/clientproof10/RealWalletCoupling10.lean#L144-L162) | The statistical distance between what an observer sees of the wallet's proofs and the output of a simulator given only public payment data is at most `620901/10^45 + 2^-211`, below `2^-130.24` | `RealWalletExecution`, the honest device's heap allocations, durable publication by the callbacks; SHA-256 as a random oracle |
| Keys and change salts | [`privacy_tree_of_close`](proofs/v2/keysproof/RealWalletTree.lean#L66-L90) and [`view_keys_reveal_no_spend_seed`](proofs/v2/keysproof/KeyTreeBound.lean#L89) | With wallet keys derived from one master seed through the HKDF key tree and change salts derived from a tag key, the privacy bound grows only by the key-tree and tag terms, which together are about 157.8 bits; a holder of the viewing keys recovers a spending seed with probability at most that of a guess against independent uniform seeds plus the key-tree term | HKDF-SHA256 as a pseudorandom function (`HkdfPrf`), pairwise distinct derivation labels, distinct input commitments for distinct spends, stated cost bounds for composing a test with the construction, and a uniformity bound for the identity-key generator |
| No duplicate notes | [`pin5Family`](proofs/v2/fgred/Reduction.lean#L129-L132) and [`d1Privacy`](proofs/v2/fgred/Privacy.lean#L169-L172) | A valid ledger with a repeated owner and salt, or a repeated nullifier, yields a Poseidon2 salt-family or nullifier collision; a separate bound limits the probability that the recipient of a transfer recovers the sender's change salt | Collision resistance of the domain-separated Poseidon2 salt family, stated as a game with a work meter; for the salt-privacy bound, the Poseidon2 permutation modelled as uniform |
| Payment expiry | [`terminal_accepted_not_expired`](proofs/v2/expiry6/PoolExpiry6.lean#L91-L101), [`terminal_expired_error`](proofs/v2/expiry6/PoolExpiry6.lean#L140) and [`process_instruction_asq2_not_expired`](proofs/v2/expiry6/SettlementExpiry6.lean#L37) | If the translated pool accepts a settlement, the clock slot the pool read is at most the expiry slot of the decoded statement; a decoded and validated settlement whose expiry slot is below the clock slot returns `PaymentExpired` and leaves the runtime unchanged | Nothing beyond the translated pool code and its external declarations |
| Completeness | [`composed_real_withdrawal_joint`](proofs/v2/complete/WalletJoint.lean#L38-L49) and [`fresh_driver_noPublication_bound`](proofs/v2/complete/FreshComplete.lean#L195) | For one payment from a fresh wallet with a fresh random-oracle table, the translated prover publishes no proof with probability below `4.21 × 10^-9`, and for a recorded withdrawal the probability that the wallet publishes no proof the translated verifier accepts has the same bound | The honest device's heap allocations and `VerifierAllocations` |

The witness modules (`satisfier_security`, `spend_security`, `spend_security_linked` and `link_record`) build one concrete instance in which the hypotheses of the composed theorems hold together, for one recorded payment with one honest user and one submission. They show that the hypotheses can be met and are not themselves security results.

## The names printed by `#print axioms`

Across the original 181 audited declarations, `#print axioms` lists 86 distinct names, recorded in [`axioms-union.tsv`](proofs/v2/release1/results-main/axioms-union.tsv). Three are Lean's standard axioms (`propext`, `Classical.choice` and `Quot.sound`). The other 83 are declarations that Aeneas emits for Rust functions, types and constants outside the translated crates, each with a name and a type and no defining equation. They comprise the Solana SDK calls and types the programs use (account data and lamport access, the clock and rent sysvars, cross-program invocation, program-address derivation and the SHA-256 syscall), the pool's eight account-write helpers, the two program identifiers fixed at build time, two SHA-256 routines on the prover side, Rust `core` and `alloc` functions (vector reservation, `BTreeSet`, `RefCell` borrows, slice comparison and UTF-8 conversion) and one client type. No proof relies on any property of the 83 external declarations except through a hypothesis listed in the table above. The largest headlines use 86 of the names, the end-to-end soundness theorems 69, the privacy theorem 26 and the expiry theorems between 46 and 69; the [headline audit](proofs/v2/release1/results-main/headlines.tsv) lists the names for each theorem above.

## Rust tests and devnet

The [PIN-7 signed tests](proofs/v2/V2-PIN-7.md#signed-litesvm-measurements) cover both registry formats and two SPL authority bumps. All 32 payments settled. All 128 altered transactions left protected state unchanged.

On devnet the PIN-6 programs, with the deployed identifiers written into the verifier's two statics, settled all eight payment types, the command-line wallet settled two transfers and two withdrawals in each pool, and the browser wallet settled deposits, transfers and withdrawals in each pool, with every rejection case leaving the protected accounts unchanged ([DEVNET6.md](proofs/v2/DEVNET6.md)).
