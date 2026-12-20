# Aspis V2 Funds Theorem Against the Pinned V2-PIN-2 Pool

Target not yet established. The objective for Aspis V2 is more than 128 bits of classical security without grinding within `1,300,000` compute units (CU) for proof verification and pool settlement in one Solana transaction after proof staging. In this document we retarget the V2 funds theorem from the abstract model of [FUNDS.md](FUNDS.md) directly onto the strict Charon and Aeneas Lean `4.36.0-rc2` translation of the pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b`, Pool SBF v3 ELF `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`), while keeping the byte-identical `V2-PIN-1` rewritten verifier ELF (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `AspisV2/Funs.lean` `d43f8547...`) as the verifier of record. The superseded `V2-PIN-1` Pool ELF (`a0f5175f...`) accepted a caller-chosen nullifier-marker bump byte and allowed a double spend; we prove over the pinned `V2-PIN-2` Lean translation that this bump-selection exploit is impossible.

Establishing end-to-end 128-bit classical funds security for the compiled on-chain binaries still requires closing the deterministic cross-program invocation and witness-extraction bridge (`O5_ByteOracleCpiBridge` or `O5_CampaignCpiBridge`) between `AspisV2Pool` and the verifier (`AspisV2`), proving algebraic correspondence between the pinned Pool's width-24 Poseidon2 routines (`merkle_node_compress_24_pool`, `note_commitment_24_pool`, and the frontier loop `append_one_24_pool`) and the mathematical `HashOps24` operations, wiring top-level `process_instruction` dispatch for `AS2I`, `AS2D`, `AS2C`, and `ASQ2` into `PinnedV2PoolRun24`, closing the verifier afterstate append correspondence, and addressing the SHA-256 birthday limit (`2^127.19` all-reads crossing) noted in [PROOF128.md](PROOF128.md). Section 3 gives the exact Lean text of every obligation that remains open. Throughout this document we label **proved**, **measured**, and **estimated** quantities separately.

## 1. Artefact Pin and Resolution of Earlier Findings

All seven new Lean `4.36.0-rc2` modules reside under [funds2/](funds2/) and import the strict `V2-PIN-2` Pool translation `AspisV2Pool.Funs` directly, without modifying any file in [v2-pin1.sha256](v2-pin1.sha256), [v2-pin2.sha256](v2-pin2.sha256), or [funds/](funds/). Both `bash docs/v2-128/pin_check2.sh .` (`33 passed, 0 failed`, **measured**) and `bash docs/v2-128/pin_check.sh .` (`28 passed, 0 failed`, **measured**) pass in this worktree against base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

The independent audit of [FUNDS.md](FUNDS.md) in [REFEREE-FUNDS.md](REFEREE-FUNDS.md) returned `ACCEPT-WITH-SCOPE` and identified five structural gaps in the earlier `V2-PIN-1` model. We addressed each of those five gaps directly in [funds2/](funds2/).

1. **Pinned Pool target instead of an unpinned candidate.** Every Pool-side theorem in `MarkerUniqueness24.lean`, `VaultCustody24.lean`, and `CheckpointProvenance24.lean` unfolds functions in the pinned `V2-PIN-2` module `AspisV2Pool/Funs.lean` (`19acebaa...`), compiled under the full V1 audit Cargo feature set (`v7-pair-forest-one-tx-candidate,r1-split-checkpoint`) and matching the pinned Pool ELF `af42551c...` ([V2-PIN-2.md](V2-PIN-2.md) Section 5).
2. **Genuine two-level induction for native-SOL vault custody and physical lamport linkage.** In [FUNDS.md](FUNDS.md), native-SOL custody followed from `O3` by a single modus ponens step and never linked physical vault lamports to ledger totals. In [funds2/VaultCustody24.lean](funds2/VaultCustody24.lean), we prove `pinned_pool_native_vault_custody_and_accounting_24` by two-level induction over transactions and root instructions directly over pinned `plan_native_withdrawal_transfer_from_identity_v1` and `plan_custody_transfers_w24`. The theorem establishes Pool ownership, empty vault data, preservation of the rent-exempt floor `max(r0, 1)`, and the physical lamport inequality `sInit(nv).lamports + 1,000,000 * deposited <= sAfter(nv).lamports + 1,000,000 * (withdrawn + fees)`. Combining that inequality with UTXO conservation (`withdrawn + fees <= deposited`) proves physical vault solvency `sInit(nv).lamports <= sAfter(nv).lamports` (`no_unearned_physical_vault_payout_24`).
3. **Reductions for `O5` and `O6` with constrained Poseidon2 work `t`.** In [FUNDS.md](FUNDS.md), `O5` and `O6` assumed the probability bounds directly and left the Poseidon2 work budget `t` unconstrained. In [funds2/SoundnessReduction24.lean](funds2/SoundnessReduction24.lean), we reduce `O5` directly to the refereed byte-oracle theorem `V2.Cost2.v2_costed_campaign_byteOracle_proved` (`BCHLink/Cost.lean`, which carries zero `BCH25_Theorem_4_6` premise) and to `V2.Sound.campaign` (`Sound/Campaign.lean`). We also prove a deterministic F1 query-charge bound `f1CollisionAllowance24 N = 199 * N + 421 * N^2` on the width-24 forest and witness queries, constrain total Poseidon2 work to `t = v2FundsPoseidonWork U Q k N = U + 513 * Q + 98,595,259,726 * k + 199 * N + 421 * N^2`, prove the exact rational identity `epsP2Coll24 t = Cost2.Security.poseidonBound t 0`, and reduce `O6` to `BoundedCollision.CollisionBound24` at that constrained `t`.
4. **Exact list equality for ledger nullifier alignment.** In [FUNDS.md](FUNDS.md), `O2` assumed only `Nodup(committed) -> Nodup(ledger)`. In [funds2/CheckpointProvenance24.lean](funds2/CheckpointProvenance24.lean), we prove exact list equality `ledgerNullifiers24 (forestTraceEvents24 ops st steps) = forestStepNullifiers24 steps` (`pinned_pool_ledger_nullifier_alignment_24`), and transport `Nodup` across an injective 40-byte nullifier serialisation (`List.Nodup.of_map`).
5. **Non-vacuous five-step execution history with a rejected double spend.** In [FUNDS.md](FUNDS.md), `nonvacuity_theoremA5_V2_unconditional` used an empty history and a colliding placeholder hash. In [funds2/NonVacuity24.lean](funds2/NonVacuity24.lean), we construct a concrete five-step history (`AS2I`, `AS2D` deposit `1,000`, `AS2C` checkpoint `0`, `ASQ2` withdrawal `400` with fee `37` and change `563`, and a rejected `ASQ2` double-spend attempt using the `V2-PIN-1` bump-255/254 attack) over a non-trivial probability space (`Ω = Bool`) and invoke `v2_pin1_bump_exploit_impossible` live on the post-withdrawal physical state under pinned `AspisV2Pool` code.

## 2. Headline Theorems and Obligations `O1` Through `O6`

In [funds2/TheoremA5V2Pin2.lean](funds2/TheoremA5V2Pin2.lean), we assemble one deterministic theorem and two probabilistic campaign theorems over a `PinnedV2PoolRun24` execution bundle for a tracked native-SOL pool master and native vault `nv` (`program_id != system`):

- `theoremA5_V2_pin2_deterministic` proves unconditionally for every run from clean `AS2I` genesis that committed 40-byte marker nullifiers and projected ledger nullifiers are duplicate-free, every committed nullifier's unique B1 `create_with_seed` marker is occupied in `sAfter`, every tracked native vault retains Pool ownership, empty data, and its rent-exempt floor, physical vault lamports satisfy `sInit(nv).lamports + 1,000,000 * totalDeposited <= sAfter(nv).lamports + 1,000,000 * (totalWithdrawn + totalFees)`, and every terminal spend authenticates a strictly earlier checkpoint whose leaves came from strictly earlier deposits or spends. Whenever neither `MissingSpendWitness24` nor `SeqPoseidon2Break24` occurs, exact UTXO conservation (`totalDeposited = totalWithdrawn + totalFees + unspentValue`), no unearned payout (`totalWithdrawn + totalFees <= totalDeposited`), and physical vault solvency (`sInit(nv).lamports <= sAfter(nv).lamports`) hold (`FundsConservedAndSolvent24`).
- `theoremA5_V2_pin2_campaign` lifts `theoremA5_V2_pin2_deterministic` over any finite probability space `Ω` with at most `N` committed ledger events per sample, invoking `V2.Sound.campaign` and `CollisionBound24` at constrained `t = v2FundsPoseidonWork U Q k N` to bound `prob (¬ FundsConservedAndSolvent24)` by `v2FundsCampaignBound U Q k N = Q * readLimit + k * submitLimit + J (Q + 1369 * k) + epsP2Coll24 (v2FundsPoseidonWork U Q k N)`, alongside `V2.Sound.R < V2.Sound.unit133`.
- `theoremA5_V2_pin2_byteOracle` instantiates the byte-oracle path directly from refereed `V2.Cost2.v2_costed_campaign_byteOracle_proved` (zero `BCH25_Theorem_4_6` premise) over `Exchange.Words Q`, bounding `prob (¬ FundsConservedAndSolvent24)` by `Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N)`, with `factor * readLimit < V2.Sound.R < V2.Sound.unit133`.

### Status ledger for obligations `O1` through `O6`

| Obligation | Status in [FUNDS.md](FUNDS.md) (`V2-PIN-1`) | Status in `FUNDS2.md` (`V2-PIN-2`) | Primary proved theorems in [funds2/](funds2/) | Remaining obligations (exact Lean text in Section 3) |
|---|---|---|---|---|
| `O1` (Nullifier-marker uniqueness) | Open (abstract state machine) | **Discharged** against pinned `AspisV2Pool/Funs.lean` (`19acebaa`) | `process_pair_forest_terminal_w24_rejects_wrong_len`, `v2_pin1_five_byte_hint_rejected`, `marker_address_24_deterministic`, `isDerivedMarker24_unique`, `classify_marker_24_rejects_occupied`, `prepare_marker_account_24_sound`, `prepare_marker_account_24_rejects_wrong_key`, `write_marker_image_sets_occupied`, `v2_pin1_bump_exploit_impossible`, `pinned_pool_no_double_spend_24` | Whole-processor dispatch wiring from `process_instruction` to `PinnedPoolTxStep24` |
| `O2` (Ledger nullifier alignment) | Open (assumed `Nodup -> Nodup`) | **Discharged** (exact list equality) | `pinned_pool_ledger_nullifier_alignment_24` (`ledgerNullifiers24 = forestStepNullifiers24`), `List.Nodup.of_map` via injective `nfToBytes` | Cross-layer extraction of `hNullifierAlign` from whole-processor trace |
| `O3` (Native-SOL vault custody) | Open (modus ponens, unlinked lamports) | **Discharged** against pinned `AspisV2Pool/Funs.lean` (`19acebaa`) | `native_sol_unit_eq_million`, `value_to_base_units_native_eq`, `plan_native_withdrawal_some_sound`, `plan_custody_transfers_w24_withdrawal_native_sound`, `nativeVault_after_withdrawal_and_fee`, `pinned_pool_native_vault_custody_and_accounting_24`, `no_unearned_physical_vault_payout_24` | Whole-processor dispatch wiring to `PinnedVaultTxStep24` and `hDepositAlign`/`hWithdrawnAlign`/`hFeeAlign`; SPL vault custody remains outside native-SOL scope |
| `O4` (Checkpoint root provenance) | Unsatisfiable on `V2-PIN-1` (`a0f5175f` lacked `AS2I`/`AS2D`/`AS2C`) | **Discharged** at pinned-helper and forest-trace level (`AS2I`/`AS2D`/`AS2C`/`ASQ2`) | `pair_empty_roots_24_zero`, `pair_forest_global_root_24_pool_sound`, `check_inputs_identity_w24_sound`, `compute_deposit_append_w24_sound`, `verify_return_data_w24_sound`, `pinned_pool_checkpoint_provenance_24` | `PoolCompressMatches24`, `PoolNoteCommitmentMatches24`, `append_one_24_pool` frontier loop invariant, verifier afterstate append correspondence, whole-processor dispatch to `ValidForestTrace24` |
| `O5` (Verifier extraction soundness) | Open (assumed probability bound) | **Reduced** to refereed `BCHLink.Cost` (`v2_costed_campaign_byteOracle_proved`) and `Sound.Campaign` (`V2.Sound.campaign`) | `o5_reduction_byteOracle`, `o5_reduction_campaign`, `o5_o6_combined_byteOracle`, `o5_o6_combined_campaign` | `O5_ByteOracleCpiBridge` or `O5_CampaignCpiBridge` (CPI syscall binding across `AspisV2Pool` and `AspisV2`, plus `f5w24` AIR-to-`SpendRelation24` witness composition) |
| `O6` (Poseidon2-24 collision / zero-preimage) | Open (assumed bound, unconstrained `t`) | **Reduced** to `BoundedCollision.CollisionBound24` at constrained `t = v2FundsPoseidonWork U Q k N` | `ledgerQueries24_charge_le`, `genesis_forestTrace_checkpoint_leaves_le`, `seqPoseidon2Break24_imp_wins24`, `epsP2Coll24_eq_poseidonBound_zero`, `o6_reduction_to_collisionBound24` | Cryptographic assumption `CollisionBound24` at constrained work `U + 513 * Q + 98,595,259,726 * k` and allowance `199 * N + 421 * N^2` |

### Why the `V2-PIN-1` marker double-spend exploit is provably impossible

In `V2-PIN-1` (`a0f5175f...`), `ASQ2` accepted a 434-byte instruction payload carrying a 5-byte bump-hint tail whose first byte selected a caller-chosen off-curve PDA bump for the nullifier marker, letting an attacker reuse one nullifier across distinct marker addresses (`255`, `251`, `248`) and drain victim funds ([V2-PIN-2.md](V2-PIN-2.md) Section 2). Over pinned `AspisV2Pool/Funs.lean` (`19acebaa...`), [funds2/MarkerUniqueness24.lean](funds2/MarkerUniqueness24.lean) proves three linked results directly on the extracted Rust code:

1. `process_pair_forest_terminal_w24_rejects_wrong_len` and `v2_pin1_five_byte_hint_rejected` prove that `process_pair_forest_terminal_w24` rejects any instruction whose length differs from `433` bytes (`429 + 4`), including the legacy `434`-byte `V2-PIN-1` five-byte-hint layout, with `ProgramError.InvalidInstructionData`.
2. `marker_address_24_deterministic` and `isDerivedMarker24_unique` prove that `pair_forest_w24.marker_address_24` calls `Pubkey::create_with_seed` on the deterministic ASCII seed produced by `marker_seed_24(master, nullifier)` with zero caller-supplied bump input, so two marker keys derived for the same `(program_id, master, nullifier)` triple are equal (`k1 = k2`).
3. `prepare_marker_account_24_sound`, `prepare_marker_account_24_rejects_wrong_key`, `classify_marker_24_rejects_occupied`, and `v2_pin1_bump_exploit_impossible` prove that once a first spend writes the 48-byte `ASNF24V1` image to the unique B1 marker address `k_B1`, every subsequent call to `prepare_marker_account_24` for the same nullifier fails: supplying any alternate-bump PDA key `k_alt != k_B1` is rejected with `InvalidNullifierMarkerAccount` before marker inspection, and supplying `k_B1` itself is rejected because `classify_marker_24` rejects any Pool-owned marker account whose data is non-empty.

## 3. Exact Lean Text of Remaining Obligations

We record the exact Lean signatures of every obligation that remains open before end-to-end 128-bit security holds on the compiled Solana binaries.

### 3.1 Cross-crate CPI and witness-extraction bridge (`O5`)

The two deterministic event inclusions in [funds2/SoundnessReduction24.lean](funds2/SoundnessReduction24.lean#L577-L631) isolate the remaining link between a committed `ASQ2` terminal spend on pinned `AspisV2Pool` and the refereed verifier soundness theorems (`BCHLink.Cost` and `Sound.Campaign`). Note that `AspisV2Pool/TypesExternal.lean` and `AspisV2/TypesExternal.lean` both declare top-level `core.str.error.Utf8Error` and Solana SDK types, so importing both generated crates into one Lean file requires namespace-scoped re-extraction in a future pin.

```lean
-- Byte-oracle path (zero BCH25_Theorem_4_6 premise)
def O5_ByteOracleCpiBridge (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24) : Prop :=
  ∀ y : Exchange.Words Q,
    MissingSpendWitness24 ops (events y) (extW y) →
    v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
      (Exchange.byteRun u Q [] y)

-- General campaign path (arbitrary finite Ω)
structure O5_CampaignCpiBridge {Ω : Type} [Fintype Ω] (Q k : ℕ)
    (ops : HashOps24)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24) where
  read : Fin Q → Test → Finset Ω
  submit : Fin k → Test → Finset Ω
  sha : ℕ → Finset Ω
  weight : Fin Q → Test → ℚ
  pos : ∀ j i, 0 ≤ weight j i
  total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1
  reads : ∀ j i, V2.Sound.prob (read j i) ≤ weight j i * Sound.cost i
  submissions : ∀ j i, V2.Sound.prob (submit j i) ≤ Sound.cost i
  binding : ∀ i ∈ Finset.range (Q + 1369 * k),
    V2.Sound.prob (sha i) ≤ ((i : ℚ) + 2 * ((i : ℚ) + 1)) / 2 ^ 256
  accounted :
    (Finset.univ.filter fun ω => MissingSpendWitness24 ops (events ω) (extW ω)) ⊆
      (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
      (Finset.range (Q + 1369 * k)).biUnion sha
```

### 3.2 Width-24 Poseidon2 algebraic correspondence and Pool trace assembly (`O4` and dispatch)

In [funds2/CheckpointProvenance24.lean](funds2/CheckpointProvenance24.lean#L73-L86), `pair_forest_global_root_24_pool_sound` and `compute_deposit_append_w24_sound` are proved parametrically over two algebraic correspondence predicates for the Pool's width-24 Poseidon2 implementations:

```lean
def PoolCompressMatches24 (ops : HashOps24) : Prop :=
  ∀ (l r out : Array aspis_core.field.M31 10#usize),
    pair_forest_w24.merkle_node_compress_24_pool l r = .ok out →
    digest24OfArray out = ops.nodeCompress (digest24OfArray l) (digest24OfArray r)

def PoolNoteCommitmentMatches24 (ops : HashOps24) : Prop :=
  ∀ (owner_key : Array aspis_core.field.M31 10#usize) (amount : U32)
    (asset_id : aspis_core.field.M31) (salt cm : Array aspis_core.field.M31 10#usize),
    pair_forest_w24.note_commitment_24_pool owner_key amount asset_id salt = .ok cm →
    digest24OfArray cm =
      ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24) (asset_id.val : M24)
        (digest24OfArray salt)
```

Three additional Pool-side refinement steps remain before `PinnedV2PoolRun24` is constructed automatically from an arbitrary Agave transaction sequence invoking `AspisV2Pool.processor.process_instruction`:

1. Proving that the 20-level frontier update loop `pair_forest_w24.append_one_24_pool` preserves the invariant `tree.root = subtreeAt ops.nodeCompress zeroDigest24 20 0 leaves` on every `AS2D` append.
2. Proving that the verifier return-data `afterstate.next_root` accepted by `verify_return_data_w24` equals `subtreeAt ops.nodeCompress zeroDigest24 20 0 (laneLeaves ++ [terminalPairLeaf24 ops pub])` (part of the verifier-side `f5w24` statement refinement).
3. Constructing `PinnedV2PoolRun24` (its `markerTxs`, `vaultTxs`, `forestSteps`, and cross-layer alignment fields `hNullifierAlign`, `hDepositAlign`, `hWithdrawnAlign`, `hFeeAlign`) by case-splitting top-level `process_instruction` dispatch across `AS2I`, `AS2D`, `AS2C`, `ASQ2`, V1 instructions, and non-Pool instructions.

### 3.3 Cryptographic Poseidon2 collision assumption (`O6`)

In `theoremA5_V2_pin2_campaign` and `theoremA5_V2_pin2_byteOracle`, `O6` is reduced to `BoundedCollision.CollisionBound24` instantiated at the constrained work budget:

```lean
CollisionBound24 prob
  ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
  (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
  (f1CollisionAllowance24 N)
  (fun ω => ledgerQueries24 ops (run ω).events (extW ω))
```

where `C_log = 513`, `C_acc = 98,595,259,726`, and `f1CollisionAllowance24 N = 199 * N + 421 * N^2`. This is the V2 analogue of V1's standard random-permutation collision and zero-preimage assumption (`SOUND-LEDGER.md` F1/Poseidon2 assumption) rather than an unconstrained probability bound.

## 4. Constrained Poseidon2 Work `t` and Proved Numerical Bounds

In [funds2/SoundnessReduction24.lean](funds2/SoundnessReduction24.lean), we prove three deterministic upper bounds on the ledger collision-search query charge `ledgerQueries24` for a history of at most `N` committed events starting from clean `AS2I` genesis:

- `genesis_forestTrace_checkpoint_leaves_le` proves automatically (without an extra leaf-count assumption) that every `.checkpoint ls` event in a trace from `AS2I` genesis satisfies `totalLaneLeaves ls <= events.length <= N`.
- `subtreeCompressPairs_length_le` and `forestCompressPairs_length_le` prove that recomputing the 8-lane depth-20 Merkle forest plus its 3-level super-tree over `L` total leaves evaluates at most `421 * L + 167` calls to `nodeCompress`.
- `ledgerQueries24_charge_le` proves that the total permutation charge of `ledgerQueries24` across all `noteCommitment`, `ownerKey`, `merklePathFold`, and `forestCompressPairs` evaluations is at most `f1CollisionAllowance24 N = 199 * N + 421 * N^2`.

Adding the adversary's off-chain Poseidon2 queries `U` and the proved shared-trie extractor work `C_log * Q + C_acc * k` from refereed `Cost2.Security` gives the constrained work budget:

```text
v2FundsPoseidonWork U Q k N = U + 513 * Q + 98,595,259,726 * k + 199 * N + 421 * N^2
```

and the campaign bound:

```text
v2FundsCampaignBound U Q k N = Q * readLimit + k * submitLimit + J (Q + 1369 * k) + epsP2Coll24 (v2FundsPoseidonWork U Q k N)
```

where `epsP2Coll24 t = Cost2.Security.poseidonBound t 0` is proved as an exact rational equality (`epsP2Coll24_eq_poseidonBound_zero`). Every bound in the table below is **proved** in Lean (`SoundnessReduction24.lean`, standard axioms `[propext, Classical.choice, Quot.sound]` only), with raw failure probability and work-normalised security listed separately.

| Regime (`U = 0`, proved in `SoundnessReduction24.lean`) | `Q` | `k` | `N` | Constrained `t = v2FundsPoseidonWork` | Proved Lean upper bound on `v2FundsCampaignBound` | Raw `-log2(ε)` (lower bound) | Work-normalised `log2(Q / ε)` (lower bound) |
|---|---:|---:|---:|---:|---|---:|---:|
| Single submission (`v2_funds_single_submission_133_bits`) | `0` | `1` | `1,024` | `99,036,909,294` (`< 2^37`) | `< 1 / 2^133` | `> 133` bits | n/a |
| V1-scale campaign (`v2_funds_campaign_Q64_k20_N20`) | `2^64` | `2^20` | `2^20` | `~9.46 * 10^21` (`< 2^74`) | `< 1 / 2^69` | `> 69` bits | `> 133` bits |
| V2 high-work campaign (`v2_funds_campaign_Q96_k20_N20`) | `2^96` | `2^20` | `2^20` | `~4.06 * 10^31` (`< 2^106`) | `< 1 / 2^37` | `> 37` bits | `> 133` bits |
| Uniform family (`v2_funds_campaign_power_bound`) | `2^e` (`64 <= e <= 96`) | `2^20` | `2^20` | `513 * 2^e + ~1.03 * 10^17 + ~4.63 * 10^14` | `< 1 / 2^(133 - e)` | `> 133 - e` bits | `> 133` bits |

As noted in [PROOF128.md](PROOF128.md) and [REFEREE-FUNDS.md](REFEREE-FUNDS.md), the quadratic SHA-256 birthday term `J(Q + 1369 * k)` crosses `1/2` at `log2(Q) = 127.190366` (all-reads attack, `k = 0`) and `log2(k) = 116.788599` (submissions counted once, `Q = 0`).

## 5. Runtime Row Audit (V1 Owner-Adopted vs Proposed Only)

Following the V1 trust-ledger policy (`e2e-sound:docs/end-to-end/SOUND-LEDGER.md`), [funds2/RuntimeRows24.lean](funds2/RuntimeRows24.lean) separates Solana SDK and runtime rows strictly into rows already adopted by the owner for V1 and rows marked **PROPOSED ONLY (NOT ADOPTED)**. Every headline theorem in `MarkerUniqueness24.lean`, `VaultCustody24.lean`, `CheckpointProvenance24.lean` (`O2`/`O4`), `TheoremA5V2Pin2.lean`, and `NonVacuity24.lean` uses **zero** proposed rows.

| Row in [funds2/](funds2/) | Classification | V1 `SOUND-LEDGER.md` provenance | Used by headline theorems? |
|---|---|---|---|
| `PoolPubkeyEqRow` | V1 owner-adopted | `AspisContracts.SdkTypeModels.poolPubkeyEq` (`E2EAssembly.lean:105`) | Yes (`MarkerUniqueness24`, `VaultCustody24`, `CheckpointProvenance24`) |
| `PoolPubkeyBytesRow` | V1 owner-adopted | `AspisContracts.SdkTypeModels.poolPubkeyBytes` (`E2EAssembly.lean:106`) | Yes (`AdoptedV1SdkRows24`) |
| `PoolBorrowCarried24` | V1 owner-adopted | `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried` (`E2EAssembly.lean:133`) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `PoolLamportsCarried24` | V1 owner-adopted | `PoolLamportsCarried` (`E2EAssembly.lean:134`) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `DataIsEmptyLinkRow24` | V1 owner-adopted | `E2EAdopted20261213.DataIsEmptyLink` (13 Dec 2026, line 200) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `PoolAccountInfoCloneRow24` | V1 owner-adopted | `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` (`E2EAssembly.lean:107`) | Yes (`AdoptedV1SdkRows24`) |
| `WriteAccountDataEffect24` | V1 owner-adopted | `AspisContracts.AccountWriteBoundary.poolWriteData` / `poolFrame12` (`E2EAssembly.lean:128-129`) | Yes (`MarkerUniqueness24`) |
| `TransferLamportsEffect24` | V1 owner-adopted | `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` (`E2EAssembly.lean:130-131`) | Yes (`VaultCustody24`) |
| `PreprocessFeePayerOwnerRow24` | V1 owner-adopted | `PreprocessFeePayerOwnerRow` (13 Dec 2026, line 782) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `AtomPoolOwnerWriteRow24` | V1 owner-adopted | `AtomPoolOwnerWrite` (10-11 Dec 2026, lines 612, 776) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `FailedTransactionRollbackRow24` | V1 owner-adopted | `FailedTransactionRow43` (lines 612, 776) | Yes (`MarkerUniqueness24`, `VaultCustody24`) |
| `ClusterRentMinRow24` | V1 owner-adopted | `ClusterRentMinAt` (lines 612, 776) | Yes (`VaultCustody24`) |
| `SignedCopyCpiReadbackRow24` | V1 owner-adopted | `SignedCopyCpiReadbackRow32` (13-14 Dec 2026, line 767) | Available (retargeted to `AccountCopyV1`) |
| `SignedCopyOwnerAndAccountReadbackRow24` | V1 owner-adopted | `SignedCopyOwnerAndAccountReadbackRow32` (19 Dec 2026, Section 25) | Available (retargeted to `AccountCopyV1`) |
| `StdBoxArrayFromVec8Preserve24` | V1 owner-adopted | `StdBoxArrayFromVec8Preserve` (19 Dec 2026, Section 25) | Available (retargeted to `AspisV2Pool`) |
| `ProposedSliceArrayEq8Row` | **PROPOSED ONLY (NOT ADOPTED)** | None (`Slice.Insts.CoreCmpPartialEqArray.eq`, `RuntimeRows24.lean:288`; sat/refutable proved) | **No** (unused by every headline theorem; needed only to refine a marker rejection specifically to `NullifierAlreadyConsumed`) |
| `ProposedOptionEqU64Row` | **PROPOSED ONLY (NOT ADOPTED)** | None (`Option<u64>::eq`, `AspisV2Pool/FunsExternal.lean:70`, `CheckpointProvenance24.lean:287`; sat/refutable proved) | **No** (unused by every headline theorem; needed only for `live_seq + 1 == afterstate.next_pair_index` inside `verify_return_data_w24_seq_sound_proposed`) |

## 6. Non-Vacuity Witness Over a Five-Step Execution History

In [funds2/NonVacuity24.lean](funds2/NonVacuity24.lean), `non_vacuity_v2_pin2_five_step_history` instantiates both `theoremA5_V2_pin2_deterministic` and `theoremA5_V2_pin2_campaign` over a concrete five-step history under the pinned `AspisV2Pool` code (`19acebaa...`), with a non-trivial probability space (`Ω = Bool`, uniform measure `1/2` per point), an explicit injective 40-byte nullifier serialisation (`nfToBytesCanonical24_injective`), and a proved collision-free and zero-free `HashOps24` instantiation (`witnessOps24`, `witnessEvents_no_poseidon_break`):

1. **Step 1 (`AS2I`, genesis):** initialises the native-SOL pool master with empty lanes and native vault `nv` holding `890,880` lamports (`rentMin = 890,880`, Pool-owned, empty data).
2. **Step 2 (`AS2D`, deposit):** deposits `1,000` native SOL base units (`1,000,000,000` lamports) into lane `0`, bringing physical vault balance from `890,880` to `1,000,890,880` lamports.
3. **Step 3 (`AS2C`, checkpoint):** publishes checkpoint sequence `0` over the 8-lane forest root containing the deposited pair leaf in lane `0`.
4. **Step 4 (`ASQ2` #1, committed withdrawal):** spends the deposited note with withdrawal `400`, relayer fee `37`, and change note `563` (`400 + 37 + 563 = 1,000`), verified against the 24-level Merkle path (`witnessSpendW0_relation`). The Pool writes the 48-byte `ASNF24V1` marker image at the unique B1 `create_with_seed` address `k_B1` and debits `437,000,000` lamports from the vault (`1,000,890,880 -> 563,890,880 >= 890,880`).
5. **Step 5 (`ASQ2` #2, rejected `V2-PIN-1` double-spend attempt):** attempts a second spend of the same nullifier (`txCommitted = false`, rolled back under `FailedTransactionRollbackRow24`, leaving the vault at `563,890,880` lamports and `k_B1` occupied). Furthermore, `non_vacuity_v2_pin2_five_step_history` invokes `MarkerUniqueness24.v2_pin1_bump_exploit_impossible` live on `run.sAfter`, proving directly against pinned `AspisV2Pool.pair_forest_w24.prepare_marker_account_24` that neither an alternate-bump PDA key (`bump 255` or `bump 254`, `k_alt != k_B1`) nor replaying `k_B1` itself can succeed.

## 7. Clean-Room Replay Receipts and Axiom Audit

We compiled all seven modules sequentially from an empty object directory on `BUILD_HOST` using [funds2/check_funds2.sh](funds2/check_funds2.sh) (`Lean 4.36.0-rc2`, `-j1 -M7000 -DElab.async=false`), each inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup against the pinned `V2-PIN-2` `AspisV2Pool` (`19acebaa...`), `funds`, `BCHLink`, `Geom`, `lean436`, `Cost`, `Cost2`, and `Aeneas` libraries. Full machine-generated receipts are recorded in [funds2/runs.tsv](funds2/runs.tsv) and [funds2/axioms.txt](funds2/axioms.txt). Every module exited `0` with zero errors, zero warnings, zero `sorry`, zero `native_decide`, and zero swap; total wall time was `26.90` s and maximum peak RSS was `4,357,920` KiB (`4.16` GiB).

| Module (`BUILD_HOST`, rev `e1bce0bd9a9`, **measured**) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | `#print axioms` audit (`axioms.txt`) |
|---|---:|---:|---:|---:|---|---|
| [funds2/RuntimeRows24.lean](funds2/RuntimeRows24.lean) | `0` | `1.32` | `2,708,496` | `0` | `25d0f9bd4651` | Standard 3 + pinned `AspisV2Pool` SDK externals (`Pubkey`, `Pubkey.eq`) |
| [funds2/MarkerUniqueness24.lean](funds2/MarkerUniqueness24.lean) | `0` | `3.99` | `2,744,664` | `0` | `717ca637d91e` | Standard 3 + pinned `AspisV2Pool` externals (`V2-PIN-2` `pool-boundaries.txt`) |
| [funds2/VaultCustody24.lean](funds2/VaultCustody24.lean) | `0` | `2.38` | `2,744,904` | `0` | `cbbc2b87b7d5` | Standard 3 + pinned `AspisV2Pool` externals (`V2-PIN-2` `pool-boundaries.txt`) |
| [funds2/CheckpointProvenance24.lean](funds2/CheckpointProvenance24.lean) | `0` | `2.77` | `2,850,384` | `0` | `70d13a427313` | Standard 3 + pinned `AspisV2Pool` externals (`O2`/`O4` theorems use standard 3 only) |
| [funds2/SoundnessReduction24.lean](funds2/SoundnessReduction24.lean) | `0` | `5.24` | `4,357,920` | `0` | `1f3b1765c39a` | **`[propext, Classical.choice, Quot.sound]` only** (zero `BCH25`, zero custom axioms) |
| [funds2/TheoremA5V2Pin2.lean](funds2/TheoremA5V2Pin2.lean) | `0` | `1.82` | `4,283,292` | `0` | `03ef8996248d` | Standard 3 + pinned `AspisV2Pool` B1 marker externals (`create_with_seed`, `hashv`, `from_utf8`) |
| [funds2/NonVacuity24.lean](funds2/NonVacuity24.lean) | `0` | `9.38` | `4,345,488` | `0` | `3140288d32eb` | Standard 3 + pinned `AspisV2Pool` externals (live `prepare_marker_account_24` call) |

## 8. Where This Comes From

All modules, scripts, and receipts live on branch `v2-128-funds2` under [funds2/](funds2/) (`RuntimeRows24.lean`, `MarkerUniqueness24.lean`, `VaultCustody24.lean`, `CheckpointProvenance24.lean`, `SoundnessReduction24.lean`, `TheoremA5V2Pin2.lean`, `NonVacuity24.lean`, `check_funds2.sh`, `runs.tsv`, `axioms.txt`) and in this report [FUNDS2.md](FUNDS2.md). They target the `V2-PIN-2` Pool pin ([V2-PIN-2.md](V2-PIN-2.md), Pool ELF `af42551c...`, `AspisV2Pool/Funs.lean` `19acebaa...`), the `V2-PIN-1` verifier pin ([V2-PIN.md](V2-PIN.md), Verifier ELF `86bd5702...`, `AspisV2/Funs.lean` `d43f8547...`), and the refereed `BCHLink` (`BCHLink/Cost.lean`), `Cost2` (`Cost2/Security.lean`), and `lean436` (`Sound/Campaign.lean`) Lean libraries. To reproduce the clean-room compilation on `BUILD_HOST`, export `AENEAS_LEAN`, `LEAN_BIN`, `PIN2_POOL_LIB`, `FUNDS_LIB`, `BCHLINK_LIB`, `FWD8_LIB`, `PORT436_LIB`, `XCOST_LIB`, and `XCOST2_LIB` and execute `bash docs/v2-128/funds2/check_funds2.sh WORK_DIR`.
