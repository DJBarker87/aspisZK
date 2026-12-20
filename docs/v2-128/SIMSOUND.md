# Simulation Soundness and Redirect Resistance for Aspis V2 (`P16`)

In `docs/v2-128/lean/P16` (`8,448` lines across `9` Lean 4.32 modules, targeting `V2-PIN-1` with verifier of record ELF `86bd5702` and `AspisV2/Funs.lean` `d43f8547`; earlier ELF `26413556` is superseded), we proved witness-free simulation extractability, simulation unforgeability, and field-level redirect resistance for Aspis V2 in the byte random-oracle model. An adaptive attacker who observes up to `n` honest V2 proofs produced by `Wire.real` and makes at most `r <= q + 1369 * k + 2^28 * p` random-oracle queries produces an accepting V2 proof for a fresh public statement `(p', env')` (one whose `2,037`-byte public serialisation differs from every honest payment queried during the campaign) from which no valid witness is extracted in the simulated pure-oracle world with probability at most `simSoundBound n r q k p`. At the V2 owner campaign budget (`q = 2^96`, `n = k = p = 2^20`, `r <= 2^96 + 1369 * 2^20 + 2^28 * 2^20`), we proved in Lean that `simSoundBound < (6591 / 10000) * 2^-37 < 2^-37.60` (raw) and `simSoundBound / 2^96 < (6591 / 10000) * 2^-133 < 2^-133.60` (`(simSoundBound / 2^96)^5 < 2^-668`, strictly exceeding `133.60` work-normalised classical bits without grinding). Every public theorem in `P16` compiles in Lean 4.32 with zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and Lean non-vacuity instantiations on the real P15 masked withdrawal witness.

Target not yet established. Section 7 records the remaining obligations outside the `P16` byte-ROM proof.

## 1. Security definitions and comparison with V1 (`theoremB6`)

In Aspis V1, the end-to-end redirect-resistance theorem `theoremB6` (F2) rules out an attacker who sees honest proofs and forges a proof for a changed payment destination, amount, fee, nullifier, or other public field without knowing a valid witness. The V2 formalisation in `docs/v2-128/lean/P16/SimSound.lean` proves the corresponding theorem directly against the V2 byte-level random-oracle campaign model (`Wire.real` and `Wire.interact` from `P14`) and the V2 strict byte-level soundness and witness-extraction model (`P10` and `P16/AdaptiveSound.lean`).

Let `family : I -> PublicPayment` index honest payments, let `w` supply valid honest witnesses satisfying `RealWitnesses e family w actOf`, and let `t : Client I V n r` be an adaptive attacker making up to `n` proof queries and `r` external random-oracle queries. We wrap `t` with `record t [] []` (`P16/SimOracle.lean`) so the observed view `projectView` pairs the attacker's byte-oracle query trace `tr_ask` (of length `r`) with the exact list `qs` of honest payment indices queried. Given any statement predicate `Pred : Payment.Public -> Envelope -> Prop`, we define three events:

1. `freshPredicate family Pred qs p' env'` holds when `Pred p' env'` holds and `publicBytes p' env' != publicBytes (family i).data (family i).envelope` for every `i` in `qs`.
2. `freshForged family e D packing layout Pred r (tr_ask, qs)` holds when there exist `(p', env')` satisfying `freshPredicate family Pred qs p' env'` and `acceptsOnTrace e D packing layout p' env' r tr_ask` (`Payment.validate p' = some p'.toStatement`, a recorded transcript `log`, coin extraction `success`, a valid `parseProof`, Merkle `Nodes`, matching `claims`, and `Accept` on `Payment.completeAir p'.toStatement D`).
3. `simExtracted family e D packing layout scan Pred t sw` holds on a simulated-world sample `sw = (omega, w_pure)` drawn from `simWorldLaw e n r` when the deterministic pure-oracle execution trace `res.tr_pure_final` of length `Q = r + 1124 * n` contains both an accepting proof and an extracted `Valid (Payment.relation p'.toStatement D)` witness returned by `IOP.extract` for some `(p', env')` satisfying `freshPredicate family Pred res.qs p' env'`.

Under `queries : r <= q + 1369 * k + 2^28 * p`, `hreal : RealWitnesses e family w actOf`, `hp : Run.Paths layout`, `C0 : Codes D`, and `bch : BCH25_Theorem_4_6 G`, theorem `V2.SimSound.simSoundExtractable` proves:

```text
Pr[Real: freshForged] <= Pr[SimWorld: simExtracted] + simSoundBound n r q k p
```

When `Pred` selects statements admitting no valid witness (`forall p' env', Pred p' env' -> not exists y, Valid (Payment.relation p'.toStatement D) y`), theorem `V2.SimSound.simSoundUnforgeable` proves that `Pr[SimWorld: simExtracted] = 0`, yielding the direct unforgeability bound `Pr[Real: freshForged] <= simSoundBound n r q k p`.

Because `P16/Binding.lean` proves that `publicBytes` injects every public payment and envelope field into its `2,037`-byte layout, `P16/SimSound.lean` derives nine field-specific redirect-resistance corollaries (`redirect_recipient`, `redirect_destination`, `redirect_delivery`, `redirect_amount`, `redirect_fee`, `redirect_nullifier`, `redirect_payout`, `redirect_asset`, and `redirect_transfer`) from `redirect_resistance_of_fresh`. Changing any one of those fields on an honest withdrawal or transfer produces a fresh `publicBytes` value, so no attacker can redirect an observed honest V2 proof to a new recipient, destination, delivery address, payout address, amount, fee, nullifier, asset, or payment mode without either triggering witness extraction for the redirected statement or paying the `simSoundBound` probability budget.

## 2. Public-statement and recipient binding in the V2 transcript

Redirect resistance depends on the first transcript hash binding the entire public payment and settlement envelope before any verifier challenge is squeezed. In the V2 Rust/Python specification (`docs/v2-128/bincu_gaff.py:1125-1188`), `read_state_f5` initialises the Fiat-Shamir state by computing SHA-256 over the concatenation of `r1_wire::DOMAIN`, `DOMAIN_TAG`, the domain separator byte `0`, the 4-byte little-endian length `2037`, the `2,037`-byte `public_bytes` buffer, and the 32-byte `c1_root` commitment. Every subsequent transcript row absorbs its tagged frame before squeezing any challenge digest, leaving zero binding gap as recorded in `docs/v2-128/REFEREE-LEAN-P8.md`.

In `docs/v2-128/lean/P16/Binding.lean`, we formalised the exact byte-level injectivity of `publicBytes p env` against `P9/Wire.lean`:

| Theorem in `P16/Binding.lean` | Binding property proved |
|---|---|
| `publicBytes_binds_payment` | Equal `publicBytes p1 env1 = publicBytes p2 env2` implies identical `payment` slice (`316` bytes), identical `envelope` fields (`delivery`, `root`, `treeCount`, `merkleFrontier`), and identical `Payment.Public` fields for valid payments. |
| `publicBytes_ne_of_recipient_ne` | Changing `recipient` on a transfer (`transfer = true`) changes `publicBytes`. |
| `publicBytes_ne_of_destination_ne` | Changing `destination` on a withdrawal (`transfer = false`) changes `publicBytes`. |
| `publicBytes_ne_of_delivery_ne` | Changing `env.delivery` changes `publicBytes`. |
| `publicBytes_ne_of_amount_ne` | Changing `amount` on a withdrawal (`transfer = false`) changes `publicBytes`. |
| `publicBytes_ne_of_fee_ne`, `publicBytes_ne_of_nullifier_ne`, `publicBytes_ne_of_payout_ne`, `publicBytes_ne_of_asset_ne`, `publicBytes_ne_of_transfer_ne` | Changing `fee`, `nullifier`, `payout`, `asset`, or `transfer` unconditionally changes `publicBytes`. |
| `normStmt_eq_of_publicBytes_eq` | Equal `publicBytes` on valid payments implies identical normalised `Payment.Statement`, identical `completeAir`, and identical `Payment.relation`. |
| `absorb_ne_leaf_and_branch` | Initial absorption keys (`2,139` bytes) and subsequent transcript keys (`38 + tag + payload` bytes) are disjoint from Merkle leaf keys (`194` or `546` bytes) and Merkle internal branch keys (`66` bytes). |
| `fresh_initialKey_ne_publicLog` | For any fresh `(p', env')`, the initial absorption preimage `header ++ publicBytes p' env' ++ c1_root` differs from every programmed transcript key of every honest payment in `qs`. |

## 3. Proof architecture across the nine `P16` modules

The proof moves from the real multi-proof campaign `Wire.real` to a pure byte random-oracle execution of length `Q = r + 1124 * n` in four explicit stages, tracking every simulator-programmed hash so that programmed answers can never be reused in a forgery for a fresh statement.

### Stage 1: Real campaign to ideal simulator (`campaignPrivacy`)

Applying `Close.map` to `P14`'s `campaignPrivacy` theorem replaces `Wire.real e family w (record t [] [])` with the ideal simulated campaign `Wire.interact e family (record t [] []) start` at statistical distance at most `Joint.campaignBound n q k p`. In `Wire.interact`, each of the `n` honest proof queries runs `simulate`, which generates an independent simulated transcript and Merkle tree openings without touching the honest witnesses, and writes both transcript keys and disclosed Merkle node keys into the programmed oracle store.

### Stage 2: Moving disclosed Merkle hashes onto the pure random oracle (`P16/SimCore.lean`, `P16/SimOracle.lean`)

The ideal simulator `Wire.interact` programmes both transcript keys (up to `245` keys per proof) and disclosed Merkle leaf/branch keys (at most `1,124` vertices per proof: `disclosedVerts_length_le`). In `P16/SimCore.lean`, we factored `simulate` through `simCore` (`simulate_eq_bind_simCore`), isolating the exact set `disclosedVerts` of Merkle vertices whose hashes are exposed by a simulated proof and ordering them bottom-up (`disclosedVerts_child_before_parent`).

In `P16/SimOracle.lean`, we defined `coupledInteract`, which splits the oracle state into a transcript-only programmed map `P_tx` (holding only simulated transcript keys, never Merkle leaf or branch keys) and a pure random-oracle trace `tr_pure` that genuinely queries all `<= 1,124` disclosed Merkle nodes per honest proof. Because each simulated proof's disclosed Merkle preimages contain freshly sampled digests or unqueried sibling hashes, theorem `Close_interact_coupled` proves that `Wire.interact` and `coupledInteract` have statistical distance at most `1124 * n * (r + 1124 * n) / 2^256`.

### Stage 3: Programming-collision isolation and deterministic trace transfer (`P16/SimTape.lean`, `P16/SimSound.lean`)

In `P16/SimTape.lean`, we derandomised `coupledInteract` into `execSim` over the product probability space `simWorldLaw e n r = simTapeLaw e n x uniform(Words Q)` (`coupledInteract_eq_simTape_exec`), where `Q = r + 1124 * n`. Crucially, `execSim_tr_pure_eq_byteRun` proves that the padded pure-oracle trace `res.tr_pure_final` equals `byteRun (simUser e family t omega) Q [] w_pure` for a valid deterministic byte-oracle adversary `simUser e family t omega : User`.

Two explicit bad events separate the coupled trace `res.tr_ask` (which still answers simulated transcript keys from `P_tx`) from the pure-oracle trace `res.tr_pure_final`:

1. `TxDigestHit`: some programmed transcript key in `P_tx` has its parent digest present in `res.tr_pure_mid.map Prod.snd`. Because each simulated proof adds at most `245` transcript keys (`txParentsOf_length_le`), each carrying a freshly sampled parent digest, theorem `prob_txDigestHit_le` bounds `Pr[TxDigestHit] <= 245 * n * (r + 1124 * n) / 2^256`.
2. `HasPureCollision`: two distinct preimages in `res.tr_pure_final` receive the same `256`-bit output. Theorem `prob_pureCollision_le` bounds `Pr[HasPureCollision] <= (r + 1124 * n)^2 / 2^256`.

When neither `TxDigestHit` nor `HasPureCollision` occurs, `acceptsOnTrace_transfer` (`P16/SimSound.lean`) proves deterministically that any accepting V2 proof on `res.tr_ask` for a fresh statement `(p', env')` transfers verbatim to an accepting V2 proof on the pure-oracle trace `res.tr_pure_final`. The induction follows the V2 Fiat-Shamir hash chain forward from the initial absorption key: `fresh_initial_not_in_P_tx` rules out the initial key hitting `P_tx` (because `publicBytes p' env'` is fresh), so the initial output digest enters `res.tr_pure_mid`; every subsequent transcript absorption, squeeze, reseed, and scan key carries its predecessor digest at offset `0` (or offset `34` for reseed), so `¬ TxDigestHit` rules out any downstream key hitting `P_tx`. Because Merkle leaves and branches never belong to `P_tx` (`TxOnly`), all recorded transcript positions, challenge streams (`readCoins`), `parseProof` steps, `Nodes` (`Merge`), `claims`, and AIR acceptance transfer identically onto `res.tr_pure_final`.

### Stage 4: Adaptive-statement soundness without a union bound (`P16/AdaptiveSound.lean`)

The standard `P10` theorem `Run.Online.byteOracle` fixes one statement `(p, env)` in advance. In `P16/AdaptiveSound.lean`, we upgraded `byteOracle` to `adaptiveByteOracle`, which existentially quantifies over any `(p, env)` satisfying `Pred` chosen adaptively by the adversary `u : User`. The proof recovers the normalised `Payment.Statement` directly from the `2,037`-byte `publicBytes` slice embedded in the `.copy 0` absorption preimage (`statementOfKey_initial`), proves that the adaptive auxiliary reader agrees with the fixed-statement reader on every accepting trace (`combine_adaptive_eq_fixed`), and invokes `transportWin` once with zero union bound over statements, preserving the exact per-query bound `Q * (factor * readLimit) + J Q`.

Combining Stages 1 through 4 gives the exact symbolic formula:

```text
simSoundBound n r q k p =
    Joint.campaignBound n q k p
  + 1369 * n * (r + 1124 * n) / 2^256
  + (r + 1124 * n)^2 / 2^256
  + (r + 1124 * n) * (factor * readLimit)
  + J (r + 1124 * n)
```

Here `1369 = 1124 + 245` combines the Stage 2 Merkle coupling loss (`1124 * n * Q / 2^256`) and the Stage 3 transcript programming-collision loss (`245 * n * Q / 2^256`).

## 4. Exact proved bounds at the V2 owner campaign budget (`P16/Numerics.lean`)

In `docs/v2-128/lean/P16/Numerics.lean`, we evaluated `simSoundBound` at the V2 owner campaign budget from `P14/Owner.lean` (`q = 2^96`, `n = k = p = 2^20`, `r <= ownerR = 2^96 + 1369 * 2^20 + 2^28 * 2^20`, so `Q = ownerQ = ownerR + 1124 * 2^20`), as well as at the pure-oracle budget (`p = 0`, `r <= p0R = 2^96 + 1369 * 2^20`). Every entry in the table below is machine-checked in `P16/Numerics.lean` unless explicitly labelled as an approximate decimal display of the proved rational bound.

| Quantity | Proved Lean bound (`P16/Numerics.lean`) | Bit level (proved / approximate display) | Status |
|---|---|---|---|
| Campaign privacy hybrid (`Joint.campaignBound`) | `< 620901 / 10^45` (`P14.owner_campaignBound_enclosure`) | `> 130.23` bits (display; `< 2^-130` proved) | Proved |
| Merkle coupling + transcript programming (`1369 * n * Q / 2^256`) | `< (67 / 100) * 2^-129` (`owner_coupling_programming_lt`) | `> 129.57` bits (display) | Proved |
| Combined simulation + coupling + programming overhead | `< (55 / 100) * 2^-128` (`owner_sim_overhead_lt`) | `> 128.86` bits (display; `< 2^-128` proved) | Proved |
| Pure-oracle collisions + `J(ownerQ)` | `< 2^-62` (`owner_collision_J_lt`) | `> 62` bits raw (proved) | Proved |
| Per-query soundness term `ownerQ * factor * readLimit` | `< (65901 / 100000) * 2^-37` (`owner_per_query_lt`) | `> 37.60` bits raw (display) | Proved |
| Total raw failure probability (`q = 2^96, n = k = p = 2^20`) | `< (6591 / 10000) * 2^-37` (`owner_simSoundBound_lt`) | `^5 < 2^-188`, i.e., `> 37.60` raw bits (`owner_simSoundBound_raw_bits`) | Proved |
| Work-normalised failure (`simSoundBound / 2^96`, `p = 2^20`) | `< (6591 / 10000) * 2^-133` (`owner_simSoundBound_work_normalised`) | `^5 < 2^-668`, i.e., `> 133.60` work-normalised bits (`< 2^-133` and `< 2^-128` proved) | Proved |
| Pure-oracle budget (`q = 2^96, n = k = 2^20, p = 0`) | `< (6591 / 10000) * 2^-37` raw; `< (6591 / 10000) * 2^-133` normalised (`p0_simSoundBound_lt`) | `> 133.60` work-normalised bits | Proved |

Because the simulation, coupling, and programming terms sum to less than `(55 / 100) * 2^-128` while the pure-oracle collision terms sit below `2^-62`, the multi-proof simulation-soundness bound at `q = 2^96` and `n = k = p = 2^20` is dominated by the per-query soundness term `ownerQ * factor * readLimit` and retains more than `133.60` work-normalised bits (`> 5.60` bits of headroom above `128`).

## 5. Non-vacuity on the real P15 withdrawal witness (`P16/NonVacuity.lean`)

A theorem with unsatisfiable premises establishes nothing. In `docs/v2-128/lean/P16/NonVacuity.lean`, we instantiated every headline theorem in `P16` on the concrete masked withdrawal witness constructed in `P15/NonVacuity.lean` (`wData`, `wPublic`, `wFamily`, `wWitness`, `wActOf`, `wRealWitnesses`, `probeGeometry`, and `probeCodes`) together with concrete soundness infrastructure (`p16DecodeF`, `p16Packing`, `p16Layout` with `p16Layout_paths : Run.Paths p16Layout`, and `p16Scan`):

1. `wRedirect_publicBytes_ne` proves that seven concrete redirected statements obtained by modifying `destination`, `payout`, `amount`, `fee`, `nullifier`, `asset`, and `envelope.delivery` on `wPublic` all produce distinct `publicBytes` from `wPublic`.
2. `nonvacuous_simSoundExtractable_one` instantiates `simSoundExtractable` on `onePaymentClient` (`n = 1, r = 1, q = 1, k = p = 0`).
3. `nonvacuous_simSoundExtractable_owner` and `nonvacuous_simSoundUnforgeable_owner` instantiate the owner-budget theorems (`n = 2^20, q = 2^96, k = p = 2^20`) on `repeatPayClient (2^20)` and the concrete `witnessFreePred` predicate.
4. `nonvacuous_redirect_destination`, `nonvacuous_redirect_delivery`, `nonvacuous_redirect_amount`, `nonvacuous_redirect_fee`, `nonvacuous_redirect_nullifier`, and `nonvacuous_redirect_payout` instantiate the redirect-resistance corollaries at `n = 2^20`.
5. `nonvacuous_p16_summary` packages `Payment.validPublic wData`, `Codes probeGeometry`, `RealWitnesses`, `Run.Paths p16Layout`, concrete redirect separations, and the `133.60`-bit owner-budget bound into one closed theorem with no open hypotheses (note that `bch : BCH25_Theorem_4_6 G` remains an explicit hypothesis of the soundness and redirect theorems, matching `P10`).

## 6. Build verification, receipts, and axiom audit

All nine `P16` modules were compiled individually on `BUILD_HOST` under Lean 4.32 inside a memory-capped user scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `lake env lean -M6144 -j1`). Every module exited `0` with `0` swaps and zero warnings; `P16/Audit.lean` checked all `65` public declarations (`docs/v2-128/lean/P16-statements.txt`) and confirmed strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

| Module (`docs/v2-128/lean/P16/`) | Lines | Exit | Wall (s, measured) | Peak RSS (KiB, measured) | Swaps | Axioms |
|---|---:|---:|---:|---:|---:|---|
| `Binding.lean` | 775 | 0 | 6.33 | 3,589,524 | 0 | `Classical.choice, Quot.sound, propext` |
| `AdaptiveSound.lean` | 227 | 0 | 3.62 | 3,519,400 | 0 | `Classical.choice, Quot.sound, propext` |
| `SimCore.lean` | 1,346 | 0 | 27.39 | 4,622,148 | 0 | `Classical.choice, Quot.sound, propext` |
| `SimOracle.lean` | 1,759 | 0 | 32.52 | 4,804,532 | 0 | `Classical.choice, Quot.sound, propext` |
| `SimTape.lean` | 968 | 0 | 8.42 | 3,658,500 | 0 | `Classical.choice, Quot.sound, propext` |
| `SimSound.lean` | 2,608 | 0 | 26.37 | 4,175,368 | 0 | `Classical.choice, Quot.sound, propext` |
| `Numerics.lean` | 313 | 0 | 5.95 | 3,598,492 | 0 | `Classical.choice, Quot.sound, propext` |
| `NonVacuity.lean` | 301 | 0 | 3.20 | 3,583,580 | 0 | `Classical.choice, Quot.sound, propext` |
| `Audit.lean` | 151 | 0 | 2.08 | 3,542,796 | 0 | `Classical.choice, Quot.sound, propext` |

During compilation of `NonVacuity.lean`, an initial proof of `wRedirect_publicBytes_ne` called `linear_combination` on `wData.nullifier 0`, which caused kernel unfolding of the symbolic Poseidon2 permutation and triggered the `6,144 MiB` memory limit (`6,292,136 KiB` RSS, `26.80 s`). Replacing that step with the polymorphic cancellation lemma `add_one_ne_self (x : M)` eliminated the unfolding and reduced the run to `3.20 s` and `3,583,580 KiB` peak RSS.

Machine-readable receipts, the audited statement list, and SHA-256 checksums are recorded in `docs/v2-128/lean/P16-receipts.tsv`, `docs/v2-128/lean/P16-statements.txt`, and `docs/v2-128/lean/P16.sha256`.

## 7. Remaining obligations

Target not yet established. The `P16` development proves simulation extractability, unforgeability, and redirect resistance above `133.60` work-normalised classical bits within the byte-ROM model of `P10` and `P14`, conditional on the following remaining obligations for the full V2 contract:

1. **External proximity theorem (`BCH25_Theorem_4_6 G`)**: all `P10` and `P16` soundness theorems carry `bch : BCH25_Theorem_4_6 G` as an explicit parameter; proving or formally importing that proximity bound in Lean 4.32 remains open.
2. **Verifier and prover code refinement for `V2-PIN-1`**: connecting the rewritten verifier (`AspisV2/Funs.lean`, `d43f8547`, ELF `86bd5702`, including `read_state_f5` and settlement checks) to `Run.Online.accepted` and connecting `AspisV2Prover/Funs.lean` to `Wire.real` belong to the separate refinement tracks.
3. **Random oracle versus concrete SHA-256**: `P16` models SHA-256 as a `256`-bit byte random oracle; concrete SHA-256 instantiation relies on standard heuristic ROM security rather than a standard-model proof.
4. **Wallet entropy and on-chain execution boundary**: production wallet randomness across calls, SBF compilation, Solana runtime semantics, and one-transaction pool settlement integration under `1,300,000` CU lie outside the `P16` Lean model.
