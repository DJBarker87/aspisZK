Proved on the pin of 9 December 2026 (`origin/main` `f8885630f3c`, pin commit `2e674fa393c`, Rust `61f7a4126a5`), for an adversary that sees no honest proofs and under the two remaining verifier contract hypotheses (`ContractAny`, `ContractReserve`), initialized Native SOL vault hypotheses, `Transactions13`, and the explicit class/alignment hypothesis `NativeCampaignAligned` (which carries the experiment modelling choice that the `i`-th vault-touching transaction's verifier call is the adversary's `i`-th campaign submission under one oracle `H` for the whole sequence, the cross-program-invocation boundary assumption `M-F1-1` that fixing the terminal host to `oracleTerminalHost` runs the deployed verifier on the Pool's bytes—not a proved fact, boundary rows `transferLamportsPoolFnV2`/`nativeVaultOutsideRuleV2`, and membership of every transaction in the 7 `OracleNativeTxClass` classes): physical Native SOL vault lamports are conserved deterministically against recorded deposits and debits, and every vault debit is backed by an accepted `AspisX1` proof whose public statement names that payout and by an extracted valid `SpendRelation.Rspend` witness for that statement (with Pool-encoder-to-Verifier-decoder request codec agreement proved in `E2ERequestCodecBridge.lean` with ZERO contract hypotheses, removing `RequestCodecAgreement`, `sliceArrayNe`, and `poolSliceArrayNe`); bound `((Q : ℚ) + (k : ℚ)) / 2^100` (absorbed via `rust_campaign_soundness_strict_d4`, for all `Q : ℕ`, `1 ≤ k`, `ownReads ≤ Q` excluding verifier reads) and `((Q : ℚ) + (k : ℚ)) / 2^100 + 6 * ((Q + k * 1111 : ℕ) : ℚ)^2 / 2^256` (unabsorbed via `rust_campaign_soundness_final`); compiled against the landing replay objects `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` only. Not proved: class exhaustiveness for arbitrary committed transactions (`M-F1-9`), nullifier-marker uniqueness across transactions (`M-F1-5`), anchor-root / commitment-tree authenticity (`M-F1-6`), global UTXO conservation and Poseidon2 collision resistance (`M-F1-7`), multi-oracle SPL campaign join (`SplHostParametricity`), active-debit (`wit > 0`) concrete non-vacuity campaign exhibit, campaigns with honest users' proofs / redirect resistance (F2), privacy (F3), and completeness (F4).
TARGET: pin of 9 December 2026 = origin main f8885630f3c (pin commit 2e674fa393c; Rust 61f7a4126a5); prover build QUICK only; ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; AspisX1/Funs.lean a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; AspisX2/Funs.lean b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708; claims are about the 32-bit (wasm32) page build.

# End-to-End First Join: Result Report

## Carried to the pin of 9 December 2026

All five modules under `proofs/end-to-end/` were carried from archive `wip/e2e` (`be0bf30502f`, 8 December 2026 release `61abe449c8f`) onto the 9 December 2026 pin (`origin/main` `f8885630f3c`, pin commit `2e674fa393c`, Rust `61f7a4126a5`) and compiled from scratch into the fresh sealed root `OFFLOADS/codex-e2e-pin-20261209/objects` (`.format = pin3`) strictly on top of the sealed landing-replay object root `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (10,207 modules, `ROOT-FORMATS.tsv` = `pin3`; verified `.olean` sha256 prefixes: `ProverAspis/Funs.olean` `fb2d5ba475b3c803`, `AspisX1/Funs.olean` `ee31e512378a4e89`, `AspisX2/Funs.olean` `910d1db8b4912226`; no other project root on `LEAN_PATH`). Zero `sorry`, zero `native_decide`, zero new axioms, zero file-wide heartbeats.

### Hypothesis Changes vs `be0bf30502f` (Conclusions Identical)

Only hypotheses removed by the 9 December 2026 pin's headlines were dropped; zero hypotheses were added or changed, and every conclusion is byte-for-byte identical:

- `AspisE2E.CodecBridge.pool_encode_verifier_decode_eq` (`E2ERequestCodecBridge.lean:605`): dropped `ContractNe : sliceArrayNe` (now **0** contract hypotheses); kept `r`, `b`, `s`, `rv`, `hEnc`, `hs`, `hDec`; conclusion identical.
- `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` (`E2EVerifierSoundness.lean:123`): dropped `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone`; kept `D`, `d`, `ContractAny`, `ContractReserve`, `adv`, `k`, `Q`, `hk`, `budget`, `g`; conclusion identical.
- `AspisE2E.NativeJoin.native_debits_backed_unaided` (`E2ENativeDebitsJoin.lean:1145`) and `native_debits_backed_unaided_with_kappa` (`:1179`): dropped `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone`; kept `D`, `d`, `ContractAny`, `ContractReserve`, `dc`, `lc`, `program_id`, `vaultKey`, `rentMin`, `hRentPos`, `adv`, `k`, `Q`, `hk`, `budget`, `ts`, `deltas`, `before`, `after`, `hInitShape`, `hInitRent`, `hThread`, `hAligned`, `g`; conclusions identical.
- Secondary bridges (`E2ESplCustodyBridge.lean`): dropped `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone` from `runContext19_rustVerdict_true`; dropped `ContractNe` from `runContext19_pool_withdrawal_witness`; dropped `rowE : poolThenSomeUsize24` from `spl_withdrawal_handler_and_layer1` and `spl_fee_withdrawal_handler_and_layer1`; adjusted `callerInputs_validate_eq` for the shorter `AspisX1` prefix check.

### Axiom Comparison (`#print axioms`, BEFORE `be0bf30502f` vs AFTER 9 Dec 2026 pin)

| Theorem | BEFORE (total / non-std) | AFTER (total / non-std) | Non-Standard Axioms Dropped |
|---|---|---|---|
| `AspisE2E.CodecBridge.pool_encode_verifier_decode_eq` | 4 / 1 | **3 / 0** | `AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne` (-1) |
| `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` | 27 / 24 | **19 / 16** | `AspisX1.Slice.Insts.CoreCmpPartialEqArray.{eq,ne}`, `Array.map`, `Result.{unwrap_or_else,clone}`, `Slice.first`, `Option.eq`, `Range.clone` (-8) |
| `AspisE2E.NativeJoin.native_debits_backed_unaided` & `_with_kappa` | 88 / 85 | **69 / 66** | The 8 `AspisX1` stdlib constants above + 11 `AspisX2` stdlib constants (`Slice.ne`, `Bool.then_some`, `Option.{as_ref,unwrap_or_default,eq,from_residual,branch}`, `Result.{and_then,is_err,is_ok_and,ok}`) (-19) |

Remaining non-standard axioms of `native_debits_backed_unaided` (66 total, all existing translated-library opaque constants):
- **Shared Solana types & SHA-256 syscall (6)**: `solana_hash.Hash`, `solana_pubkey.Pubkey`, `solana_sha256_hasher.hashv`, `solana_sdk_ids.bpf_loader_upgradeable.id`, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`, `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref`.
- **`AspisX1` verifier opaque stdlib & Solana SDK constants (17)**: `solana_msg.sol_log`, `alloc.collections.TryReserveError`, `alloc.rc.Rc`, `core.cell.{Ref,RefCell,Ref.deref}`, `core.hint.black_box`, `solana_account_info.AccountInfo.try_borrow_data`, `solana_clock.Clock.get`, `solana_pubkey.Pubkey.{create_program_address,new_from_array,to_bytes}`, `BoxArray.try_from`, `Vec.{into_boxed_slice,try_reserve_exact}`, `Str.as_bytes`, `ProgramError.clone`, `Iterator.any.default`. (Of these, 12 appear in `rust_campaign_soundness_strict_d4`, plus 4 shared `solana_*` constants = 16 non-standard.)
- **`AspisX2` Pool opaque stdlib, Solana SDK, & account-write boundary constants (43)**: `account_write.{transfer_lamports_v1,write_account_data_v1}`, `solana_rent.{Rent,is_exempt,minimum_balance,get}`, `solana_account_info.{data_is_empty,data_len,try_borrow_data,lamports,clone}`, `solana_hash.Hash.to_bytes`, `solana_pubkey.{create_program_address,create_with_seed,find_program_address,from_str_const,new_from_array,to_bytes}`, `solana_sdk_ids.{bpf_loader,loader_v4,native_loader,system_program,sysvar.instructions.ID}`, `solana_system_interface.instruction.{allocate,allocate_with_seed,assign,assign_with_seed,create_account,create_account_with_seed,transfer}`, `solana_instruction.account_meta.{new,new_readonly}`, `alloc.{rc.Rc,vec.Vec.into_boxed_slice}`, `core.cell.{Ref,RefCell,Ref.deref}`, `core.slice.{Slice.chunks,iter.Chunks,iter.Chunks.next}`, `core.str.{converts.from_utf8,error.Utf8Error}`.

### Compile Receipts (9 December 2026 Pin, `lane_run.py`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, disk 66 GiB >= 65 GiB floor)

Base tree: `origin/main` `f8885630f3c` (pin `2e674fa393c`), branch `codex/e2e-pin-20261209`, sealed output root `OFFLOADS/codex-e2e-pin-20261209/objects` (5 `.olean` files, `.format = pin3`).

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source sha256 (prefix) | Closure sha256 (prefix) |
|---|---:|---:|---:|---:|---|---|
| `proofs/end-to-end/E2ERequestCodecBridge.lean` | 0 | 7.54 | 4,418,640 | 0 | `b491bc4d3ce7` | `4abd2f8f2bf2` |
| `proofs/end-to-end/E2EVerifierSoundness.lean` | 0 | 4.25 | 4,806,012 | 0 | `ee9af257a54a` | `f5189a26d820` |
| `proofs/end-to-end/E2ESplCustodyBridge.lean` | 0 | 2.68 | 5,074,068 | 0 | `0c2e6d2a6e04` | `383dbc579969` |
| `proofs/end-to-end/E2ENativeDebitsJoin.lean` | 0 | 2.77 | 5,106,388 | 0 | `1927ba4485ab` | `6facdd9530fe` |
| `proofs/end-to-end/E2EAudit.lean` | 0 | 2.19 | 5,061,260 | 0 | `9d6cead80bc7` | `f96c0cdcdcdb` |

---

*Prior 8 December 2026 release (`61abe449c8f`, archive `wip/e2e` `be0bf30502f`) record retained below for reference.*

## 1. Summary of What Was Proved (and What Was Not)

Five Lean modules were written under `proofs/end-to-end/` (zero edits to existing modules, zero `sorry`, zero `native_decide`, zero new axioms) and compiled strictly on top of the sealed release object root `OFFLOADS/release-replay-09914f3f685/single/objects` (format `pin3`) into `OFFLOADS/codex-e2e-20261208/objects2`:

1. **`proofs/end-to-end/E2ERequestCodecBridge.lean`** — Discharges cross-program request codec agreement on the Pool encoder's entire image (`M-F1-2` call-path direction):
   - `AspisE2E.CodecBridge.request_pool_encode_verifier_decode` (`E2ERequestCodecBridge.lean:513`) and `pool_encode_verifier_decode_eq` (`:600`): whenever `AspisX2`'s `encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)` and `AspisX1`'s `decode_pool_v1_pair_forest_terminal_request_v1 s = .ok (.Ok rv)` on a slice `s` with `s.val = b.val`, `Codecs.poolPoolV1PairForestTerminalRequestV1 rv = r`. Uses ONLY `ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe` (4 axioms total: 3 standard + `AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne`). Removes `AspisRefine.Payment.Codecs.RequestCodecAgreement` and `poolSliceArrayNe` from both the Native SOL join and the SPL single-world bridge.
2. **`proofs/end-to-end/E2EVerifierSoundness.lean`** — Verifier soundness bound absorption and witness-to-emitted-public matching for an **unaided** adversary (`adv : Adversary Bytes State EntryContext`, no honest proofs):
   - `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` (`E2EVerifierSoundness.lean:123`): absorbs `BinCombinedMerkleCollision.kappa (Q + k * 1111)` into the linear headroom of `rust_campaign_soundness_split_filter3_clean`, proving `rustCampaignMass D d adv k g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` for all `Q : ℕ` (`ownReads ≤ Q` excluding verifier reads) and `1 ≤ k`, under the six verifier contract hypotheses.
   - `AspisE2E.Verifier.not_rustFails_extracts_valid` (`:207`) and `withdrawal_witness_matches_emitted` (`:309`).
3. **`proofs/end-to-end/E2ESplCustodyBridge.lean`** — Single-world per-transaction bridge for SPL token withdrawals and fee withdrawals:
   - `AspisE2E.Custody.runContext19_rustVerdict_true` (`E2ESplCustodyBridge.lean:181`), `runContext19_verifier_withdrawal_witness` (`:227`), `runContext19_pool_withdrawal_witness` (`:285`, now using `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` with ONLY `ContractNe`, no `RequestCodecAgreement` and no `poolSliceArrayNe`), `spl_withdrawal_handler_and_layer1` (`:348`), and `spl_fee_withdrawal_handler_and_layer1` (`:369`).
4. **`proofs/end-to-end/E2ENativeDebitsJoin.lean`** — First multi-oracle join composing unaided Rust verifier soundness (`AspisX1`) with Native SOL Pool custody (`AspisX2`):
   - `AspisE2E.NativeJoin.oracleVerifier_eq_stage2_owned_at_Hreal` (`E2ENativeDebitsJoin.lean:131`): single-world fidelity of `oracleVerifierRuntime` to `AspisX1...stage2_owned` under `RuntimeSha256Value.digest H_real`.
   - `AspisE2E.NativeJoin.oracleTerminalHost_extracts_entry` (`:200`), `stage2_entry_ok_rustVerdict_true` (`:253`), `transfer_witness_matches_emitted` (`:308`), `stage2_entry_verifier_witness` (`:346`), `oracle_call_request_matches_pool` (`:410`, using ONLY `ContractNe`), `oracle_step_backed_of_not_rustFails` (`:799`).
   - **`AspisE2E.NativeJoin.native_debits_backed_unaided`** (`:1160`): absorbed bound `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100`.
   - **`AspisE2E.NativeJoin.native_debits_backed_unaided_with_kappa`** (`:1199`): unabsorbed bound `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)`.
   - `AspisE2E.NativeJoin.SplHostParametricity` (`:1252`) and `spl_host_parametricity_verifier_half` (`:1269`): explicit statement of the remaining refactoring needed to lift SPL custody into a multi-oracle campaign.
5. **`proofs/end-to-end/E2EAudit.lean`** — Concrete structural non-vacuity (`native_debits_campaign_nonvacuous_k2`, `:43`) and `#print axioms` audit across all 25 proved theorems.

**Mandatory scope warning**: This result does **NOT** prove "funds are safe", "no theft", or "no double spend": without `M-F1-5` (nullifier uniqueness across transactions) and `M-F1-6` (anchor root membership in the Pool's own trees), the same note can back two debits, and a debit can be proved against a root that was never the Pool's. In addition, the adversary is **unaided** (sees no honest users' proofs), and the theorem carries the class hypothesis `NativeCampaignAligned` explicitly (exhaustiveness `M-F1-9` is open).

---

## 2. Verbatim Theorem Statements Proved

### 2.1 Pool-Encoder to Verifier-Decoder Request Agreement (`proofs/end-to-end/E2ERequestCodecBridge.lean:513-522,600-611`)

```lean
theorem request_pool_encode_verifier_decode
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize)
    (h : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b)) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice b) = .ok (.Ok (verPoolV1PairForestTerminalRequestV1 r))

theorem pool_encode_verifier_decode_eq
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize) (s : Slice U8)
    (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hEnc : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b))
    (hs : s.val = b.val)
    (hDec : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 s =
      .ok (.Ok rv)) :
    poolPoolV1PairForestTerminalRequestV1 rv = r
```

### 2.2 Absorbed-Kappa Unaided Verifier Soundness (`proofs/end-to-end/E2EVerifierSoundness.lean:123-136`)

```lean
theorem rust_campaign_soundness_strict_d4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

Exact hypotheses on `(Q, k)`: `Q : Nat` (arbitrary; `ownReads V id adv H k [] [] ≤ Q`, excluding the verifier's own `≤ 1111` reads per submission) and `k : Nat` with `hk : 1 ≤ k`. No upper bound on `Q` or `k` is required: when `2^100 ≤ Q + k`, `rustCampaignMass ≤ 1 ≤ (Q + k) / 2^100`; when `Q + k < 2^100`, `kappa (Q + k * 1111) ≤ ((1/1000)·Q + (1/1000)·k) / 2^100` fits inside the slack between `(0.06·Q + 0.303·k + 0.1)/2^100` and `(Q + k)/2^100`.

### 2.3 Unaided Native SOL Debits-Backed Join — Absorbed Bound (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1160-1188`)

```lean
theorem native_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (dc : DataCells) (lc : LamportCells)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 2.4 Unaided Native SOL Debits-Backed Join — Unabsorbed Bound with `kappa` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1199-1227`)

```lean
theorem native_debits_backed_unaided_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (dc : DataCells) (lc : LamportCells)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)
```

### 2.5 Single-World Fidelity of `oracleVerifierRuntime` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:131-140`)

```lean
theorem oracleVerifier_eq_stage2_owned_at_Hreal
    (dc : DataCells) (lc : LamportCells) (H_real : Bytes → State)
    (hSha : AspisContracts.RuntimeSha256Value.digest H_real)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (p : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount × U64)
    (hp : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok p) :
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H_real))
      ix.program_id p.1 ix.data.slice p.2 =
    AspisX1.r1_pool_adapter.owned.stage2_owned ix.program_id p.1 ix.data.slice p.2
```

### 2.6 Single-World SPL Pool-to-Witness Bridge (`proofs/end-to-end/E2ESplCustodyBridge.lean:285-303`)

```lean
theorem runContext19_pool_withdrawal_witness
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext) (input : Input)
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (pub_pool : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs))
    (hpub_pool : inputs.request.public = .Withdrawal pub_pool)
    (hrc : RunContext19 dc lc run c)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
      AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool ∧
      WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
      w.outputValue.val = pub_pool.amount.val ∧
      decoded.fee_amount.val = pub_pool.fee_amount.val ∧
      w.inputValue.val = w.outputValue.val + w.changeValue.val + pub_pool.fee_amount.val
```

### 2.7 Concrete Structural Non-Vacuity Theorem (`proofs/end-to-end/E2EAudit.lean:43-69`)

```lean
theorem native_debits_campaign_nonvacuous_k2
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (dc : DataCells) (lc : LamportCells)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (emptyVec : alloc.vec.Vec U8) (hEmpty : emptyVec.deref.val = [])
    (c0 : EntryContext)
    (g : Bytes → State) :
    let s0 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
    let s1 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
    let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
    (∀ _H : Bytes → State,
      NativeVaultShape program_id (s1 vaultKey) ∧
      890880 ≤ (s1 vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey [(0, 0), (0, 0)] s0 s1) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
      (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
      (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111)
```

---

## 3. Field-by-Field Dissection of `NativeCampaignAligned` and `OracleNativeTxClass`

`NativeCampaignAligned dc lc H program_id vaultKey rentMin ts deltas runs` (`E2ENativeDebitsJoin.lean:744-752`) carries most of the join's structural premises. Every field is accounted for below:

| Field / Premise | Where (`E2ENativeDebitsJoin.lean`) | Kind | Proved by Release Theorem or Assumed? | Can an Attacker Falsify It? |
|---|---|---|---|---|
| `ts.length = deltas.length` | `:759` | **Experiment modelling choice** | Assumed (indexes the delta list alongside `ts` as part of aligning the transaction sequence with the campaign) | No (part of the experiment's sequence alignment) |
| `List.Forall₂ (fun td r => OracleNativeTxClass ... td.1 td.2.1 td.2.2 r.context) (ts.zip deltas) runs` | `:760-762` | **Class membership + experiment modelling choice** | **Assumed** (`OracleNativeTxClass` embeds into `NativeObservedTxClass` via `toNativeObservedTxClass` `:616`, which is taken as a hypothesis by `native_physical_sequence_solvency_additive`; pairing the `i`-th tx with `runs[i]` under one oracle `H` is a modelling choice of the experiment) | **YES — exhaustiveness gap `M-F1-9`**: an attacker submitting any committed transaction touching the vault outside these 7 classes (or violating a constructor's premises) falsifies `NativeCampaignAligned` |
| `hEntry` with `oracleTerminalHost dc lc H` (in `nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`) | `:490,:527,:565` | **Runtime CPI boundary (`M-F1-1`) + code execution** | **Assumed** (not a proved fact): fixing the terminal host to `oracleTerminalHost dc lc H` IS the CPI boundary assumption `M-F1-1` (that the Pool's `invoke` runs the deployed `AspisX1` verifier on the exact bytes the Pool sent and 7 snapshotted accounts). At `H_real`, `oracleVerifier_eq_stage2_owned_at_Hreal` (`:141`) proves this equals `AspisX1...stage2_owned` under `RuntimeSha256Value.digest H_real`. | Only if the Solana runtime CPI syscall deviated from invoking the deployed `AspisX1` verifier |
| `hCall : OracleTerminalVerifierCall H program_id accounts instruction_data c` | `:493,:530,:568` | **Experiment modelling choice + CPI context alignment** | Existence `∃ c', OracleTerminalVerifierCall ... c'` is **PROVED** from `hEntry` by `oracleTerminalHost_extracts_entry` (`:210`); identifying `c'` with the adversary's `i`-th campaign submission `r.context` under one shared oracle `H` for the whole sequence is a **modelling choice of the experiment** | No, as a modelling choice of the experiment (the condition that the `i`-th vault-touching tx's verifier call is the `i`-th campaign submission under one `H`) |
| `hRow : AccountWriteBoundary.transferLamportsPoolFnV2 post` | `:475,:512,:549` | Runtime / boundary row | **Assumed** (carried directly from `NativeObservedTxClass`, `AspisNativePhysicalSeq.lean`) | Only if the runtime lamport-transfer boundary violated V2 |
| `hRule : SolanaRuntime.nativeVaultOutsideRuleV2 ...` | `:587` | Runtime / Solana ownership rule | **Assumed** (carried directly from `NativeObservedTxClass`) | Only if Solana allowed a non-Pool program to debit or reallocate a Pool-owned PDA |
| `hBeforeSync`, `hAfter`, `hPhysical`, `hRollback`, `hRentEq` | `:455,:476-479,:495,:533,:571,:600` | Runtime state-sync premises | **Assumed** (carried directly from `NativeObservedTxClass`, connecting `AccountInfo` copies and `Rent.minimum_balance` to `ObservedTransaction13` states) | **YES if transaction semantics deviate from `NativeObservedTxClass`** (part of `M-F1-9`) |
| `pkNe : PubkeyNeContract`, `pkEq : PubkeyEqContract`, `vecEmpty : VecIsEmptyContract` | `:441,:469,:506,:544` | Library / SDK rows | **Assumed** (carried directly from `NativeObservedTxClass`) | No (Rust/SDK primitives) |
| `hNative`, `hKind`, `hDep`, `hWit`, `hCommitted`, `hAborted`, `hNoPool`, `hUnchanged` | `:445-454,:474,:484-494,:585-602` | Code / classification premises | **Assumed** per transaction (carried directly from `NativeObservedTxClass`; defines which class each tx belongs to and how `(dep, wit)` records its Pool amount/fee) | **YES — part of `M-F1-9`**: if a Pool instruction executes a path not covered by `nativeDeposit`/`nativeWithdraw`/`nativeTransferFee`/`nativeWithdrawFee` (e.g., an unexpected instruction or branch that mutates vault lamports), no class constructor applies |

---

## 4. All Hypotheses of `native_debits_backed_unaided` Classified by Kind

| Hypothesis | Class | Notes |
|---|---|---|
| `ContractNe : sliceArrayNe`, `ContractMap : arrayMap`, `ContractAny : chunksExactU8`, `ContractUnwrap : unwrapOrElse`, `ContractReserve : tryReserveExact`, `ContractClone : rangeClone` | **Library rows (6 adopted verifier stdlib rows)** | All six contract hypotheses of `AspisBlitzRustClean.rust_campaign_soundness_final` (`AspisBlitzRustCleanFinal.lean:200-205`) stay explicit on `main`. `ContractNe` also discharges `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`. |
| `D : LiteralByteProtocol.Decoder`, `d : Input`, `g : Bytes → State`, `dc : DataCells`, `lc : LamportCells` | **Scope / free parameters** | Arbitrary decoder, fallback input, outer oracle extension, account snapshot maps |
| `adv : Adversary Bytes State EntryContext`, `hk : 1 ≤ k`, `budget : ∀ H V, ownReads V id adv H k [] [] ≤ Q` | **Adversary model & budget (UNAIDED)** | **No honest-prover oracle and no honest users' proofs**; `Q` excludes verifier reads (`≤ 1111` per submission) |
| Uniform SHA-256 random oracle `H` over `embDomainF` (inside `e2eNativeDebitsFailureMass`) | **Model assumption (ROM)** | Standard random-oracle model for SHA-256 |
| `hRentPos : 0 < rentMin`, `hInitShape`, `hInitRent` | **Scope conditions** | Initialized Native SOL vault (`owner = program_id`, 0-byte data, `lamports ≥ rentMin > 0`) |
| `hThread : ∀ H, Transactions13 (ts H) (before H) (after H)` | **Model assumption** | Sequential Solana transaction state threading |
| `hAligned : ∀ H, NativeCampaignAligned ...` | **Class hypothesis + CPI / runtime boundary + experiment modelling choice** | Dissected field-by-field in Section 3 above; carries the exhaustiveness gap `M-F1-9`, CPI boundary `M-F1-1`, and the single-oracle `H` tx-to-submission modelling choice |
| **Facts about our own code taken as given** | **NONE in `native_debits_backed_unaided`!** | `AspisRefine.Payment.Codecs.RequestCodecAgreement` (`AspisPaymentCodecTypes.lean:174`, open on `main` for arbitrary malformed byte slices) is **NOT a hypothesis** of `native_debits_backed_unaided`, `native_debits_backed_unaided_with_kappa`, or `runContext19_pool_withdrawal_witness`, because `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` **proves** the exact Pool-encoder-to-Verifier-decoder direction needed by the join using only `ContractNe`! |

---

## 5. Axiom Audit (`#print axioms`)

Audited in `proofs/end-to-end/E2EAudit.lean` (Round 2 receipt `E2EAudit_dc45a98c`; Round 3 recompile receipt `E2EAudit_0b33a1fc`, byte-identical `#print axioms` output). **Zero `sorryAx`, zero `Lean.ofReduceBool`/`native_decide`, zero new axioms anywhere.**

| Theorem | Total | Standard (3) | Non-Standard (All Existing Translated-Library Opaque Constants) |
|---|---|---|---|
| `AspisE2E.CodecBridge.request_pool_encode_verifier_decode` | 4 | 3 | 1 (`AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne`) |
| `AspisE2E.CodecBridge.pool_encode_verifier_decode_eq` | 4 | 3 | 1 (`AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne`) |
| `AspisE2E.Verifier.emitted_withdrawal_decoded_eq`, `emitted_transfer_decoded_eq`, `withdrawal_witness_matches_emitted`, `NativeJoin.transfer_witness_matches_emitted` | 3 | 3 | **0** |
| `AspisE2E.NativeJoin.oracle_call_request_matches_pool` | 5 | 3 | 2 (`AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne`, `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne`) |
| `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` | 27 | 3 | 24 (exact same 24 `AspisX1`/`solana_*` constants as `RustVerifierAudit.out`) |
| `AspisE2E.NativeJoin.stage2_entry_ok_rustVerdict_true`, `stage2_entry_verifier_witness` | 27 | 3 | 24 (`AspisX1`/`solana_*`) |
| `AspisE2E.NativeJoin.oracleVerifier_eq_stage2_owned_at_Hreal` | 30 | 3 | 27 (`AspisX1`/`solana_*`) |
| `AspisE2E.Custody.runContext19_{rustVerdict_true,verifier_withdrawal_witness,pool_withdrawal_witness}`, `spl_{withdrawal,fee_withdrawal}_handler_and_layer1` | 70 | 3 | 67 (existing `AspisX1`/`AspisX2`/`solana_*` constants) |
| `AspisE2E.NativeJoin.native_debits_backed_unaided` | 88 | 3 | 85 (union of the 24 `AspisX1` verifier constants + `AspisX2` Pool/Solana SDK & `account_write` boundary constants from `NativePhysicalSeq`) |
| `AspisE2E.NativeJoin.native_debits_backed_unaided_with_kappa` | 88 | 3 | 85 (identical set) |
| `AspisE2E.Audit.native_debits_campaign_nonvacuous_k2` | 88 | 3 | 85 (identical set) |

Non-standard axioms of `native_debits_backed_unaided` by kind (85 total):
- **Shared Solana types & SHA-256 syscall (4)**: `solana_hash.Hash`, `solana_pubkey.Pubkey`, `solana_sha256_hasher.hashv`, `solana_sdk_ids.bpf_loader_upgradeable.id` (+ 2 `Pubkey` trait methods).
- **`AspisX1` verifier opaque stdlib & Solana SDK constants (22)**: `solana_msg.sol_log`, `alloc.collections.TryReserveError`, `alloc.rc.Rc`, `core.cell.{Ref,RefCell,Ref.deref}`, `core.hint.black_box`, `solana_account_info.AccountInfo.try_borrow_data`, `solana_clock.Clock.get`, `solana_pubkey.Pubkey.{create_program_address,new_from_array,to_bytes}`, `BoxArray.try_from`, `Slice.{eq,ne}`, `Vec.{into_boxed_slice,try_reserve_exact}`, `Array.map`, `Result.{unwrap_or_else,clone}`, `Slice.first`, `Str.as_bytes`, `ProgramError.clone`, `Option.eq`, `Iterator.any.default`, `Range.clone`.
- **`AspisX2` Pool opaque stdlib, Solana SDK, & account-write boundary constants (57)**: `account_write.{transfer_lamports_v1,write_account_data_v1}`, `solana_rent.{Rent,is_exempt,minimum_balance,get}`, `solana_account_info.{data_is_empty,data_len,try_borrow_data,lamports,clone}`, `solana_hash.Hash.to_bytes`, `solana_pubkey.{create_program_address,create_with_seed,find_program_address,from_str_const,new_from_array,to_bytes}`, `solana_sdk_ids.{bpf_loader,loader_v4,native_loader,system_program,sysvar.instructions.ID}`, `solana_system_interface.instruction.{allocate,allocate_with_seed,assign,assign_with_seed,create_account,create_account_with_seed,transfer}`, `solana_instruction.account_meta.{new,new_readonly}`, `alloc.{rc.Rc,vec.Vec.into_boxed_slice}`, `core.cell.{Ref,RefCell,Ref.deref}`, `Slice.ne`, `Bool.then_some`, `Option.{as_ref,unwrap_or_default,eq,from_residual,branch}`, `Result.{and_then,is_err,is_ok_and,ok}`, `Slice.chunks`, `Chunks`, `Chunks.next`, `Str.from_utf8`, `Utf8Error`.

---

## 6. Environment Verification and Compile Receipts

**Round 1 vs Round 2 Environment Note**: Round 1 (`commit 3af703273ab`) was compiled against `OFFLOADS/codex-pq-pool-v2-20261207-c/objects` and `OFFLOADS/replay-pin3-20261202/objects` (the earlier 2 December pin) because the release root lacked a `.format` file at that time; those Round 1 receipts do **not** count as receipts for the release. In Round 2, after `OFFLOADS/release-replay-09914f3f685/single/objects/.format` was declared `pin3`, ALL five modules were recompiled from scratch into a fresh root `OFFLOADS/codex-e2e-20261208/objects2` (now sealed with `.format = pin3`).

**Environment check**:
- Lower project object root (ONLY ONE): `OFFLOADS/release-replay-09914f3f685/single/objects` (9,881 release modules, format `pin3`).
- Library roots: exact 9 Aeneas/Mathlib/toolchain roots from `OFFLOADS/release-replay-09914f3f685/single/ENVIRONMENT.txt`.
- Zero modules loaded from `replay-pin3-20261202` or `codex-pq-pool-v2-20261207-c`; zero filename collisions between `objects2/` (5 `.olean`s) and `release-replay-09914f3f685/single/objects/`.
- Runner: `tools/pinrep/lane_run.py` (revision 7), `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lean -M7000`, `disk_floor_gib=66` (free disk 73 GiB).
- Lean toolchain: `Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`.
- Base tree revision: `61abe449c8f`.

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) | Closure SHA-256 (prefix) |
|---|---|---|---|---|---|---|
| `proofs/end-to-end/E2EVerifierSoundness.lean` | 0 | 5.12 | 4,804,632 | 0 | `f7d97491aacb` | `79d9ef6e7012` |
| `proofs/end-to-end/E2ERequestCodecBridge.lean` | 0 | 9.24 | 4,409,468 | 0 | `886966c71f4e` | `782cfb842fe7` |
| `proofs/end-to-end/E2ESplCustodyBridge.lean` | 0 | 3.01 | 5,059,464 | 0 | `69b9fd58e3b6` | `23b326b8c471` |
| `proofs/end-to-end/E2ENativeDebitsJoin.lean` (Round 3 wording recompile, `objects3`) | 0 | 7.24 | 5,087,304 | 0 | `c2c6a4441e0c` | `3721a995b9b1` |
| `proofs/end-to-end/E2EAudit.lean` (Round 3 wording recompile, `objects3`) | 0 | 4.14 | 5,032,864 | 0 | `8689f2cb259d` | `0b33a1fc186c` |

---

## 7. Non-Vacuity Check

1. **Proved structural non-vacuity (`native_debits_campaign_nonvacuous_k2`, `E2EAudit.lean:43`)**: Exhibits a concrete `k = 2, Q = 0` campaign over an initialized Pool-owned 0-byte native vault PDA (`rentMin = 890880` lamports) with step 1 = `outsideDonation` (+5,000,000 lamports, satisfying `nativeVaultOutsideRuleV2` and `txNoCallTo`) and step 2 = `failedTx` (aborting and rolling back to 5,890,880 lamports), satisfying `hRentPos`, `hk`, `budget`, `hInitShape`, `hInitRent`, `hThread`, and `∀ H, NativeCampaignAligned ...` simultaneously and directly instantiating both `native_debits_backed_unaided` and `native_debits_backed_unaided_with_kappa`.
2. **Existing upstream satisfiers**:
   - Verifier acceptance: `AspisBlitzRustNV.rust_verifier_nonvacuous_real` (`AspisBlitzRustNV5Consistent.lean`) exhibits a concrete `(c, H, input)` with `RustAccepts c H input ∧ rustVerdict H c = true`.
   - SPL Pool custody: `withdraw_inhabitant42`, `fee_satisfier32`.
3. **Missing non-vacuity exhibit (explicitly listed as NOT proved)**: We have **NOT** exhibited a concrete active-debit (`wit > 0`) campaign with a `nativeDeposit` step followed by a `nativeWithdraw` step running `process_pair_forest_deposit_with_runtime_v1` and `process_pair_forest_terminal_with_host_v1` with `oracleTerminalHost dc lc H` on a concrete accepting `AspisX1` proof (at a fixed oracle or with a conditional abort when `H` rejects). That active-debit non-vacuity exhibit remains open.

---

## 8. Exact Missing Lemmas (Statements)

### 8.1 SPL Host Parametricity (for Multi-Oracle SPL Campaign Join)

Defined in `proofs/end-to-end/E2ENativeDebitsJoin.lean:1252-1261`:
```lean
def SplHostParametricity : Prop :=
  ∀ (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1),
    AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      (oracleTerminalHost dc lc H) pool (AspisRefine.BorrowFix18.Entry18 a) data slot rent runtime () =
      .ok (.Ok (), runtimeOut, ()) →
    ∃ c : EntryContext,
      OracleTerminalVerifierCall H pool (AspisRefine.BorrowFix18.Entry18 a) data c
```
Its verifier-call half is proved (`spl_host_parametricity_verifier_half`, `:1269`); what remains is generalizing `WithdrawAntecedent18`, `FeeAntecedent19`, and `TxClassFee58` in `AspisWithdrawLayer1Statement18.lean` and `AspisFeeSeq58.lean` from `process_pair_forest_terminal_v1` to `process_pair_forest_terminal_with_host_v1`.

### 8.2 Full All-Bytes `Codecs.RequestCodecAgreement` (`AspisPaymentCodecTypes.lean:174`)

```lean
def AspisRefine.Payment.Codecs.RequestCodecAgreement : Prop := ∀ b : Slice U8,
  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
  mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
    (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
```
Not needed by our join (the call-path encoder-image agreement is proved in `E2ERequestCodecBridge.lean`); the malformed-input error-variant equality across all `b : Slice U8` remains open on `main`.

### 8.3 Remaining Pieces for Full End-to-End F1, F2, F3, F4 (from `docs/end-to-end/E2E-SCOPE.md`)

- **`M-F1-9`**: Class exhaustiveness — every committed Solana transaction that can change the vault lies in `TxClassFee58` (SPL) or `NativeObservedTxClass` (Native SOL).
- **`M-F1-5`**: Sequence-level nullifier-marker persistence and uniqueness across `Transactions13` (plus 224-bit marker-seed SHA-256 collision term `O((Q + k)^2 / 2^224)`).
- **`M-F1-6`**: Sequence-level commitment-tree / checkpoint root authenticity across `Transactions13` (extending threaded invariants beyond `Inv44` / `NativeVaultShape`).
- **`M-F1-7`**: Global UTXO value conservation (`total_withdrawn + total_fees ≤ total_deposited`) requiring Poseidon2 collision resistance and extractor running-time bounds.
- **`M-F2-1`–`M-F2-4`, `M-F2-6`, `M-F2-7`**: Redirect resistance (campaigns WITH honest users' proofs, inheriting the five scope limits from `RR-HOSTILE-AUDIT-4-RECORD.md`, plus withdrawal destination/pool/deployment transcript binding `M-F2-7`, adaptive honest schedules, `ε_WH` runtime bound, redirect concrete exhibit, encrypted notes).
- **`M-F3-1`–`M-F3-4`**: Privacy with Rust verifier + Pool oracle, adaptive honest payments, X-Wing/ChaCha20-Poly1305 ciphertexts, and single-environment namespace merge.
- **F4**: Completeness (excluded from this release).

---

## 9. What Was Not Done

- Did NOT edit any existing Lean module, table, or document.
- Did NOT start any further join in this round (SPL multi-oracle refactor, redirect/F2 join, privacy/F3 join, `M-F1-5`/`M-F1-6`/`M-F1-7`/`M-F1-9`).
- Did NOT construct a concrete active-debit (`wit > 0`) `nativeDeposit` + `nativeWithdraw` campaign witness.
- Did NOT prove full all-bytes `RequestCodecAgreement` on malformed slices (only the Pool-encoder-image agreement required on the call path was proved).
- Did NOT touch `origin` (pushed only to `archive`).
