# End-to-End Legacy SPL Token Soundness Landing Record (20 December 2026)

## Scope and revisions

- **Base revision (`origin/main`)**: `3f638d2c338a3b5fbd688d1b7ff18eebcf835bc3` (includes native-SOL end-to-end soundness landing `8d178374b60`)
- **Source revision (`archive/e2e-spl2`)**: `e5fd631afb497a950503ff4a0a11e2e7640093b3` (V1 legacy SPL Token soundness closure after `AUDIT-SPL-3` `PASS-WITH-SCOPE` at `77e42c6ab77`, `SPL3-F1` cleanup at `75d0c833083`, and owner adoption of `SPL-R1`–`SPL-R5` on 20 December 2026)
- **Frozen Rust and translation pin**: `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79` (`18/18` files in `build/proofs/emission/HVZK-SHA256SUMS` match `origin/main` byte-for-byte; zero changes to Rust sources or extracted Lean modules)
- **Lean toolchain**: `Lean 4.36.0-rc2` (`lean` binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`), verified against pinned `STAGED.sha256` (`9d56fa68...`) and `OBJECTS.sha256` (`6d722008...`)
- **Adopted SPL runtime rows and scope**: all five legacy SPL Token runtime rows (`SPL-R1` `SignedCopyTwoCpiReadbackRow32`, `SPL-R2` `TokenCpiOwnerWriteRow`, `SPL-R3` `SplTokenProgramPoolCpiRow`, `SPL-R4` `NonPoolSplTokenCustodyRow`, and `SPL-R5` `RootPdaNonSignerRow`) were adopted by the owner on 20 December 2026. Scope is legacy SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) only (`SPL3-S3`); adopting `SPL-R4` includes 256-bit SHA-256 cross-program PDA and `create_with_seed` non-collision (`SPL3-S1`); the `*_from_as8i_genesis` headline theorems retain four explicit pre-genesis deployment premises (`SPL3-S2`); and `HonestProverAllocSucceeds` remains an explicit non-adopted premise on `theoremB6_SPL_*` (matching native-SOL `theoremB6_*`).

## Landed closure and manifests

Computing the exact import closure of the four SPL headline and non-vacuity targets (`E2ESplTheoremA5`, `E2ESplTheoremB6`, `E2ESplNonVacuity`, `E2ESplB6NonVacuity`) gives `10,699` total project modules: `9,588` modules already in `build/proofs/selection/SELECTION-HVZK-20261210.tsv`, `1,103` modules already in `build/proofs/selection/SELECTION-E2E-20261220.tsv`, and `8` newly landed modules under `proofs/end-to-end/` (`E2ESplRows`, `E2ESplDispatchExhaustiveness`, `E2ESplGenesisBridge`, `E2ESplVaultCustody`, `E2ESplTheoremA5`, `E2ESplTheoremB6`, `E2ESplNonVacuity`, `E2ESplB6NonVacuity`). Zero existing Lean modules on `origin/main` were edited or dirtied, and no standalone probe or audit Lean files (`E2ESplRepairProbes`, `AuditSpl*Indep`) were brought into the proof closure.

- `build/proofs/selection/SELECTION-HVZK-20261210.tsv`: unchanged (`10,335` base modules).
- `build/proofs/selection/SELECTION-E2E-20261220.tsv`: unchanged (`1,107` native-SOL end-to-end modules).
- `build/proofs/selection/SELECTION-E2E-SPL-20261220.tsv`: newly added manifest recording all `8` landed SPL modules with their source paths and SHA-256 digests (`0f88b565f9d78ca4e4a564ae8fda556755312218d8216a3303b56f54dfda754f`).
- `review/SHA256SUMS` and `review/check.py`: pin `SELECTION-E2E-SPL-20261220.tsv` alongside the existing base and native-SOL manifests and check all `20` headline modules (`10` base + `6` native-SOL + `4` SPL, covering `11,083` modules across the combined import graph).
- `README.md`: unchanged.

## Statement-identity check (`pp.all`)

Because zero existing `.lean` files on `origin/main` were modified (`0` dirtied main modules), every existing `origin/main` `.olean` object is reused unchanged. To verify directly that adding the `8` SPL modules introduces zero name shadowing, environment clashes, or statement drift, a Lean 4 metaprogram loaded the pinned `origin/main` objects and the landed objects separately, enumerated every constant defined in each module (`env.getModuleIdxFor?`), and compared `ConstantInfo` kind, `levelParams`, and `ConstantInfo.type` pretty-printed both under untruncated `pp.all` (`pp.all=true`, `pp.explicit=true`, `pp.universes=true`, `pp.fullNames=true`, `pp.binderTypes=true`, `pp.piBinderTypes=true`, `pp.deepTerms=true`, `pp.proofs=false`, `pp.maxSteps=10000000`) and under default `#check` pretty-printing (`pp.deepTerms=true`, `pp.maxSteps=10000000`).

| Checked module | Comparison | Public decls (A) | Public decls (B) | Missing | Added | Changed |
|---|---|---:|---:|---:|---:|---:|
| `E2ETheoremA5` | `origin/main` vs landed | 5 | 5 | 0 | 0 | 0 |
| `E2ETheoremB6` | `origin/main` vs landed | 3 | 3 | 0 | 0 | 0 |
| `E2ETheoremB6Release` | `origin/main` vs landed | 6 | 6 | 0 | 0 | 0 |
| `E2EExtractionEventProbe` | `origin/main` vs landed | 6 | 6 | 0 | 0 | 0 |
| `E2ETheoremA5ConditionalNonVacuity` | `origin/main` vs landed | 13 | 13 | 0 | 0 | 0 |
| `E2ETheoremB6ConditionalNonVacuity` | `origin/main` vs landed | 2 | 2 | 0 | 0 | 0 |
| `E2ESplDebitsJoin` | `origin/main` vs landed | 28 | 28 | 0 | 0 | 0 |
| `E2ENativeMultiIxSolvency` | `origin/main` vs landed | 46 | 46 | 0 | 0 | 0 |
| `E2ESplTheoremA5` | `AUDIT-SPL-3` vs landed | 9 | 9 | 0 | 0 | 0 |
| `E2ESplTheoremB6` | `AUDIT-SPL-3` vs landed | 4 | 4 | 0 | 0 | 0 |
| `E2ESplGenesisBridge` | `AUDIT-SPL-3` vs landed | 9 | 9 | 0 | 0 | 0 |
| `E2ESplVaultCustody` | `AUDIT-SPL-3` vs landed | 20 | 20 | 0 | 0 | 0 |
| `E2ESplNonVacuity` | `AUDIT-SPL-3` vs landed | 12 | 12 | 0 | 0 | 0 |
| `E2ESplB6NonVacuity` | `AUDIT-SPL-3` vs landed | 2 | 2 | 0 | 0 | 0 |
| `E2ESplRows` | `archive/e2e-spl2` (`e5fd631afb4`) vs landed | 87 | 87 | 0 | 0 | 0 |
| `E2ESplDispatchExhaustiveness` | `archive/e2e-spl2` (`e5fd631afb4`) vs landed | 77 | 77 | 0 | 0 | 0 |

Every declaration in all `8` checked `origin/main` modules (`109 / 109`) is byte-identical, every declaration in all `6` audited SPL headline, bridge, custody, and non-vacuity modules (`56 / 56`) is byte-identical to `AUDIT-SPL-3`, and every declaration in `E2ESplRows` and `E2ESplDispatchExhaustiveness` (`164 / 164`, following the `SPL3-F1` removal of five unused Ed25519 helpers at `75d0c833083`) is byte-identical to `archive/e2e-spl2` (`e5fd631afb4`).

## Clean replay receipts

All `8` newly landed SPL modules (`0` dirtied `origin/main` modules) were compiled from a verified **empty object directory** (`OBJ_PRE_COUNT = 0`) against the read-only pinned `origin/main` (`1b85fbcc301` + native-SOL landing) `.olean` directories and pinned Mathlib/Aeneas base libraries only, one module at a time inside per-module cgroup scopes (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -j1 -M7000 -DElab.async=false`):

- **Result**: `8 / 8` compiled with exit status `0`, `0` failures, `0` warnings, `0` swaps
- **Wall clock**: `126.08 s` (`2.10 min`); sum of per-module wall times `125.59 s`
- **Peak RSS**: `7,045,200 KiB` (`6.72 GiB`) in `E2ESplNonVacuity`
- **Output size**: `80,722,840` bytes (`76.98 MiB`) across `8` `.olean` files

| Module | Exit | Wall (s) | Peak RSS (KiB) | Peak RSS (GiB) | Swaps | Warnings | Source SHA-256 (12) | `.olean` SHA-256 (12) | `.olean` bytes |
|---|---:|---:|---:|---:|---:|---:|---|---|---:|
| `E2ESplRows` | 0 | 6.21 | 5,734,704 | 5.47 | 0 | 0 | `06a87b0fcde8` | `985b2485420d` | 1,622,248 |
| `E2ESplDispatchExhaustiveness` | 0 | 39.13 | 6,338,784 | 6.05 | 0 | 0 | `9e0c54c636af` | `64901e312ea4` | 38,981,040 |
| `E2ESplGenesisBridge` | 0 | 16.41 | 5,909,120 | 5.64 | 0 | 0 | `3130870fb99d` | `80c0c2d54a6c` | 12,515,840 |
| `E2ESplVaultCustody` | 0 | 18.57 | 5,950,292 | 5.67 | 0 | 0 | `12d7b52d1041` | `85e589a92e1e` | 10,810,832 |
| `E2ESplTheoremA5` | 0 | 6.82 | 5,743,752 | 5.48 | 0 | 0 | `bf6e78c4fada` | `610ad1ac2d3e` | 1,424,872 |
| `E2ESplTheoremB6` | 0 | 15.62 | 6,990,372 | 6.67 | 0 | 0 | `7c01b91a5081` | `f707af8d9e44` | 1,095,880 |
| `E2ESplNonVacuity` | 0 | 11.54 | 7,045,200 | 6.72 | 0 | 0 | `b17e11f541e9` | `26f7f45eba74` | 8,362,232 |
| `E2ESplB6NonVacuity` | 0 | 11.29 | 7,026,928 | 6.70 | 0 | 0 | `69dd62472b84` | `484afcce047f` | 5,909,896 |

## `#print axioms` audit

Every `#print axioms` run executed inside a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`) with exit status `0`, `0` swaps, and zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Lean.reduceBool`).

### Landed SPL headline and witness declarations (matches `AUDIT-SPL-3` `89 / 114`)

| Target module | Declaration | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Axioms | Breakdown |
|---|---|---:|---:|---:|---:|---:|---|
| `E2ESplTheoremA5` | `AspisE2E.Spl.theoremA5_SPL` | 0 | 2.78 | 5,661,960 | 0 | **89** | 3 Lean core + 86 frozen Aeneas externals (`AspisX1`: 27, `AspisX2`: 53, `solana_*`: 6) |
| `E2ESplTheoremA5` | `AspisE2E.Spl.theoremA5_SPL_from_as8i_genesis` | 0 | 2.78 | 5,661,960 | 0 | **89** | Identical axiom set to `theoremA5_SPL` |
| `E2ESplTheoremB6` | `AspisE2E.Spl.theoremB6_SPL_unified` | 0 | 3.68 | 6,835,948 | 0 | **114** | 3 Lean core + 111 frozen Aeneas externals (`theoremA5_SPL` 89 + 25 prover/wrapper externals) |
| `E2ESplTheoremB6` | `AspisE2E.Spl.theoremB6_SPL_inMemory` | 0 | 3.68 | 6,835,948 | 0 | **114** | Identical axiom set to `theoremB6_SPL_unified` |
| `E2ESplTheoremB6` | `AspisE2E.Spl.theoremB6_SPL_unified_from_as8i_genesis` | 0 | 3.68 | 6,835,948 | 0 | **114** | Identical axiom set to `theoremB6_SPL_unified` |
| `E2ESplTheoremB6` | `AspisE2E.Spl.theoremB6_SPL_inMemory_from_as8i_genesis` | 0 | 3.68 | 6,835,948 | 0 | **114** | Identical axiom set to `theoremB6_SPL_unified` |
| `E2ESplGenesisBridge` | `AspisE2E.Spl.as8i_spl_establishes_full_valid_and_shape` | 0 | 2.91 | 5,658,428 | 0 | **62** | 3 Lean core + 59 frozen Pool/shared externals |
| `E2ESplVaultCustody` | `AspisE2E.Spl.as8i_spl_third_program_attack_impossible` | 0 | 2.82 | 5,662,532 | 0 | **62** | 3 Lean core + 59 frozen Pool/shared externals |
| `E2ESplNonVacuity` | `AspisE2E.Spl.nonvacuity_theoremA5_SPL_conditional` | 0 | 3.60 | 6,862,868 | 0 | **89** | Identical axiom set to `theoremA5_SPL` |
| `E2ESplNonVacuity` | `AspisE2E.Spl.spl_rows_jointly_satisfiable_unconditional` | 0 | 3.60 | 6,862,868 | 0 | **17** | 3 Lean core + 14 frozen Pool/shared externals |
| `E2ESplNonVacuity` | `AspisE2E.Spl.spl_rows_jointly_satisfiable_concrete` | 0 | 3.60 | 6,862,868 | 0 | **17** | 3 Lean core + 14 frozen Pool/shared externals |
| `E2ESplB6NonVacuity` | `AspisE2E.Spl.nonvacuity_theoremB6_SPL_conditional` | 0 | 3.62 | 6,873,280 | 0 | **114** | Identical axiom set to `theoremB6_SPL_unified` |

### Existing `origin/main` headline targets (16/16 axiom sets unchanged)

All `10` base `TARGETS` and all `6` native-SOL `E2E_TARGETS` in `review/check.py` were audited before and after adding the landed SPL objects; every declaration's axiom set is set-identical:

| Target module | Declaration(s) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Axioms (before → after) |
|---|---|---:|---:|---:|---:|---|
| `AspisRRKSC5Final` | `campaign_D4_final` | 0 | 2.11 | 4,632,012 | 0 | `3 → 3` (identical) |
| `AspisBlitzRustCleanFinal` | `rust_campaign_soundness_final` | 0 | 2.11 | 4,722,256 | 0 | `19 → 19` (identical) |
| `AspisHVZK` | `aspis_hvzk_one_spend`, `aspis_hvzk_exact_algebraic`, `aspis_hvzk_rust` | 0 | 2.55 | 5,318,928 | 0 | `3/3/15 → 3/3/15` (identical) |
| `Rel2RelRust` | `privacy_rust_page_release_rounded` | 0 | 2.58 | 5,458,500 | 0 | `28 → 28` (identical) |
| `AspisRRPageOut3Final7` | `redirect_resistance_wallet7_compiled` | 0 | 2.83 | 6,073,032 | 0 | `44 → 44` (identical) |
| `AspisRRPageOut3Contract` | `redirect_resistance_wallet7_contract_compiled` | 0 | 2.88 | 6,074,684 | 0 | `44 → 44` (identical) |
| `Rel2RelBrowser` | `privacy_browser_page_release_rounded` | 0 | 2.56 | 5,470,028 | 0 | `28 → 28` (identical) |
| `AspisCheckpointClass58` | `sequence_solvency58` | 0 | 2.11 | 4,765,992 | 0 | `65 → 65` (identical) |
| `E2ENativeMultiIxSolvency` | `multiIx_sequence_solvency_from_runtime` | 0 | 2.19 | 5,001,024 | 0 | `64 → 64` (identical) |
| `CpAlignFinalAdopted` | `prove_for_publication_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted` | 0 | 2.99 | 6,310,496 | 0 | `35/35 → 35/35` (identical) |
| `E2ETheoremA5` | `theoremA5` | 0 | 2.46 | 5,655,160 | 0 | `89 → 89` (identical) |
| `E2ETheoremB6` | `theoremB6_unified`, `theoremB6_inMemory` | 0 | 3.28 | 6,827,972 | 0 | `114/114 → 114/114` (identical) |
| `E2ETheoremB6Release` | `wallet_coefficients`, `a5_release`, `b6_release` | 0 | 3.50 | 6,827,496 | 0 | `3/3/3 → 3/3/3` (identical) |
| `E2EExtractionEventProbe` | `fresh_iff`, `rust_iff` | 0 | 3.38 | 6,826,952 | 0 | `3/19 → 3/19` (identical) |
| `E2ETheoremA5ConditionalNonVacuity` | `nonvacuity_theoremA5_conditional` | 0 | 3.27 | 6,854,396 | 0 | `89 → 89` (identical) |
| `E2ETheoremB6ConditionalNonVacuity` | `nonvacuity_theoremB6_conditional` | 0 | 3.33 | 6,863,236 | 0 | `114 → 114` (identical) |

## Repository review checks

- `./review.sh --sources`: exit `0` — verified `review/SHA256SUMS`, `10,335` base + `1,107` native-SOL end-to-end + `8` SPL Lean source hashes, all `20` headline target modules, archived devnet receipt, and full import scan of `11,083` project modules.
