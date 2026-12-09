> Superseded, 8 December 2026: this file records the first compile attempt, on the candidate that still contained the loop rewrites (Rust 0c58ffd18e4), where two packages failed. The pin's Rust is 61f7a4126a5 (no loop rewrites); its four packages compile (18 of 18) in the roots named in `tools/pinnext/base_paths.txt`, and `tools/pinnext/TARGET.txt` is the target line for every job of this pin. See `docs/privacy/RUST-NEXT-PIN.md`.

BLOCKED: base-verifier (AspisShared + AspisX1, 6/6) compiled and sealed; ProverAspis.Funs (exit 1: 15 #i32 vs U32 errors) and AspisX2.Funs (exit 1: sorryAx matcher in load_deposit_inputs_v1) failed in emitted Lean sources; WrapD emission CHANGED (R1PublicChallenges moved to aspis_prover::R1PublicChallenges).

TARGET: pin-next 20261208; Rust candidate 0c58ffd18e4; prover build QUICK only; ProverAspis/Funs.lean sha256 c89afb070fb1e0cf44efeda76866df8bff8f231af1dc2a62e7b376752601f06e; ProverAspis/Funs.olean sha256 prefix NOT_COMPILED; AspisX1/Funs.lean sha256 cb6df695896a290712e2b0633df2ea2afc9653c965f9ad0ddbe4b2aa4d7c7137; AspisX2/Funs.lean sha256 3409116c3e396abefde74a68fb306734b4e94dc35bc4d76de979a58b26adb13c; claims are about the 32-bit (wasm32) page build

## 1. Verified 12 Emitted Files (`adfa09085b9`, all 12/12 match `RUST-NEXT-CANDIDATE.md`)
- `ProverAspis`: `Funs.lean` `c89afb070fb1e0cf44efeda76866df8bff8f231af1dc2a62e7b376752601f06e`, `Types.lean` `980e853f3bfedc5155fec41a888c7f459af2c13e11a1dd07842a54912c4d11fb`, `FunsExternal.lean` `4428cfbd36223f5d25b6ca7b2ceb4077557d684de14df01eba46f2076e72dc99`, `TypesExternal.lean` `9ea928acb0e5d0e5bfd1d47650bc43c50b75b8a149602736b4b337ee5724ac82`.
- `AspisX1`: `Funs.lean` `cb6df695896a290712e2b0633df2ea2afc9653c965f9ad0ddbe4b2aa4d7c7137`, `Types.lean` `f4061d1e1c075cc86a1a1beb28de1db03ab1646e45e8aad5beccb3447482d0b4`, `FunsExternal.lean` `70434022d0ae1a08b4f29726970f39c1d29e7ffc901c3d7d4d9abe1c304803ce`, `TypesExternal.lean` `0ccf622d3e5dc341a3cb7558c56a148fbcfa07043f77f8a77f3783b31b0c35e3`.
- `AspisX2`: `Funs.lean` `3409116c3e396abefde74a68fb306734b4e94dc35bc4d76de979a58b26adb13c`, `Types.lean` `ca5239d11e5ff87ffdb2094e41c1c7192fc5f825bffe424574f6f66dbd39a621`, `FunsExternal.lean` `a3e0e41ebafcfb4f6e9309923ab123e9ff7e7946e2d45d6984a4dc760c05ce6c`, `TypesExternal.lean` `477b6e53f33793a36714ad6124450e9e8ca17e20cda40c2542167de1a9c5755c`.
- `proofs/extracted/shared/AspisShared/`: untouched in `dc009d00cad`; compiled fresh into `base-verifier/objects` (`FunsExternal.lean` `352ccc0a...`, `TypesExternal.lean` `f2dca554...`).

## 2. Per-Module Compile Receipts (`OFFLOADS/pin-next-20261208/`, runner `lane_run.py` rev 7, `pin3`, `6G`/`8G`/`-M7000`, `swap=0`, `rev=adfa09085b9`)
| Root / Module | Exit | Wall (s) | Peak RSS (KiB) | Object SHA-256 (16 hex / full) |
|---|---:|---:|---:|---|
| `base-prover-quick`: `ProverAspis.TypesExternal` | 0 | 1.11 | 1,465,028 | `dabc803978cbc5e5` (`...1ca04cde`) |
| `base-prover-quick`: `ProverAspis.Types` | 0 | 4.89 | 1,762,612 | `001efb5925660c9f` (`...b3bf99be`) |
| `base-prover-quick`: `ProverAspis.FunsExternal` | 0 | 1.20 | 1,490,980 | `c8e1a6f4fa309ae1` (`...ba1f8ffc6`) |
| `base-prover-quick`: `ProverAspis.Funs` | 1 | 68.32 | 4,485,084 | NOT BUILT (`rev18` lines 2904-2925, `popcount_u16` 18390-18400, `selector_mask_sum_16_loop.body` 18432: `#i32` passed to `U32`/`U16` `wrapping_shr`/`wrapping_shl`) |
| `base-verifier`: `AspisShared.TypesExternal` | 0 | 1.03 | 1,459,284 | `928ac127aa0497c9` (`...31ea48a5`) |
| `base-verifier`: `AspisShared.FunsExternal` | 0 | 0.99 | 1,468,276 | `a4a6616be8923cd8` (`...214d47ce`) |
| `base-verifier`: `AspisX1.TypesExternal` | 0 | 1.12 | 1,465,516 | `ef5fdf9b2a0c059e` (`...4708c143`) |
| `base-verifier`: `AspisX1.Types` | 0 | 3.59 | 1,701,924 | `a22cb302b9ba65cd` (`...bbca44ab`) |
| `base-verifier`: `AspisX1.FunsExternal` | 0 | 0.93 | 1,481,900 | `306fc1532bcc2437` (`...c0fa3daa2`) |
| `base-verifier`: `AspisX1.Funs` | 0 | 39.84 | 3,412,008 | `83ecfa4830b61b2c` (`...8b8a9e45c4aaffa1c327e1b88b48c23`) |
| `base-pool`: `AspisX2.TypesExternal` | 0 | 0.81 | 1,478,628 | `f42808a5dcaa1e32` (`...4ac744616`) |
| `base-pool`: `AspisX2.Types` | 0 | 3.40 | 1,691,852 | `6f70459755b368cf` (`...13a5f067`) |
| `base-pool`: `AspisX2.FunsExternal` | 0 | 0.99 | 1,493,616 | `8234024ba3521929` (`...493f04ac3`) |
| `base-pool`: `AspisX2.Funs` | 1 | 16.38 | 2,095,136 | NOT BUILT (`pair_forest.load_deposit_inputs_v1` line 21634: `Invalid match expression: 'val3' ?m.257` / `elabDoMatch: sorryAx is not a matcher`) |
- Sealed `base-verifier/objects` (6 objects, `SHA256SUMS` sha256 `de93cca284dbb056d0c7d85b97b93c3e069332e93d75a309df3b43dfb6fe276a`). `base-prover-quick` and `base-pool` left unsealed due to `Funs` failures.

## 3. Page Wrapper (`WrapD`) Emission Check (`OFFLOADS/pin-next-20261208/wrapd-emit/{flag,wasm32}`)
- `emit.sh` (flag form): exit 0, wall 175.75s, peak RSS 726,388 KiB, swap 0, LLBC `has_errors=False`, LLBC sha256 `a03a339d10dea9b0...`.
- `emit_wasm32.sh` (real wasm32): exit 0, wall 205.05s, peak RSS 931,372 KiB, swap 0, LLBC `has_errors=False`, LLBC sha256 `82be523cd61f31c0...`.
- Flag form and real wasm32 outputs are byte-identical: `Funs.lean` `d192b47c507c3ecab2077d9b8f2d8f37809bdef357e0c8f0df79542e31371fdd` (13,702 B), `Types.lean` `d678b7b4d1a280abcdb0d26b78db42ffb94a38728d380743983166f51e27e3a4` (11,877 B), `FunsExternal_Template.lean` `a816059d3f1005a071b396850653dae2c3ca1eddcb3f7efd7fa3dae41cc15ff1` (8,511 B), `TypesExternal_Template.lean` `2fb065634ccc35885f13ba22e30119035d51cee1024a8df1940111bc702c3ea6` (6,072 B).
- **CHANGED vs tree** (tree files untouched; new files saved in `OFFLOADS/pin-next-20261208/wrapd-emit/`). Non-`Source:` declaration diffs:
  - `Funs.lean`: 0 declaration diffs (`Source:` line-number comments only).
  - `Types.lean`: added `structure aspis_prover.R1PublicChallenges`; `aspis_r1_cost_probe.prover.AttemptCheck.accepted` parameter changed from `aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges` to `aspis_prover.R1PublicChallenges`.
  - `FunsExternal_Template.lean`: `aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted` parameter changed from `aspis_z4b_probe...R1PublicChallenges` to `aspis_prover.R1PublicChallenges`.
  - `TypesExternal_Template.lean`: removed `axiom aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges : Type`; added `axiom aspis_core.field.wide_exact.WideExact : Type` and `axiom aspis_core.field.QM31 : Type`.

## 4. Path File, Tools, and What Was Not Done
- Added `tools/pinnext/TARGET.txt`, `tools/pinnext/base_paths.txt` (new roots first, then `base-20261125` library roots; zero old-pin roots), and `tools/pinnext/pinnext_env_check.py`.
- **Not done**: did not edit any `.lean` or emitted file; did not compile `base-wrapd/objects` (both because `WrapD` changed and `ProverAspis.Funs` failed); did not seal `base-prover-quick` or `base-pool`.
