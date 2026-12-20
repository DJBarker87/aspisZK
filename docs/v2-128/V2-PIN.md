# Aspis V2-PIN-1: frozen source, toolchain and artefact pin

`V2-PIN-1` freezes the rewritten Aspis V2 Circle STARK payment verifier and pass-11 prover so that all subsequent Lean refinement proofs, security audits and compute-unit measurements target one fixed implementation rather than earlier experimental trees. Both the verifier and the prover reconstruct deterministically from base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the ordered Python overlay chain in `docs/v2-128`, followed by the extraction rewrites in `docs/v2-128/extract`. The earlier design-of-record verifier ELF `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5` (`1,749,208` bytes, recorded in [V2-RECORD.md](V2-RECORD.md) and tested on devnet before the extraction rewrites) is **SUPERSEDED** by the rewritten verifier ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` (`1,751,744` bytes) because the Lean refinement campaign verifies the translated code produced from the rewritten Rust sources.

Target not yet established. The objective is more than 128 bits of classical attack-work security without grinding and at most `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) every STARK and interactive oracle proof term exceeds 128 bits and their sum gives `133.546341` bits per submission without grinding, while SHA-256 binding sits at the generic `2^128` birthday scale and the single-proof statistical distance bound in [ZK128.md](ZK128.md) is below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries. Establishing the contract for the compiled on-chain path still requires complete accepted-run refinement of the emitted verifier (`AspisV2/Funs.lean`) to the soundness model, prover refinement (`AspisV2Prover/Funs.lean`) to the privacy model, a concrete campaign bound accounting for shared hash logs and binding assumptions, cross-call entropy freshness in production wallets, and correspondence across the Solana runtime, SBF compiler and pool settlement boundary.

## 1. Proof format and protocol parameters

The pinned verifier and prover implement the fixed `65,372`-byte proof format of [V2-RECORD.md](V2-RECORD.md) without altering the transcript preimages, wire layout, field tower, Merkle tags or settlement checks. Verification and pool settlement execute in one Solana transaction after proof staging under the strict `1,299,999`-CU budget.

| Parameter | Pinned value | Status |
|---|---|---|
| Base field `M` | `F_p`, `p = 2^31 - 1` | Exact |
| Semantic and commitment field `F` | `M[X]/(X^5 - X - 6)`, `|F| = p^5` | Proved irreducible over `M` |
| Opening challenge field `G` | `F[Y]/(Y^2 + 1)`, `|G| = p^10` | Proved irreducible over `F` |
| Circle domain and leaf count `N` | `N = 2^21 = 2,097,152` leaf fibres (`n_0 = 2^23` points) | Exact (`k_0 = 1,024`, rate `2^-13`) |
| Opening queries `q` | `21` distinct fibre indices in `[0, 2^21)` | Exact (`64`-draw scan, no grinding) |
| Committed columns (`COLS`) | `30` (`27` base `M31`, `H1`, `H2`, `D` in `F`) | Exact (inactive-balanced to zero) |
| Semantic hash | Width-24 Plonky3 `0.6.1` Poseidon2 (`d=10, c=10, r=14, R_F=8, R_P=22`) | Exact (`40`-byte canonical digests) |
| Merkle trees | Binary SHA-256 (`TREE_ARITY = 2`, `TREE_LEVELS = 21`) | Exact (`[347, 347, 307]` sibling slots) |
| Column batching and OOD sampling | `G-aff` (`g[0] = 1`, `29` independent `g[j]` in `G`), 3-point OOD in `C(F) \ C(M)` | Exact |
| Wire magic, domain tag and variant | `MAGIC = "ASPIS5BG"`, `DOMAIN_TAG = "v2-f5h-a2t-gaff-b21-q21"`, `Variant::S2` | Exact |
| Proof size (`PROOF_BYTES`) | `65,372` bytes | Exact (fixed layout) |
| Return data (`ASR24V01`) | `888` bytes (`8` magic + `32` binding hash + `848` afterstate) | Exact |
| On-chain execution model | Verification and pool settlement in one transaction after staging | Measured under `1,299,999` CU |

## 2. Base commit and ordered overlay chain

Both reconstructed Rust trees archive `Cargo.toml`, `Cargo.lock`, `crates`, `programs`, `history/probes/poseidon-pair-probe/program` and `xtask` from pinned Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` (`2026-12-11`, verified in `prepare_review_v2.sh` and `generate.py`). The verifier applies Stages 0 through 9 via `prepare_v2_record.sh` and then applies `extract/rewrite.py` and `extract/legacy.py`. The prover applies Stages 0 through 9, Stage 10 via `prepare_v2_zkfix.sh` and `v2_private_rank.py` (pass 11 publication checks), and then `extract/rewrite.py --prover` and `extract/prover.py`.

Every prepare script, Python overlay, injected Rust module, test driver and stage checksum manifest (170 files in total) is hashed in [v2-pin1.sha256](v2-pin1.sha256). The tables below list the 112 executable overlays, prepare scripts and injected source modules in exact execution order.

### Stage 0: base 17-query domain (`prepare_review_v2.sh`)

| Order | File | SHA-256 |
|---:|---|---|
| 1 | `prepare_review_v2.sh` | `2a8c2d04b1b9df74b0813bfb5377fe0b1bbb075b1c05429d3e5ed6970787796c` |
| 2 | `terminal_domain_prepare.py` | `e839c14e845450d5413377b18c5ee2d917114ff6b5ad1871952b748db7e714c7` |
| 3 | `generate.py` | `b0fe0a9f08876ce8534b052251899c17c1a70155a9a4114b8508827148f7cb4e` |
| 4 | `q.py` | `6d0ef2d2b5f3ca0e90a0acf602a1165ea1611351ee7a0c898a7be2ad81f36e61` |
| 5 | `opt.py` | `58d95f5a4107fc82f6d782bbe9816ad311976e147bb3d5205da1631243528bf0` |
| 6 | `mix.py` | `11df027550043a88124bebd9e0ec18f0c5c8f51d9b6668e36fcf20d0d8d30465` |
| 7 | `parent4.py` | `eaf7e292d22f321f141e8cfc4d7a102c41e6cbea3f92d045c20009e85f9a7f71` |
| 8 | `width.py` | `7e2c7bd78a5b55d1bd1f93e9ace2ec833cababe0b853c3963ce6d8568e16c802` |
| 9 | `kernel.py` | `8790b22403ac7caa788167dbbfb6995acbc5e2815331ae8183d3eb2297d93cdb` |
| 10 | `hot.py` | `2d930437bc130c635ede6f58ca34a53fefb838fecce27ad37ecbe5ad9071d287` |
| 11 | `shared_sort.py` | `4eaa039e0997252beb42bf63f3b38655533c7e995466e3f90ab0a46f0f491f22` |
| 12 | `finalscan.py` | `9d0ec98134f15994a53d9b4a21cfee92140b7fbcea9151ea69b69cc75ec39187` |
| 13 | `oct.py` | `3f1afeff1a882b3f7e6f82a2a8a64223ea802b95baf92ee273682b47c915601e` |
| 14 | `oct.rs` | `50d25cc8fe9a22e7773791b4023843008debcaa0a16ff0217b3fcb1ad5d24922` |
| 15 | `scan_opt.py` | `5a969ca59bf51d950413fbd127393d69063769233b696dab81b61be745207c2b` |
| 16 | `terminal.py` | `b255109d03ad789100f7699d25f3f04ee345498805cbbe0e39677d7c2cc6fda1` |
| 17 | `terminal_domain.py` | `67b844083f2796c52e0b7db8180338d4205710c387fea624850c2a1833e74edc` |
| 18 | `terminal_domain_guard.py` | `0d88c9037914f8dadb71cb302915bbb28b3829148b2d57adf1e62554737a8e3b` |
| 19 | `terminal_domain_oct.py` | `c8d11d56eeac1a85230f4fcf13c9aa5b2bbcc1367f37d3c42603e83d48071100` |
| 20 | `terminal_domain_line.py` | `393e3f747a9f33cdff4f280f3ff3d8a9e2697090fdaac18bac4fe0a7c47cd599` |
| 21 | `terminal_domain_lanes.py` | `08a31ae1158da3d7e28a11cbc30b2169c0c1f26802746ecc730a8193ba18e385` |
| 22 | `terminal_domain_reduce.py` | `3ac070f5517fda714bf2174f141528dbd6d0577b2f2f4744abc248ade4621301` |
| 23 | `terminal_domain_chunks.py` | `528e07b2456d2d373dd711f3612125c8be1af5276fea60353a63746250833844` |

### Stages 1 to 6: wider challenges, masking, dual copy, five-coordinate points and openings

| Order | File | SHA-256 |
|---:|---|---|
| 24 | `prepare_semantic_wide.sh` | `5d1df9860028a812ce1a185a82db5306305e4fe78e6ebc676321d2580cb99923` |
| 25 | `semantic_wide.py` | `574d4232231a2dae134b066f59ba4244fd5f077e26fcbc0ff2296701969ad61b` |
| 26 | `prepare_mask_wide.sh` | `b8b31c1086bfcc5c3aafddbb533ed61a5a3f949308392d489d47f8e22b170534` |
| 27 | `mask_wide.py` | `e44a9a08afd7837430177a406adc05bba2a0baa389e6a2be11ff13a728b0868d` |
| 28 | `mask_split.py` | `afebbc492bd38ddc0aed02fb6b3436e5e6c773db8718d339922ce31c95e83cbd` |
| 29 | `mask_shift.py` | `bf636cbd8d99419380997ee056a673e7fab2053e037cc8ed9204b567156c4337` |
| 30 | `mask_packed.py` | `6d8b1faa49c91baf1d237ef3d3fd820bfae482476cd4cb8e19e8882838b98f58` |
| 31 | `mask_guard.py` | `0fe9bbd1acf8ad6663c0e1a79b24506fc365200bd941a1150b9707737368f024` |
| 32 | `mask_units.py` | `b5699ef6b062c96ea332ee41b8bc535795cc53cdf7e482340040eb7f98c11ce2` |
| 33 | `mask_check.py` | `6f383b375c79b6c36c5ca2775033f937e4019a97f36f5fc54c0efbfaba446434` |
| 34 | `prepare_theta.sh` | `1b71c708701af63d8225e5641a1ad3dbdf207972322e54743549685bf2e7d7ec` |
| 35 | `theta_pair.py` | `ce5bc82fa001db2458d4a1eaaae0705df414fd1fb93724de9adbc1712516aba3` |
| 36 | `theta_horner.py` | `18421537fa8be20055d6ad723925dbfea863b4564565670bcdf0bf515b96981d` |
| 37 | `theta_check.py` | `44ddd91fe4bd5a657e83d79e6b56b9859d548aa2bee1dd7cd7558ed47e740d99` |
| 38 | `copy_rank.py` | `2625d47d5dbe1a98ca4e9f3a5906ecac18a52a36c44669a1c310e8d85b45c285` |
| 39 | `prepare_copy.sh` | `593483da03416fe30706165f0f43afaf930d1195d947452a0028753d460cad99` |
| 40 | `copy_pair.py` | `79cc8664350db0bde1ebba94e311d0655a34055705b09554f5e1bb67f9410774` |
| 41 | `copy_layout.py` | `cf4851c70faee9dd5921322daf29ed0c33135cf4fb9b257c942da1c2e635845b` |
| 42 | `copy_shared.py` | `b34f1ae65c4c95273cae106c93e6dfc09627c7e47a6734570c2a5ecf8b308cc1` |
| 43 | `copy_short.py` | `5f4a12764d99a0862014b9a53c981fcb2af4f4a2a5e1ced2172225e1c97c9f0e` |
| 44 | `copy_check.py` | `2d9062f971af80ac9b8b9ba2c919674f8ba0119967df4416d79f7719fedf6b5c` |
| 45 | `copy_arithmetic.sh` | `87abed61c531ce53ac27d6f744c71ee16d634349c303e03dd6cdaa4bf6e07e7d` |
| 46 | `copy_sparse.py` | `58dda43ae92775a953b87d42263615d581c6833db9203a88d57312e5a20998fe` |
| 47 | `prepare_point.sh` | `16a2f21a5ca72ef47398865e2497f553cc5a795f91a0f6e18a1565859a902596` |
| 48 | `point_terminal.py` | `b9d00fcd051c2823048b1cc30399a789094343fed1927beaab91f456b24992dd` |
| 49 | `point_check.py` | `033e5e8285989826d96db1072e1436d830d1bbe6da8cefd68e7c54f27ed6e910` |
| 50 | `point_rounds.py` | `57590536987698308c4c85bc1b572d0efbdb8e59a5e3310c6801050d8b4f46f2` |
| 51 | `point_wire.py` | `9e7902edcf483745da4a587d5cdb2b770006fe50dc1f7c5088a758ca4c37969d` |
| 52 | `point_weights.py` | `8aa337e323608e969ce050ca9bd19f047a6cb202ae8023f2916cac0a180c4780` |
| 53 | `point_verify.rs` | `4b18d89834c96eddaf27d8c21cb6ed0310d6055bc906947ea1756768058e109b` |
| 54 | `point_weights.rs` | `8c5100d26d1f8719f1f3634ebcdf94475e58dbdcb14f1062bac59fef6e2950e4` |
| 55 | `prepare_opening.sh` | `a810a084ea20aad18c42071467a27b61aec30169f44e11790b3762f629fdeaa1` |
| 56 | `opening_point.py` | `81dc5ee0e1733fd5c9aa46cbd7c70aca4e5543261b2e4db9f8cf3ab6917d5440` |
| 57 | `opening_frames.py` | `1b55cfbd4d89a8d502ff3bce9b5334f78c61b0467921b6848752f39cc84abb7c` |
| 58 | `opening_opt.py` | `537eb117d84cf90f6320bd24ffd8699ec0732ba66ad001fd9115a1fd82814776` |
| 59 | `opening_sparse.py` | `7e40fee22735dba1495839a8582b7a8ea04364b958d5eb59f769cc319e6c53a6` |
| 60 | `prepare_opening2.sh` | `c9d7d75c816a133385002241072b29fec5061211856d05a1f946887747c6a4ab` |
| 61 | `opening2_arithmetic.py` | `b62b05fd04a5108069916dcc2cdb37b9bb24daf437fbed37b224c5de5b2466ec` |
| 62 | `opening2_dots.py` | `01d7c2fddac51d9b0947e24590d90c45c391cf43b555701e18d4e991aee3164b` |
| 63 | `opening2_algebra.py` | `8b366b09a9a0029967771704b08fa319198d5f78a00ea01004ef4930ee77a150` |

### Stages 7 to 9: quintic field, width-24 Poseidon2, hardening, binary Merkle, `G-aff` and `opt1`–`opt8`

| Order | File | SHA-256 |
|---:|---|---|
| 64 | `prepare_f5.sh` | `f2c2093bd5a7492b9caf8c722a8e509747ad7628d9d25bac3f8c1b2a8b626d42` |
| 65 | `rest_opt1_adapter.py` | `1bd0bc7fd8d7768f2d60468a947cd234f80a202f468394efc3542174c40f53ed` |
| 66 | `rest_opt2_transcript.py` | `28d14b89caf60a6be1806b0344bf1b69048b88883456d11c2e2326375541f4e9` |
| 67 | `rest_opt3_merkle.py` | `4b985f5e4041ac98df378c36ffb09c37b194f5bb446ee17418d251997ca7826a` |
| 68 | `rest_opt4_batch.py` | `6aaed32558771ba829cc1fe04d0f940c9406e510930822fe2d6e2d12afc971e0` |
| 69 | `rest_opt5_final.py` | `64e684d4727356e733659d1489e15772b10536985a7678444630e8745f9f25a3` |
| 70 | `f5_core.py` | `bcde0df833089e1dd10775e010a49b08bbb2c0eac01163717158e44d84b74557` |
| 71 | `f5_statement.py` | `669aee69c6866e452398f7081a8ffcee3466f2dd149d54cc5e3d333fcc13e6dd` |
| 72 | `f5_verifier.py` | `d0c2506e6322132d6f2eada6bcd36a21753d560a99290f6289a8e8a038d45cbe` |
| 73 | `f5_prover.py` | `dff9d5cf28cd2f659cf6b2a2b644b8a1ec3d6f901763b1efa292f49166f2169b` |
| 74 | `prepare_f5w24.sh` | `c60b5e9b2385eebb54819967807c72d3f44ccf561f3d52a7367f9310a09df474` |
| 75 | `f5w24_statement.py` | `4d741c3773a3bb3f7b3389aa1e97b1e4b37e3ee654922c8db4727a1d8f3c7ed5` |
| 76 | `f5w24_verifier.py` | `837d59abee52358f23cb9325113f8713ab4ad7021794a4e722014ba6e6aff700` |
| 77 | `f5w24_prover.py` | `c8f622d95d66a1826db450a5f11bb4c3f9294e29da1bc58151dc6279ba92d296` |
| 78 | `f5w24_pool.py` | `744782a2547190ac55f9b20f0a41239d607dd84eddad56e17baacf2e0dc5b574` |
| 79 | `prepare_f5h.sh` | `e0466e7afab115291ebcd1a83f88e10592760dc74b34734980d8137f13e379af` |
| 80 | `f5h_settlement.py` | `d7a312b81137f688cc25fbba4ade61aa180b4bd32ebf8b50c7ea845b4eba63d8` |
| 81 | `f5h_privacy.py` | `ac453fc7dcec70ee9273ff551f6cfc140581a1a029b83425c40368a0a3802127` |
| 82 | `f5h_security.py` | `dac5ec9b7c12d2b06987f4240898698bb327bbffe8afde02ac7c39d563af484c` |
| 83 | `prepare_arity.sh` | `b936bd51358507612d0da59881a45b8beb60e298d6752290ae5d2c35e78b96b1` |
| 84 | `arity_merkle.py` | `895fbb51c62b802d9f2ae29d613d57ea250c267f8ef44ec38b5e54f82922528e` |
| 85 | `arity_trim.py` | `9ae1ff54a0913fa8feeeba994163ff70704ea3319c1a53e3dec466cee9d38d6c` |
| 86 | `prepare_ram.sh` | `9b673395f059453144ea135cb6ad03739f4c713e3bc076794deab61bdd78a543` |
| 87 | `ram_reduce.py` | `ad936478c6f44b755a47897794f6d2f10314e5a4a09756aa34c3338930dfa420` |
| 88 | `prepare_bincu.sh` | `2f8d4a6337cb8826cec6001dd8c8d1677cedeeeba3d021c7d9b35e62c9558d70` |
| 89 | `bincu_gaff.py` | `1eb15fb68984d74ccd6601a453611a617c1bfb8377a7d779e8070df590219e12` |
| 90 | `bincu_opt1_joint_base.py` | `1d2371a53ddd8b953d7e506ebcb93f923e7679fe1218723113d131b218e8b60c` |
| 91 | `bincu_opt2_field_wide.py` | `49290529e8b46424813520f4f56fac173ca431fc6c214e83a60a077200052027` |
| 92 | `bincu_opt3_terminal.py` | `c3da05404c024535d432a7c769109c5ee6e0356ddec50c5b6bbb25444dc4ecd1` |
| 93 | `bincu_opt4_merkle.py` | `d7e00942f3ea96dc7e50e0ccf104342a04fc9c2c01d82ecec035707b95995b79` |
| 94 | `bincu_opt5_adapter.py` | `b2da94c9ac3d63c62ec3c330ace89b5a6fa3fa937559bb919b51b5c79ccda2ed` |
| 95 | `bincu_opt6_transcript_slices.py` | `4fa39b11e2cfc6f35fdf2a9c6fda63a525e3ff03f0020cb9cd57f42d2ce25fb9` |
| 96 | `bincu_opt7_weights_merkle_pair.py` | `1eb8e352a8fc7c057af2085cf31474f06933deb1f718580556cd3f5017a482f5` |
| 97 | `prepare_domain2.sh` | `c7639cabc2b62d526c7c5b6df63c295cabd09b71912f59489005c38d05633fd8` |
| 98 | `domain2_scale.py` | `cc2d34e805ebc4e45804e9ec8ab0874811b06b142366473cc6845f3c88bd07cc` |
| 99 | `domain2_speed.py` | `1e605abc335e34ace5ff8d4fe9fd3158ea784b69596f676f5d5cf56c01910ab1` |
| 100 | `speed_kernels.rs` | `0241f84910b93f5d4ac4ad6f7acfa8921c5d577f69a0865045d72fcd4682b0bc` |
| 101 | `speed_wasm_lib.rs` | `90bfc29cfedf947f3170518523c39b490cd9c33cc59996af40f3d80ef2fe892f` |
| 102 | `prepare_v2_record.sh` | `3f8d7f0d1f487bd4bdaf0f2dcebb50e1ff89503879b1f8bae7194d7dd01bf02d` |
| 103 | `v2_opt8_d21_cu.py` | `32118d99598ceca7278c79146dc489b8d9e2228e148a6f4ee3b61abe31da69de` |

### Stage 10: prover privacy fixes and pass-11 rank publication checks

These overlays apply only to the prover tree. They leave all verifier, statement and pool files unchanged.

| Order | File | SHA-256 |
|---:|---|---|
| 104 | `prepare_v2_zkfix.sh` | `544404c29e6c16c7152c9f61d5c5294c66a8adb534d6c3c311631256b9b7de65` |
| 105 | `v2_zkfix_seed.py` | `ee5ae7bfea85273e8bc1e929ac4bd17f250cf61a1cfa399c9f8ae0a4e6915690` |
| 106 | `v2_zkfix_reject.py` | `90435c7bf57f67052d00f4706f7a81d2fc8245326f9dc4c2a52118a4e30fca6c` |
| 107 | `v2_private_rank.py` | `4867148da9e4010c467cce64759a0e40b8f3349033dcef773fb085318c92a20d` |

### Stage 11: Aeneas extraction rewrites (`docs/v2-128/extract/`)

The verifier branch runs `extract/rewrite.py` and `extract/legacy.py` on top of `prepare_v2_record.sh` and checks all 15 modified files against [extract/rewritten.sha256](extract/rewritten.sha256). The prover branch runs `extract/rewrite.py --prover` and `extract/prover.py` on top of `prepare_v2_zkfix.sh` plus `v2_private_rank.py` and checks all 13 modified files against [extract/prover-sources.sha256](extract/prover-sources.sha256).

| Order | File | SHA-256 |
|---:|---|---|
| 108 | `extract/emit_v2.sh` | `e8be2a864bf97dcd222de5d8efacd84298f39a59fe03d3d25ba8e4b1a2aa8690` |
| 109 | `extract/rewrite.py` | `0cebe7fe54ccb087498faccc3a4c71576156232dc6bd38063feba2c94278e841` |
| 110 | `extract/legacy.py` | `fa0d892e116b885f10212c2f96b733033c4f3db3d8a59c8978c54ee4b931fdcf` |
| 111 | `extract/prover.py` | `ede0272505509d8d2b659a70eba2cf2740b90908fc3769a99a48f499d5710df0` |
| 112 | `extract/inventory.py` | `d50030b90df9717147fd86895bac1685458dae4f62b2403112f60dd0a5986bc2` |

## 3. Pinned toolchains

The table below fixes every compiler, translator and proof-assistant version used to build the SBF verifier ELF, extract the LLBC and Lean modules, and compile the generated Lean output. The three translator binaries match [build/proofs/emission/TOOLS.md](../../build/proofs/emission/TOOLS.md) and [extract/tools.sha256](extract/tools.sha256).

| Component | Version or commit | SHA-256 or notes |
|---|---|---|
| Rust host toolchain | `rustc 1.94.1 (e408947bf 2026-03-25)` | Native differential, mutation and LiteSVM host binaries |
| Rust Charon toolchain | `nightly-2026-09-17` (`rustc 1.100.0-nightly 923c95cdf 2026-09-16`, `cargo 495c385d0`) | Offline locked host release build (`overflow-checks = false`) |
| Solana SBF toolchain | `solana-cargo-build-sbf 2.3.0`, `--tools-version v1.57 --arch v3` | `1.95.0-sbpf-solana-v1.57` (`rustc 1.95.0-dev ae660768a 2026-08-17`) |
| Charon | `0.1.315`, commit `454586e9b770231e66d2062993e632dfc06463e2` | Submodule `crates/minirust` `c0b555e5b15accc6c1366b1d911a1bfd49c3d9d0`; `charon` `57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851`; `charon-driver` `6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845` |
| Aeneas | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` | `aeneas` `230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91`; `Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` (with the one recorded hunk in `backends/lean/Aeneas/Data/Discriminant.lean:133`) |
| Lean | `4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` | Release build (`x86_64-unknown-linux-gnu`) |
| Mathlib | `9d581dfff2e41de989072ea63abf3daf69311520` | Clean checkout inside the precompiled Aeneas Lake cache |

## 4. Pinned artefact hashes

Every artefact below was reproduced on `BUILD_HOST` from a fresh Git clone containing base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and repository head `eff967a19f4cf96e28e6fcc41a33dde8aec0d13d` using only committed scripts (`emit_v2.sh` and the `prepare_*.sh` chain). Normalised LLBC hashes replace the two absolute strings for the source directory and output filename with `source` and `out.llbc`, matching the comparison procedure in [EXTRACT.md](EXTRACT.md).

| Artefact | Size or count | SHA-256 | Status |
|---|---|---|---|
| Rewritten verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`) | `1,751,744` bytes (`34` frame diagnostics, `0` in V2/modified modules) | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` | **PINNED (`V2-PIN-1`)** |
| Earlier record verifier SBF v3 ELF (`opt8` pre-rewrite, [V2-RECORD.md](V2-RECORD.md)) | `1,749,208` bytes | `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5` | **SUPERSEDED** (devnet-tested design, not the translated verifier) |
| Pool SBF v3 ELF (`aspis_pool.so`, unchanged) | `411,544` bytes (`28` frame diagnostics) | `a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b` | **PINNED (`V2-PIN-1`)** |
| Rewritten verifier source tree (`AspisV2`) | `850` files | `de79da2043edf24411eaf93b126581f8b9fa257e47f75af52563ffbc87ab5e44` | **PINNED (`V2-PIN-1`)** |
| Rewritten prover source tree (`AspisV2Prover`) | `856` files | `29144bdd19cdb44c68e998421df8e785ed9ac2a11e777b89be508313db57c0cc` | **PINNED (`V2-PIN-1`)** |
| Verifier normalised LLBC (`strict13`) | `1,554` function declarations (`has_errors = false`) | `a5909fc8badebb4bf932f305551c2de508df6707616442d2dbb3018cdcd71e23` | **PINNED (`V2-PIN-1`)** |
| Verifier `AspisV2/Funs.lean` | `0` Lean errors, `0` `sorry` | `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` | **PINNED (`V2-PIN-1`)** |
| Verifier `AspisV2/FunsExternal_Template.lean` | `0` Lean errors | `55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181` | **PINNED (`V2-PIN-1`)** |
| Verifier `AspisV2/Types.lean` | `0` Lean errors, `0` `sorry` | `fd567f06e073d65d901dbb6383f2b9dbc243732d97fcb03d4fa96b9f7bac6030` | **PINNED (`V2-PIN-1`)** |
| Verifier `AspisV2/TypesExternal_Template.lean` | `0` Lean errors | `0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910` | **PINNED (`V2-PIN-1`)** |
| Prover normalised LLBC (`guarded`) | `1,013` function declarations (`has_errors = false`) | `a0699210747ddeaefe24bf7270a64b620a8e2061f59db0bd6f277ebee6b00e32` | **PINNED (`V2-PIN-1`)** |
| Prover `AspisV2Prover/Funs.lean` | `0` Lean errors, `0` `sorry` | `4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d` | **PINNED (`V2-PIN-1`)** |
| Prover `AspisV2Prover/FunsExternal_Template.lean` | `0` Lean errors | `dd9cba183d7f9a0c2923aa3c74112c3815f528f81f697080d7f0effd02748dfb` | **PINNED (`V2-PIN-1`)** |
| Prover `AspisV2Prover/Types.lean` | `0` Lean errors, `0` `sorry` | `5d4485fb0be7cf79fa03c22f2086780a725d177e40c75d181b06987638f49ff9` | **PINNED (`V2-PIN-1`)** |
| Prover `AspisV2Prover/TypesExternal_Template.lean` | `0` Lean errors | `21a65c6e70be49f22aeaa32675f8c76497a481c88787f6f7be7b999ff8626f3d` | **PINNED (`V2-PIN-1`)** |

## 5. Fresh clean-clone reproduction on `BUILD_HOST`

On 19 December 2026 we cloned the repository at `eff967a19f4cf96e28e6fcc41a33dde8aec0d13d` (with base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`) into a new sibling working directory on `BUILD_HOST`, reused the pinned Cargo target and harness caches without modifying any prepared directory, and ran `emit_v2.sh fixtures`, `v2_worst_cu`, `emit_v2.sh verifier`, and `emit_v2.sh prover`. Every heavy command ran sequentially in its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup with `-j3`, release optimisation and zero swap. Total added disk on `BUILD_HOST` across the fresh clone, reconstructed trees, emissions and test outputs was `1.3` GiB.

Run `emit_v2.sh` with `LC_ALL=C` so the shell glob expansion of `raw/<namespace>/*.lean` sorts in ASCII order (`Funs.lean` before `FunsExternal_Template.lean`), matching [extract/lean.sha256](extract/lean.sha256). Without `LC_ALL=C` on a UTF-8 locale, all four verifier hashes still match byte for byte while `diff -u expected.sha256 raw.sha256` reports line reordering.

| Step (fresh clone at `eff967a19f4`) | Exit | Wall time (s) | Peak RSS (KiB) | Swaps | Key reproduced result |
|---|---:|---:|---:|---:|---|
| `fixtures`: SBF v3 build (`cargo-build-sbf`) | `0` | `31.98` | `636,464` | `0` | ELF `86bd5702...` (`1,751,744` bytes, `34` frame diagnostics) |
| `fixtures`: `f5w24_matrix` (strict `1,299,999`) | `0` | `0.14` | `31,612` | `0` | `8/8` signed payments passed, peak `1,265,449` CU, identical to [extract/matrix.json](extract/matrix.json) |
| `fixtures`: `v2_record_negative` (strict `1,299,999`) | `0` | `0.81` | `50,648` | `0` | `61/61` passed (`55` rejections state unchanged, `6` positive controls) |
| `fixtures`: `oct_test` (build + run) | `0` | `0.47` | `127,064` | `0` | `14,276/14,276` ASQ8 walker comparisons passed |
| `fixtures`: `f5h_diff` (native build + run) | `0` | `42.52` | `560,952` | `0` | All hardened F5H statement differential and AIR checks passed |
| `fixtures`: `v2_record_fixture` (`withdrawal` / `transfer`) | `0` | `6.21` / `5.88` | `42,800` / `42,700` | `0` | `672/672` mutations rejected on both (`ff9f2200...` / `9d6a39b1...`) |
| `worst`: `v2_worst_cu` (`1,500,000` trials/case) | `0` | `66.38` | `66,312` | `0` | `11/11` strict passes on `86bd5702...`, peak `1,274,010` CU |
| `verifier`: Charon + inventory | `0` | `57.16` + `1.30` | `773,844` | `0` | `1,554` decls, normalised LLBC `a5909fc8...` |
| `verifier`: Aeneas strict (`-abort-on-error`) | `0` | `359.24` | `5,041,956` | `0` | All 4 `AspisV2/*.lean` hashes match `extract/lean.sha256` (`d43f8547...`) |
| `verifier`: Lean `4.36.0-rc2` (`TypesExternal`, `Types`, `FunsExternal`, `Funs`) | `0` | `1.00` / `4.11` / `0.98` / `69.68` | `4,174,992` | `0` | `0` errors, `0` `sorry`, `boundaries.txt` and `versions.txt` match |
| `prover`: Charon + inventory | `0` | `56.34` + `1.47` | `805,908` | `0` | `1,013` decls, normalised LLBC `a0699210...` |
| `prover`: Aeneas strict (`-abort-on-error`) | `0` | `420.43` | `3,933,392` | `0` | All 4 `AspisV2Prover/*.lean` hashes match `extract/lean.sha256` (`4dced9af...`) |
| `prover`: Lean `4.36.0-rc2` (`TypesExternal`, `Types`, `FunsExternal`, `Funs`) | `0` | `0.86` / `1.95` / `0.97` / `49.08` | `3,460,020` | `0` | `0` errors, `0` `sorry`, `guarded-boundaries.txt` and `versions.txt` match |

## 6. Signed LiteSVM CU measurements on the rewritten verifier (`86bd5702...`)

All measurements in this section ran in LiteSVM with transaction signature verification enabled, verification and settlement in one transaction after proof staging, the strict `1,299,999`-CU budget, the rebuilt rewritten verifier ELF (`86bd5702...`) and the unchanged pool ELF (`a0f5175f...`). No network transactions or deployments were performed.

### Strict eight-payment fixture matrix (measured)

Every payment preserved its exact `65,372`-byte proof hash, `888`-byte return-data digest, transaction byte length, post-settlement balances and replay rejection (`replay_unchanged = true`), and finished between `2,903` and `3,028` CU below the superseded record ELF (`26413556...`).

| Payment case | Rewritten ELF CU (measured) | Delta vs superseded `26413556...` | Headroom below `1,299,999` | Tx bytes | Proof SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | `1,241,800` | `−2,978` | `+58,199` | `1,462` | `bb36385bebe4` |
| `SPL-transfer-fee37` | `1,254,683` | `−2,946` | `+45,316` | `1,627` | `a7286657c267` |
| `SPL-withdrawal-fee0` | `1,252,861` | `−2,938` | `+47,138` | `1,627` | `e8f41df02990` |
| **`SPL-withdrawal-fee37`** | **`1,265,449`** | **`−3,001`** | **`+34,550`** | **`1,660`** | `9de68aead783` |
| `SOL-transfer-fee0` | `1,241,214` | `−2,962` | `+58,785` | `1,462` | `225c0837ecbf` |
| `SOL-transfer-fee37` | `1,244,296` | `−2,950` | `+55,703` | `1,528` | `48b6eb90e6db` |
| `SOL-withdrawal-fee0` | `1,244,355` | `−3,028` | `+55,644` | `1,528` | `cd634626dba6` |
| `SOL-withdrawal-fee37` | `1,242,869` | `−2,903` | `+57,130` | `1,561` | `4a7bba472e15` |

### Signed 61-test negative and rollover suite (measured)

All `61/61` tests in `v2_record_negative` passed against `86bd5702...` ([v2-pin1-evidence/v2_record_negative_pin1.json](v2-pin1-evidence/v2_record_negative_pin1.json)): `55/55` negative cases were rejected with protected account state unchanged, and all `6/6` positive controls succeeded under the strict `1,299,999`-CU limit (`adapter_baseline_v2_ok` `1,200,298` CU, `adapter_v1_flag_clear_valid_ok` `1,196,925` CU, `pool_spl_baseline_ok` `1,265,449` CU, `pool_marker_prefunded_succeeds` `1,268,395` CU, `pool_root_page_genesis_ok` `1,263,881` CU, `pool_rollover_boundary_ok` `1,261,958` CU).

### Worst-case CU search on the rewritten verifier (measured and estimated ceiling)

[EXTRACT.md](EXTRACT.md) left the worst-case query-set search unrepeated on `86bd5702...`. We executed `v2_worst_cu` (built from [v2_worst_harness.py](v2_worst_harness.py) and [v2_worst_cu.rs](v2_worst_cu.rs), `1,500,000` trials per pool state) directly against the rebuilt rewritten verifier ELF `86bd5702...`, obtaining `15` valid `[347, 347, 307]`-sibling hits for `spl5`, `16` for `rol127` and `13` for `gen0`. The full JSON record is committed at [v2-pin1-evidence/v2_worst_cu_pin1.json](v2-pin1-evidence/v2_worst_cu_pin1.json).

| Case (`SPL-withdrawal-fee37`, `65,372`-byte proof) | Parents / odd / swaps | Superseded `26413556...` CU | Rewritten `86bd5702...` CU (measured) | Delta, CU | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|---:|
| `adapter_spl5_fixture` | `1,025 / 440 / 79` | `1,203,299` | `1,200,298` | `−3,001` | `+99,701` |
| `adapter_spl5_wc_min_odd` (`[347,347,307]`) | `1,061 / 420 / 86` | `1,206,308` | `1,203,242` | `−3,066` | `+96,757` |
| `adapter_spl5_wc_max_odd` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,207,496` | `1,204,382` | `−3,114` | `+95,617` |
| `pool_spl5_fixture_normal` | `1,025 / 440 / 79` | `1,268,450` | `1,265,449` | `−3,001` | `+34,550` |
| `pool_spl5_wc_min_odd_normal` (`[347,347,307]`) | `1,061 / 420 / 86` | `1,271,459` | `1,268,393` | `−3,066` | `+31,606` |
| `pool_spl5_wc_max_odd_normal` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,272,647` | `1,269,533` | `−3,114` | `+30,466` |
| `pool_spl5_wc_max_odd_prefunded` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,275,593` | `1,272,479` | `−3,114` | `+27,520` |
| `pool_gen0_wc_max_odd_normal` (`0 -> 1` genesis) | `1,061 / 528 / 78` | `1,273,417` | `1,270,376` | `−3,041` | `+29,623` |
| `pool_gen0_wc_max_odd_prefunded` (`0 -> 1` + prefund) | `1,061 / 528 / 78` | `1,276,363` | `1,273,322` | `−3,041` | `+26,677` |
| `pool_rol127_wc_max_odd_normal` (`127 -> 128` rollover) | `1,061 / 560 / 129` | `1,274,079` | `1,271,064` | `−3,015` | `+28,935` |
| **`pool_rol127_wc_max_odd_prefunded` (heaviest path)** | **`1,061 / 560 / 129`** | **`1,277,025`** | **`1,274,010`** | **`−3,015`** | **`+25,989`** |

On the rewritten verifier ELF the measured odd-sibling difference between `545` and `420` odd siblings on `adapter_spl5` is `1,140` CU (`9.12` CU per odd sibling). Applying the same conservative analytical allowances used in [V2-RECORD.md](V2-RECORD.md) for the remaining `439` unreachable odd siblings (`<= 4,171` CU at `9.5` CU each), worst-case Shell-sort movement (`<= 400` CU) and five extra SHA-256 query-scan blocks (`<= 1,300` CU) gives an estimated analytical ceiling of `1,279,881` CU (`+20,118` CU headroom below `1,299,999` CU). This ceiling is an estimate from measured slopes rather than a formal SBF cost proof.

## 7. Fast verification (`pin_check.sh`)

Run [pin_check.sh](pin_check.sh) to check a worktree (and optionally a build host or local build output directory) against `V2-PIN-1` without rebuilding. It finishes in under two seconds locally and exits non-zero on any mismatch, including if a caller supplies the superseded `26413556...` ELF.

```bash
# Check local worktree (base commit, 170 overlay/driver files, committed extraction
# records, committed Lean model manifests P4/P8..P13/ZK and refine/*runs.tsv)
bash docs/v2-128/pin_check.sh .

# Also verify emitted verifier/prover Lean, normalised LLBCs, SBF ELFs,
# Charon/Aeneas binaries, Aeneas.olean, Mathlib commit and harness on BUILD_HOST
bash docs/v2-128/pin_check.sh . \
  --host BUILD_USER@BUILD_HOST \
  --pin-dir <build_work_dir> \
  --pool-elf <pool_elf_path> \
  --tools-bin <tools_bin_dir> \
  --aeneas-lean <aeneas_lean_dir> \
  --harness <harness_dir>
```

## 8. Evolution policy: creating `V2-PIN-2`

`V2-PIN-1` is immutable. Any future modification to the base Rust commit, any source overlay or extraction rewrite, the proof wire format, or any toolchain component (Rust, SBF platform tools, Charon, Aeneas, Lean or Mathlib) creates a new pin `V2-PIN-2` rather than mutating `V2-PIN-1`. Every proposal for `V2-PIN-2` must include an explicit invalidation assessment before adoption stating which of the following obligations are invalidated and must be re-executed:

1. **Source and extraction pins**: source manifests, `trees.tsv`, normalised LLBC hashes, raw `AspisV2` and `AspisV2Prover` `.lean` hashes, and external boundary inventories.
2. **Formal proofs and refinement modules**: which Lean model modules (`docs/v2-128/lean/`) and verifier/prover refinement modules (`docs/v2-128/refine/`) depend on changed definitions, shifted Lean line/symbol names, or updated Aeneas/Mathlib versions, together with fresh `#print axioms` audits.
3. **Compiled SBF verifier and runtime tests**: SBF v3 ELF hash and frame diagnostics, the strict `1,299,999`-CU eight-payment signed LiteSVM matrix, all `61` signed negative and rollover tests, the `1,500,000`-trial worst-case CU search, `oct_test`, `f5h_diff` and the `672`-mutation native tests.
4. **Prover privacy and timing checks**: the `128`-pair byte-equivalence comparison, fixed-CPU timing check, scripted retry test and browser entropy-error tests when any prover source or toolchain changes.

### Where this comes from

All host builds, Aeneas emissions, Lean compilations and LiteSVM simulations were executed on `BUILD_USER@BUILD_HOST` from a fresh clone of commit `eff967a19f4cf96e28e6fcc41a33dde8aec0d13d` (base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`) inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, LiteSVM only, and no deployment or network transactions. The pin manifest, checker and redacted evidence live at [v2-pin1.sha256](v2-pin1.sha256), [pin_check.sh](pin_check.sh), [v2-pin1-evidence/v2_worst_cu_pin1.json](v2-pin1-evidence/v2_worst_cu_pin1.json) and [v2-pin1-evidence/v2_record_negative_pin1.json](v2-pin1-evidence/v2_record_negative_pin1.json).
