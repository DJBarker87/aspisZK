# RECORD-G39: Zero-padded folded commitment tree in the completeness G32 model

Status: GREEN. All 28 modules in the G32 completeness closure (`AspisHonestFoldedPadded` through `AspisHonestConcreteFullCompleteG32`) compiled with exit 0, swap 0, peak RSS <= 5.66 GiB on `BUILD_USER@BUILD_HOST` via `lane_run.py` (revision 7, `format: pin3`). All 9 audited declarations passed `#print axioms` with 0 violations and no `sorryAx`. Output objects are sealed in `OFFLOADS/codex-g39-zero-padding-20261207/objects`. First remaining failure: none.

## Finding

In `eda951367f2`, the G32 completeness model built the folded commitment tree root `r2` via `root2OfN` (`proofs/completeness/model/AspisHonestNodeMerkleW14.lean:396`) over `HonestWordPacking.folded wV` (`proofs/soundness/verifier-and-pool/refine/AspisHonestWordPacking.lean:16-20`), which wraps `finalIndex leaf slot = (4 * leaf + slot) % 262144` for `leaf >= 65536`. The Rust prover (`crates/aspis-r1-cost-probe/src/prover.rs:578-594`, `folded_leaves`) hashes `word[4u..4u+4]` for `u < 65536` and 128 zero bytes for `65536 <= u < 2^18`. Every opening checked by the verifier is at a leaf `< 65536`, where both agree.

## New definitions and lemmas

- `proofs/completeness/model/AspisHonestFoldedPadded.lean` (commit `9bc863c15ea`): exact fixed definition in `namespace AspisRefine.HonestFoldedPadded` (`foldedPadded`, `foldedPadded_of_lt`, `foldedPadded_of_ge`, `encodeFolded_zero`). Nothing was changed from the fixed text; `encodeFolded_zero` was proved by showing `pairExactEquiv.symm 0 = (0, 0)`, `encodeWide 0 = List.replicate 32 0`, and `encodeFolded (fun _ => 0) = List.replicate 128 0`.
- Bridge lemma: `AspisRefine.HonestFrontCausalW13.vQ_foldedPadded` (`proofs/completeness/model/AspisHonestFrontCausalW13.lean:478`): for any `q : Fin 22 -> Fin 262144` and `w : LiteralTranscript.VWord`, `vQ q (HonestFoldedPadded.foldedPadded w) = vQ q (HonestWordPacking.folded w)` (since `qv q j / 4 < 65536`). This carries `PackedW10.result`, `folded_fibre`, `folded_query`, and `final_leaf_child` over without modifying `AspisHonestWordPacking.lean` or `AspisHonestPackedW10.lean`.
- Prover-agreement lemma: `AspisRefine.NodeMerkleW14.foldedPadded_leafInput_of_ge` (`proofs/completeness/model/AspisHonestNodeMerkleW14.lean:404`, citing `crates/aspis-r1-cost-probe/src/prover.rs:578-594`): for `65536 <= i`, `BinMerkle32Leaf.leafInput 0x72 (encodeFolded (HonestFoldedPadded.foldedPadded w i)) salt = BinMerkle32Leaf.leafInput 0x72 (List.replicate 128 0) salt`.
- Updated 19 modules in `proofs/completeness/model/` from `HonestWordPacking.folded` to `HonestFoldedPadded.foldedPadded`; recompiled 8 unchanged dependants in the closure. No file outside `proofs/completeness/`, `build/proofs/selection/SELECTION-COMPLETENESS-DELTA.tsv`, and `RECORD-G39.md` was modified.

## Premises added, removed, or changed

None. Zero premises were added, removed, or changed on any theorem.

## Before / after statements of the four G32 theorems

1. `AspisRefine.HonestConcreteFullG32.completeness_wallet_full` (`proofs/completeness/model/AspisHonestConcreteFullCompleteG32.lean:141`):
   - Before (`eda951367f2`): `CompletenessWallet D (honestEventsFull ContractMap ContractClone ContractOpt slicer ms) (byteOutputFull slicer) (auditW15 decodeAttempt) refusingW17`
   - After (`9bc863c15ea`): character-identical statement (underlying `honestEventsFull` / `byteOutputFull` now use `HonestFoldedPadded.foldedPadded` for the folded tree and root `r2`).
2. `AspisRefine.HonestConcreteFullG32.wAttemptFull_accepts` (`proofs/completeness/model/AspisHonestConcreteFullCompleteG32.lean:121`):
   - Before (`eda951367f2`): `(eval H (wAttemptFull ContractMap ContractClone ContractOpt slicer ms pub w coins k)).2 = .accepted evs aud inp -> Accepts D H inp`
   - After (`9bc863c15ea`): character-identical statement.
3. `AspisRefine.HonestConcreteFullG32.attemptRefusedFull_iff` (`proofs/completeness/model/AspisHonestConcreteFullCompleteG32.lean:157`):
   - Before (`eda951367f2`, line 188): `let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ (root2OfN AspisRR.RoundKS23.node H (HonestWordPacking.folded (vRule P)) rand.salts) P`
   - After (`9bc863c15ea`, line 188): `let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P`
   - All other binders, premises, and the 11-disjunct biconditional conclusion are character-identical.
4. `AspisRefine.HonestConcreteFullG32.wAttemptFullGen_causal_spec` (`proofs/completeness/model/AspisHonestConcreteFullSpecG32.lean:1262`):
   - Before (`eda951367f2`, line 1293): `let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ (root2OfN AspisRR.RoundKS23.node H (HonestWordPacking.folded (vRule P)) rand.salts) P`
   - After (`9bc863c15ea`, line 1293): `let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P`
   - All other binders, premises, acceptance implication, and 11-disjunct refusal biconditional are character-identical.

## What was reused

Compiled objects outside the 28-module G32 closure were reused via `g39_paths.txt` (own root `OFFLOADS/codex-g39-zero-padding-20261207/objects`, then `OFFLOADS/codex-g38-pinstep-20261207/objects`, then the G38 root stack: `codex-pv-pinrep-default-20261207`, `pv-w32d-pin3-20261206`, `replay-pin3-20261202`, `codex-fee-w16-pin3-20261202`, `codex-g32-completeness-full-pin3-20261203`, Aeneas/Mathlib).

## Per-compile receipts (`lane_run.py` rev 7, 6G/8G, `-M7000`, swap 0, `DISK_FLOOR_GIB=64`)

Full ledger: `OFFLOADS/codex-g39-zero-padding-20261207/LEDGER.tsv` (branch `codex/g39-zero-padding-20261207`, commit `9bc863c15ea`). Green rows:

| module | exit | wall s | peak RSS KiB | swap | source sha256 |
|---|---|---|---|---|---|
| AspisHonestFoldedPadded.lean | 0 | 2.35 | 4474000 | 0 | 24c3afda6086d69bfc8a42d5c3155833b197540f452d7cb78986680890601d23 |
| AspisHonestFrontCausalW13.lean | 0 | 6.66 | 4801632 | 0 | 65fbae2cc94e2f7c1cc36c6aa3fb40bbea55147ef4a636cfc55ec84197d81e69 |
| AspisHonestOpeningCausalW13.lean | 0 | 9.77 | 4940572 | 0 | b7476815f09b9c27e1e0b1d870ff235974c3648e4cb4ce1c04dcd8728c513c3d |
| AspisHonestNodeMerkleW14.lean | 0 | 4.54 | 4808288 | 0 | 75e6df895934b45e7d0c993e2cd8ff3874473b30008edf5c3e0b85df1f97bad7 |
| AspisHonestOpeningCausalW14.lean | 0 | 7.30 | 4927512 | 0 | 35f7068ff9f789c10bba0b55b735113de4c55b54e78795ad843683a961c29fd9 |
| AspisHonestOpeningCausalW15.lean | 0 | 5.53 | 4918412 | 0 | 1d04b240a7fa1fcd1c82f1fc5d2d10bee28900c0f5b4addc6953a8f8dd516ce0 |
| AspisHonestProviderW15.lean | 0 | 4.39 | 4931032 | 0 | df8b9d269aa46ddb5e3425e9a86583ef2369f139530a4de3c241402bccece01f |
| AspisHonestCausalProgsW17.lean | 0 | 6.61 | 4930964 | 0 | abdf0676bd81a9c41b2529fe8a1ece315c160c58121d73de135d0bd42042112e |
| AspisHonestExplicitAcceptW17.lean | 0 | 5.47 | 4947744 | 0 | 0086bb367664eb2d6eb850a3cbae15fc86ebb8d8ab5f265d05a503b9bc6b78bd |
| AspisHonestConcreteAttemptW17.lean | 0 | 7.80 | 5023204 | 0 | 1afe0ae2f1b99d24d718cecc4c3a14d3aa3c86c24207dc8d4e20b101c47119a9 |
| AspisHonestConcreteFullCoreG32.lean | 0 | 4.32 | 5024492 | 0 | 369f3113e6a7ac15d890dd20060b2046c9c21e72a89dc37fcd0fbe40f11e9c50 |
| AspisHonestConcreteSoundW17.lean | 0 | 3.21 | 5022524 | 0 | 9af87d574aa95968cfac04764b35c25de39b3ea920d600b970f8becb86a4cf96 |
| AspisHonestConcretePrefixW17.lean | 0 | 4.46 | 5030184 | 0 | 5fe492d50bc54b49995ea4056ff888b3f73546b2bf6c556269591d652b268bac |
| AspisHonestConcreteProviderW17.lean | 0 | 4.91 | 5039540 | 0 | 16463bae52deaf3190ac78cdbb04e571199b6f1a782800b9c532bca39adf5dae |
| AspisHonestConcreteFullProviderG32.lean | 0 | 12.35 | 5066072 | 0 | 88e556f35b3dfdb9fe29d1a7f7d664d2ce346e0c332c4372cad9048d515ebeea |
| AspisHonestConcreteCausalW17.lean | 0 | 5.06 | 5050680 | 0 | abe4fd41301d06414fa9063877cdaecaf116d81303ff2fe6a891dae796219ee8 |
| AspisHonestConcreteCausalSpecW17.lean | 0 | 2.54 | 5007296 | 0 | 186d1fbf3c0b89becad5e317bff803ff26d4f2d7cd2a03f4177a67fb02843ba7 |
| AspisHonestConcretePhase1W17.lean | 0 | 6.20 | 5026164 | 0 | 4ca17de602f892501faaaaaa77429f46636e7ec5d7d7efe77f81a5926557a81a |
| AspisHonestConcretePhase2aW17.lean | 0 | 18.74 | 5056028 | 0 | b7572b214ebf8c7adf6caacc9aa75e82e08077ed5b99359ae83e56191dfe77e6 |
| AspisHonestConcretePhase2bW17.lean | 0 | 4.86 | 5010580 | 0 | f528b9c0796e510a60d50906928c4f107f5c3be8e9257ed0050b37841a5b0cc0 |
| AspisHonestConcreteReconstructW17.lean | 0 | 4.48 | 5022140 | 0 | e583e08bc53d04a365a7ebd65eebf5b1a27f7fe4bc0f307c896dc8bafa8d263f |
| AspisHonestConcretePhase3PrepW17.lean | 0 | 10.62 | 5065556 | 0 | 2ff1419c8dffce03768a9ac97eec754b449e133f09382c5f3c0984957db07db5 |
| AspisHonestConcretePhase3MidW17.lean | 0 | 4.30 | 5069960 | 0 | c360bf3697630d20fb6fd844cf0c948e03af381b480d12d39092d062733d430c |
| AspisHonestConcretePhase3Pre33W17.lean | 0 | 4.11 | 5042252 | 0 | f797e65fd7b69eda241077893951f427351bae55b5be94ce32bcae5c5a8a4169 |
| AspisHonestConcretePhase3EvalW17.lean | 0 | 5.79 | 5049684 | 0 | d20f1f490e0bb0748db455928cc04690eb78bd306f031ee190144fdc6050e2fe |
| AspisHonestConcretePhase3W17.lean | 0 | 4.62 | 5043208 | 0 | dc23aa53a1c6a2203e9c8710f778cf7637d3f8d456901d1eec3722ed94c1ed78 |
| AspisHonestConcreteFullSpecG32.lean | 0 | 15.53 | 5104504 | 0 | 183f8a57c1e118cb51e72cc993ff95e69c51198ee48fbcf58dfc566743b24efd |
| AspisHonestConcreteFullCompleteG32.lean | 0 | 2.65 | 5659660 | 0 | 2f273b260c74a02da97377d21f6e7fc28d20df66e7d313c3e44ce08d55f0c599 |

## `#print axioms` audit (`OFFLOADS/codex-g39-zero-padding-20261207/AXIOMS.json`)

Audit receipt: `exit=0`, `wall=2.39s`, `peak_rss=5639896 KiB`, `swap=0`, `9/9 pass`, `0 violations`.
- `AspisRefine.HonestFoldedPadded.{foldedPadded_of_lt, foldedPadded_of_ge, encodeFolded_zero}`, `AspisRefine.HonestFrontCausalW13.vQ_foldedPadded`, `AspisRefine.NodeMerkleW14.foldedPadded_leafInput_of_ge`: `[propext, Classical.choice, Quot.sound]`.
- `AspisRefine.HonestConcreteFullG32.{completeness_wallet_full, attemptRefusedFull_iff, wAttemptFull_accepts, wAttemptFullGen_causal_spec}`: `[propext, Classical.choice, Quot.sound, AspisX1.core.array.Array.map, AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone, AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq]`. No `sorryAx`.

## Sealed objects

Root: `OFFLOADS/codex-g39-zero-padding-20261207/objects` (28 `.olean` files, read-only, `SHA256SUMS` inside the root):
- `AspisHonestFoldedPadded.olean`: `c718c2355503f2b738c6f9372da912a647c1d83c530108f2897c4cfa7b9db6a0`
- `AspisHonestConcreteFullSpecG32.olean`: `413637709fe5870998f4b6469d2521a6167fd59ef17154ac611ac76ccd73ffa9`
- `AspisHonestConcreteFullCompleteG32.olean`: `1b1df874b9ec7adeb6e6ce0f8ac3ed8ce810cd014c7e7770f296264a1f1ae709`
(Full 28-file table in `OFFLOADS/codex-g39-zero-padding-20261207/objects/SHA256SUMS`.)

## Correction (lead, 7 December 2026)

RECORD-G38 said that G32 and G36 were not recompiled because no module of their import closures was among the
pin step's affected modules. That holds for the list of directly affected modules, not for the closure: 20 modules of
the G32 and G33-G36 chain (and 4 of the refusal transport) reach ProverAspis.Funs through QuickRealSatisfier, with two
edges through AspisCompleteV2GuardExtra. The focused G38 and G39 builds therefore compiled those modules against a
set in which some imports came from roots built on the old emission. They are focused results only. The release
replay compiles every module whose closure contains a changed module, so these are rebuilt there on one version.
