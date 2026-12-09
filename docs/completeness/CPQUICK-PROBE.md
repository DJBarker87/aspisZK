SEALED (890 of 890 ok, 0 failed, 0 blocked) | env QUICK_SINGLE_ENVIRONMENT_OK (0 missing, 0 stale, 749 seven+dependents from own root) | axioms 10 of 10 (0 sorryAx/ofReduceBool/trustCompiler, 51 non-standard translated Rust/host names) | plan SKIP 890/890 | build-order DEP_NEWER_THAN_DEPENDENT=6 | sealed 890 objects
TARGET: module set = archive tree e1912564bb6 (the seven shared soundness modules at their published versions) plus the edits of branch codex/cp-quickfix-20261208; prover translation = QUICK; ProverAspis/Funs.lean sha256 3faf85e66b9e151edba0967aea2b6b3afe1cfb3b711765b4832b986d3543703e; object check: ProverAspis/Funs.olean sha256 prefix 925e5f71eccb5bd1; the claims are about the 32-bit page build.

# CPQUICK-PROBE: Completeness Chain against QUICK Prover Translation

## 1. Compiled Set and Source Verification
- Compiled 890 of 890 modules (completeness model, 124 link modules, `CpAlignFinalAdopted`) on `BUILD_USER@BUILD_HOST` (`OFFLOADS/codex-pv-cpquick-20261208`, `lane_run.py` rev 7, `6G`/`8G`, swap 0, `-M7000`); `RESULTS.tsv`: 890 ok, 0 failed, 0 blocked.
- Host `src` copies of `CpAlignFinalComposed.lean` (`ebc090aadaf0a14bc93a8b52dd90d5a7094c6e5ee6605c4d8b671504ee82e855`) and `CpAlignFinalAdopted.lean` (`5c39a3decdec3b0bca8d2e472211673584b147f6bf8d75f5c155ccf3fc8ddedd`) are byte-identical to the worktree files.

## 2. Statement Changes (from earlier job)
- `proofs/completeness/real-prover-link/CpLinkSafety.lean`: `prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` replaced by `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` in `prove_for_publication_ok_implies_self_verified` and `prove_for_publication_liveness_of_pack_verify`.
- `proofs/completeness/real-prover-link/CpAlignFinalComposed.lean` and `CpAlignFinalAdopted.lean`: `HostCoreAttemptAgree` became `HostDigestAttemptAgree` (using `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` on both sides), a premise of the four `prove_for_publication_freshWallet_*` theorems only; `emitted_*` and `emitted_freshWallet_unconditional_outcome_*` statements unchanged; three doc comments in `CpAlignFinalComposed.lean` updated.

## 3. Environment, Order, Plan, and Axioms
- Environment (`tools/cpport/cpquick_env_check.py`, `docs/completeness/CPQUICK-ENV-CHECK.txt`, target `CpAlignFinalAdopted`): `QUICK_SINGLE_ENVIRONMENT_OK`; closure 7,756, loaded 7,756, missing 0, stale cross-root edges 0; roots: own 884, `codex-pv-pinrep-quick-20261207` 1,958 (`ProverAspis.*` 4/4, `Funs.olean` prefix `925e5f71eccb5bd1`), `pv-w32d-pin3-20261206` 3, `replay-pin3-20261202` 4,911; seven shared modules and their 749 dependents all from own root.
- Build order (`tools/cpport/cpquick_build_order_check.py`, `docs/completeness/CPQUICK-BUILD-ORDER.txt`): `OWN_OBJECTS=890`, `DEP_NEWER_THAN_DEPENDENT=6` (`AspisHonestSpend` at 14:38:28 is newer than its 6 dependents `AspisHonestHashChain`, `AspisHonestMembershipTrace`, `AspisHonestAppendTrace`, `AspisHonestPublic`, `AspisHonestSpendFeeW16`, `AspisHonestSpendG` at 13:23:15–13:27:22); `DIGEST_OVER_OBJECT_HASHES=48b98badfe193f227fbd83c4d4434bb775150c6e7c07a2be4d6784f0546ac695`.
- Plan (`lane_run.py plan`, `docs/completeness/CPQUICK-PLAN.txt`): `SKIP 890` of 890 (every receipt matches the current source-closure hash).
- Known limit: the runner's ledgers record source-closure hashes, not the bytes of dependency objects, so this is an ordering and provenance check and not a byte-level proof.
- Axioms (`lane_run.py audit`, `docs/completeness/CPQUICK-AXIOMS.json`, peak RSS 6,346,576 KiB): all 10 declarations (`emitted_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}` and `_adopted`, `prove_for_publication_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}` and `_adopted`, `emitted_freshWallet_unconditional_outcome_{transfer,withdrawal}`) depend on `propext`, `Classical.choice`, `Quot.sound` plus 51 non-standard names (all translated Rust std/alloc/core/zeroize, `AspisX1`, or host/platform functions); 0 `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` (`ok=False` only due to the 51 non-standard names).

## 4. Seal
- `OFFLOADS/codex-pv-cpquick-20261208/objects` sealed via `lane_run.py seal` (890 objects).
- Sorted sha256 manifest: `docs/completeness/CPQUICK-SHA256SUMS.txt` (890 objects; file sha256 `6a3cb7e7fa334d7b9b12453339ceb64ba3a48bbd40db981fab33525be5ae3819`).

## 5. Hypothesis Comparison Summary (`docs/completeness/CPQUICK-HYPOTHESES.tsv`, 78 binders)
- Adopted rows (18) and allocation conditions (6) match `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md` textually.
- Brief-named / data / model binders (19): 4 named (`hpay`, `hcompile`, `hwallet`, `hEnv`), 14 data/variable binders, 1 model condition (`htg`).
- Near matches (3): 1 adopted row in a different namespace (`hRevSpec`), 1 related to A7-2 (`contents_exact`), 2 former rows discharged in the privacy theorem (`intoIter`, `htry_arr`).
- Other / not in privacy list (31): verifier-side, X1-emission, and library rows with no row id in the privacy list.
- `prove_for_publication_*` forms add `HostDigestAttemptAgree` (digest idealisation).
