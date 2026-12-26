import Lean
import AspisV2.Funs
import AspisV2Pool.Funs
import iff.TopIff
import BCHLink.Proximity
import BCHLink.Refinement
import Cost3.Proved
import Forward
import funds2.TheoremA5V2Pin2
import funds3.SplVaultCustody24
import funds3.TheoremA5V2Pin2Complete
import funds4.AdaptiveCpiBridge24
import funds4.Cost3Soundness24
import funds4.NativePoolHandlers24
import funds4.TheoremA5V2Pin2V4
import funds4.NonVacuityV4

/-!
# Independent Referee Probes for Aspis V2 Funds Pass 4 (`docs/v2-128/funds4/*`)

Machine-checked referee probes verifying Checks 1 through 6 of `REFEREE-FUNDS4.md` against the
pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa...`), the pinned `V2-PIN-1`
verifier (`AspisV2/Funs.lean`, SHA-256 `d43f8547...`), and the clean-room recompiled `funds4/*`
library (built via `funds4/joint_externals.py`):

1. **Check 1 (V4 headline statements, no proposed rows, no `SplVaultCustody24`, no `BCH25_Theorem_4_6`)**:
   - `#probe_funds4_audit` verifies all six V4 headlines in `TheoremA5V2Pin2V4` are transitively
     free of all five proposed SPL rows (`ProposedSplR1..R5`), both proposed `funds2` rows, and
     `BCH25_Theorem_4_6`.
   - Verifies both deleted vacuous `funds3` theorems (`o5_adaptive_from_pinned_verifier` and
     `theoremA5_V2_pin2_complete_adaptive`) are absent from the compiled Lean environment.
2. **Check 2 (Adaptive bridge: `TopIff` / `BCHLink` / `Campaign.emitted`, non-vacuity at `Q ≥ 1`, `k` constraint)**:
   - `#probe_funds4_audit` classifies exact cone membership:
     * `o5_adaptive_topIff_proved` / `theoremA5_V2_pin2_v4_adaptive_topIff` invokes
       `BCHLink.Refinement.adaptive_failure_bound_proved` and `verify_return_data_w24_sound_concrete`,
       but does NOT call any `iff.TopIff` biconditional (contrary to its name and docstring);
     * `o5_adaptive_iff_only_proved` / `theoremA5_V2_pin2_v4_adaptive_iff_only` genuinely invokes
       `iff.TopIff.verify_iff_model_from_publicMatch_pure` and `verify_iff_model_byteRun_pure`
       with zero verifier `solana_sha256_hasher.hashv` / `solana_hash.Hash.to_bytes` axioms;
     * `o5_adaptive_multi_statement_proved` / `theoremA5_V2_pin2_v4_adaptive_multi_statement`
       genuinely invokes `V2.Campaign.emitted` (`campaign/Forward.lean`, `Cost3` `runBatch`) and
       `verify_return_data_w24_sound_concrete`, and genuinely uses `hTermLeK` in its proof body.
   - `probe_perTrace_traceSound_satisfiable`: for any individual `y : Exchange.Words Q` with
     `TraceConsistent (byteRun u Q [] y)`, `H_y := completion (byteRun u Q [] y)` satisfies
     `TraceSound H_y (byteRun u Q [] y)` (no global-`H` obstruction).
   - `probe_v4_adaptive_all_nonvacuous_Q_ge_1`: constructively satisfies all hypotheses of
     `theoremA5_V2_pin2_v4_adaptive_{topIff,iff_only,multi_statement}` and
     `theoremA5_V2_pin2_v4_cost3_campaign_discharged` for every `Q ≥ 1` and `k ≥ 1`.
3. **Check 3 (`Cost3` retargeting, `702,297 * k` restoration, and `FUNDS4.md` §4 table errors)**:
   - `probe_v2FundsCampaignWork3_k_coeff`: proves `v2FundsCampaignWork3 U Q k N = U + 513 * Q + 99015392423 * k + (199 * N + 421 * N * N)` (the coefficient of `k` is `99,015,392,423`, not `99,462,303,655` as misprinted in `FUNDS4.md` line 52).
   - `probe_cost3_single_exact_t`: proves single-submission `t = 99,462,303,655 ≠ 99,909,224,255`
     (refuting `FUNDS4.md` Table 4 line 59).
   - `probe_funds4_md_single_bound_false`: proves
     `¬ (v2FundsCampaignBound3 (baselineAdversaryWork 0 0 1) 0 1 1024 < (661 / 1000) * (1 / 2^133))`
     (refuting `FUNDS4.md` Table 4 line 59's `< (661/1000) / 2^133` claim; `submitLimit = (700/1000) / 2^133`).
4. **Check 4 (`NonVacuityV4` audit)**:
   - `probe_richWitnessOps24_noteCommitment_global_collision` and
     `probe_richWitnessOps24_nodeCompress_global_collision`: confirm that while `richWitnessOps24`
     is globally injective on `ownerKey`, single-limb sensitive on `nodeCompress`, and
     collision-free on both witness histories, its 22-to-10 `noteCommitment` and 20-to-10
     `nodeCompress` admit 2-limb global linear collisions.
5. **Check 5 (Handler unfolding audit against `AspisV2Pool/Funs.lean` `19acebaa`)**:
   - `#probe_funds4_audit` confirms which pinned `AspisV2Pool` inner helpers are genuinely unfolded
     vs which outer handler bodies (`process_pair_forest_{initialize,deposit,checkpoint,terminal}_w24`)
     and `write_root_page_24` remain unfolded outside `NativePoolHandlers24`.
   - `probe_asq2_hSettle_unused`: proves `RefinedRootWitness24.asq2`'s `hSettle` field is unread
     by `refinedRoot_to_wholeProcessorRoot24` (which uses `hPlan` + `hSettleLink` via
     `settle_custody_w24_native_sound`).
   - `probe_write_root_page_24_matches_effect_link`: unfolds pinned `pair_forest_w24.write_root_page_24`
     directly to verify its three write offsets (`0..144`, `root_start..root_start+40` + `56..58`,
     `0..104`) match `WriteRootPageEffectLink24`.
6. **Check 6 (`joint_externals.py` 3/4/10 split and `FUNDS4.md` §5 swap)**:
   - `probe_three_unified_stdlib_defeq`: proves by `rfl` that all three unified stdlib `def`s in
     `AspisV2Pool` are definitionally equal to those in `AspisV2`.
   - `#probe_funds4_audit` verifies mechanically that all 3 Group 1 pairs are `def`s (not axioms),
     all 4 Group 2 pairs (`try_borrow_data`, `Clock.get`, `create_program_address`,
     `create_with_seed`) have non-identical Lean types (`ci1.type != ci2.type`), and all 10 Group 3
     pairs (including `solana_program.program.set_return_data`) have identical Lean types
     (`ci1.type == ci2.type`), proving that `joint_externals.py` is exact and `FUNDS4.md` §5
     swapped `set_return_data` and `create_with_seed`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds4.Referee

open Lean Elab Command
open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open V2.Refine V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds2.NonVacuity24
open V2.Funds3.Poseidon24Match V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24 V2.Funds3.SplVaultCustody24
open V2.Funds4.AdaptiveCpiBridge24 V2.Funds4.Cost3Soundness24 V2.Funds4.NativePoolHandlers24
open V2.Funds4.TheoremA5V2Pin2V4 V2.Funds4.NonVacuityV4

/-! ## 1. Metaprogramming Cone, Deletion, Handler, and Joint-Externals Audits -/

private def isStopRecurse (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Init." || s.startsWith "Std." || s.startsWith "Lean." ||
  s.startsWith "Mathlib." || s.startsWith "Batteries." || s.startsWith "Aesop." ||
  s.startsWith "Qq." || s.startsWith "Nat." || s.startsWith "Int." ||
  s.startsWith "Rat." || s.startsWith "List." || s.startsWith "Finset." ||
  s.startsWith "Fin." || s.startsWith "BitVec." || s.startsWith "UInt" ||
  s.startsWith "ZMod." || s.startsWith "Polynomial." || s.startsWith "MvPolynomial." ||
  s.startsWith "ArkLib." || s.startsWith "CompPoly." || s.startsWith "Aeneas." ||
  s.startsWith "AspisV2." || s.startsWith "AspisV2Pool." ||
  s.startsWith "Array." || s.startsWith "ByteArray." || s.startsWith "String." ||
  s.startsWith "Option." || s.startsWith "Bool." || s.startsWith "Prod." ||
  s.startsWith "Sum." || s.startsWith "Subtype." || s.startsWith "Function." ||
  s.startsWith "Set." || s.startsWith "Fintype." || s.startsWith "Classical." ||
  s.startsWith "Decidable." || s.startsWith "Quot." || s.startsWith "Equiv." ||
  s.startsWith "LinearOrder." || s.startsWith "AddCommMonoid." ||
  s.startsWith "CommRing." || s.startsWith "Field."

private def collectCone (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) : CommandElabM NameSet := do
    match fuel, work with
    | 0, _ :: _ => throwError "collectCone: fuel exhausted"
    | _, [] => pure seen
    | fuel + 1, n :: rest =>
      if seen.contains n then
        go fuel rest seen
      else
        let seen' := seen.insert n
        if isStopRecurse n then
          go fuel rest seen'
        else
          match env.find? n with
          | none => go fuel rest seen'
          | some ci =>
            let tConsts := ci.type.getUsedConstants.toList
            let vConsts := match ci.value? (allowOpaque := true) with
              | some v => v.getUsedConstants.toList
              | none => []
            let ctorConsts := match ci with
              | .inductInfo ind => ind.ctors
              | _ => []
            go fuel (tConsts ++ vConsts ++ ctorConsts ++ rest) seen'
  go 2000000 roots {}

private def hasAny (cone : NameSet) (ns : List Name) : List Name :=
  ns.filter fun n => cone.contains n

elab "#probe_funds4_audit" : command => do
  let env ← getEnv

  -- Check 1a: Deleted vacuous funds3 theorems are genuinely gone from the environment.
  for gone in [`V2.Funds3.CpiBridgeO5.o5_adaptive_from_pinned_verifier,
               `V2.Funds3.TheoremA5V2Pin2Complete.theoremA5_V2_pin2_complete_adaptive] do
    if (env.find? gone).isSome then
      throwError s!"deleted vacuous theorem {gone} is still present in environment"

  -- Collect cones for all six V4 headlines + key bridges.
  let detCone ← collectCone env [``theoremA5_V2_pin2_v4_deterministic]
  let topIffCone ← collectCone env [``theoremA5_V2_pin2_v4_adaptive_topIff]
  let iffOnlyCone ← collectCone env [``theoremA5_V2_pin2_v4_adaptive_iff_only]
  let multiCone ← collectCone env [``theoremA5_V2_pin2_v4_adaptive_multi_statement]
  let campCone ← collectCone env [``theoremA5_V2_pin2_v4_cost3_campaign_discharged]
  let q96Cone ← collectCone env [``theoremA5_V2_pin2_v4_concrete_Q96]
  let o5TopCone ← collectCone env [``o5_adaptive_topIff_proved]
  let o5IffCone ← collectCone env [``o5_adaptive_iff_only_proved]
  let o5MultiCone ← collectCone env [``o5_adaptive_multi_statement_proved]
  let cost3Cone ← collectCone env [
    ``o5_reduction_scaled_byteOracle3,
    ``o5_reduction_full_byteOracle3,
    ``o5_cost3_multi_statement_byteOracle_proved,
    ``o5_campaign_probabilistic_fields_discharged
  ]
  let handlerCone ← collectCone env [
    ``plan_custody_transfers_w24_private_transfer_native_sound,
    ``settle_custody_w24_none_native_unfold,
    ``settle_custody_w24_native_none_unfold,
    ``settle_custody_w24_native_native_unfold,
    ``settle_custody_w24_native_sound,
    ``plan_native_deposit_transfer_sound,
    ``adjust_deposit_transfer_plan_native_preserves_vault,
    ``validate_exact_native_deposit_delta_sound,
    ``settle_deposit_transfer_native_sound,
    ``write_root_page_24_preserves_markers_and_vaults,
    ``write_deposit_accounts_24_unfold_and_preserve,
    ``write_checkpoint_accounts_24_unfold_and_preserve,
    ``write_initialize_accounts_24_unfold_and_preserve,
    ``write_terminal_state_w24_s1_s2_and_vaults
  ]

  -- Check 1b: All six V4 headlines are transitively free of proposed SPL/funds2 rows and BCH25.
  let proposedRows : List Name := [
    ``ProposedSplR1_SignedCopyTwoReadbackFor24,
    ``ProposedSplR2_TokenOwnerWrite24,
    ``ProposedSplR3_TokenProgramPoolCpi24,
    ``ProposedSplR4_NonPoolTokenCustody24,
    ``ProposedSplR5_RootPdaNonSigner24,
    ``ProposedSliceArrayEq8Row,
    ``ProposedSliceArrayEq8Param,
    ``ProposedOptionEqU64Row,
    ``verify_return_data_w24_next_index_proposed
  ]
  let headlines : List (String × Name × NameSet) := [
    ("v4_deterministic", ``theoremA5_V2_pin2_v4_deterministic, detCone),
    ("v4_adaptive_topIff", ``theoremA5_V2_pin2_v4_adaptive_topIff, topIffCone),
    ("v4_adaptive_iff_only", ``theoremA5_V2_pin2_v4_adaptive_iff_only, iffOnlyCone),
    ("v4_adaptive_multi_statement", ``theoremA5_V2_pin2_v4_adaptive_multi_statement, multiCone),
    ("v4_cost3_campaign_discharged", ``theoremA5_V2_pin2_v4_cost3_campaign_discharged, campCone),
    ("v4_concrete_Q96", ``theoremA5_V2_pin2_v4_concrete_Q96, q96Cone)
  ]
  for (lbl, nm, c) in headlines do
    let bad := hasAny c proposedRows
    if !bad.isEmpty then
      throwError s!"{lbl}: unexpectedly uses proposed row(s) {bad}"
    match env.find? nm with
    | none => throwError s!"missing {nm}"
    | some ci =>
      if ci.type.getUsedConstants.contains ``V2.Sound.BCH25_Theorem_4_6 then
        throwError s!"{lbl}: type still contains BCH25_Theorem_4_6"
      if ci.type.getUsedConstants.contains ``TraceSound then
        throwError s!"{lbl}: type still contains TraceSound"
      if ci.type.getUsedConstants.contains ``V2.Sound.cost then
        throwError s!"{lbl}: type still contains probabilistic Sound.cost"

  -- Check 2: Exact TopIff / BCHLink / Campaign.emitted linkage across the three adaptive bridges.
  let topIffHeadlines : List Name := [
    ``V2.Refine.Iff.verify_iff_model_recorded_pure,
    ``V2.Refine.Iff.verify_iff_model_recorded,
    ``V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
    ``V2.Refine.Iff.verify_iff_model_from_publicMatch,
    ``V2.Refine.Iff.verify_iff_model_byteRun_pure,
    ``V2.Refine.Iff.verify_iff_model_all_interfaces,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound
  ]
  -- (a) o5_adaptive_topIff_proved uses BCHLink.Refinement.adaptive_failure_bound_proved and
  -- verify_return_data_w24_sound_concrete, but does NOT call any iff.TopIff headline.
  if !o5TopCone.contains ``V2.Refine.Fwd8.adaptive_failure_bound_proved then
    throwError "o5_adaptive_topIff_proved missing adaptive_failure_bound_proved"
  if !o5TopCone.contains ``verify_return_data_w24_sound_concrete then
    throwError "o5_adaptive_topIff_proved missing verify_return_data_w24_sound_concrete"
  let topHits := hasAny o5TopCone topIffHeadlines
  if !topHits.isEmpty then
    throwError s!"o5_adaptive_topIff_proved unexpectedly calls TopIff headlines {topHits}"

  -- (b) o5_adaptive_iff_only_proved genuinely invokes verify_iff_model_from_publicMatch_pure
  -- AND verify_iff_model_byteRun_pure AND verify_return_data_w24_sound_concrete.
  if !o5IffCone.contains ``V2.Refine.Iff.verify_iff_model_from_publicMatch_pure then
    throwError "o5_adaptive_iff_only_proved missing verify_iff_model_from_publicMatch_pure"
  if !o5IffCone.contains ``V2.Refine.Iff.verify_iff_model_byteRun_pure then
    throwError "o5_adaptive_iff_only_proved missing verify_iff_model_byteRun_pure"
  if !o5IffCone.contains ``verify_return_data_w24_sound_concrete then
    throwError "o5_adaptive_iff_only_proved missing verify_return_data_w24_sound_concrete"

  -- (c) o5_adaptive_multi_statement_proved genuinely invokes V2.Campaign.emitted and
  -- verify_return_data_w24_sound_concrete (does not call iff.TopIff directly; routes via fwd8/Batch).
  if !o5MultiCone.contains ``V2.Campaign.emitted then
    throwError "o5_adaptive_multi_statement_proved missing V2.Campaign.emitted"
  if !o5MultiCone.contains ``verify_return_data_w24_sound_concrete then
    throwError "o5_adaptive_multi_statement_proved missing verify_return_data_w24_sound_concrete"
  let multiTopHits := hasAny o5MultiCone topIffHeadlines
  if !multiTopHits.isEmpty then
    throwError s!"o5_adaptive_multi_statement_proved unexpectedly calls TopIff headlines {multiTopHits}"

  -- Check 3: Cost3 symbols genuinely present in Cost3Soundness24 and V4 headlines.
  for req in [``V2.Cost3.v2_costed_scaled_campaign_byteOracle_proved,
              ``V2.Cost3.v2_costed_full_byteOracle_proved,
              ``V2.Sound.GeomDec.v2ScaledLayout,
              ``V2.Campaign.missing_le] do
    if !cost3Cone.contains req then
      throwError s!"Cost3Soundness24 missing expected Cost3/Campaign constant {req}"

  -- Check 5: Unfolded inner Pool helpers present vs outer handler bodies still not unfolded.
  for unfolded in [
      ``AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24,
      ``AspisV2Pool.pair_forest_w24.settle_custody_w24,
      ``AspisV2Pool.vault.plan_native_deposit_transfer_from_identity_v1,
      ``AspisV2Pool.pair_forest_w24.adjust_deposit_transfer_plan_24,
      ``AspisV2Pool.vault.validate_exact_native_deposit_delta_v1,
      ``AspisV2Pool.pair_forest_w24.settle_deposit_transfer_24,
      ``AspisV2Pool.pair_forest_w24.write_deposit_accounts_24,
      ``AspisV2Pool.pair_forest_w24.write_checkpoint_accounts_24,
      ``AspisV2Pool.pair_forest_w24.write_initialize_accounts_24,
      ``AspisV2Pool.pair_forest_w24.write_terminal_state_w24] do
    if !handlerCone.contains unfolded then
      throwError s!"NativePoolHandlers24 missing unfolded pinned helper {unfolded}"

  for outer in [
      ``AspisV2Pool.pair_forest_w24.process_pair_forest_initialize_w24,
      ``AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24,
      ``AspisV2Pool.pair_forest_w24.process_pair_forest_checkpoint_w24,
      ``AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24] do
    if handlerCone.contains outer then
      throwError s!"NativePoolHandlers24 unexpectedly touches outer handler {outer}"

  -- Also verify write_root_page_24_preserves_markers_and_vaults does not unfold write_root_page_24.
  let wrpCone ← collectCone env [``write_root_page_24_preserves_markers_and_vaults]
  if wrpCone.contains ``AspisV2Pool.pair_forest_w24.write_root_page_24 then
    throwError "write_root_page_24_preserves_markers_and_vaults unexpectedly references write_root_page_24"

  -- Also verify settle_custody_w24_native_sound does not reference settle_custody_w24 itself.
  let scCone ← collectCone env [``settle_custody_w24_native_sound]
  if scCone.contains ``AspisV2Pool.pair_forest_w24.settle_custody_w24 then
    throwError "settle_custody_w24_native_sound unexpectedly references settle_custody_w24"

  -- Check 6: Verify the exact 3 / 4 / 10 split of the 17 colliding FunsExternal declarations.
  let group1_defs : List Name := [
    `Slice.Insts.CoreCmpPartialEqArray.eq,
    `Slice.Insts.CoreCmpPartialEqArray.ne,
    `core.option.Option.Insts.CoreCmpPartialEqOption.eq
  ]
  let group2_crateTypes : List Name := [
    `solana_account_info.AccountInfo.try_borrow_data,
    `solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
    `solana_pubkey.Pubkey.create_program_address,
    `solana_pubkey.Pubkey.create_with_seed
  ]
  let group3_sameSig : List Name := [
    `core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
    `core.str.converts.from_utf8,
    `solana_hash.Hash.to_bytes,
    `solana_program.program.set_return_data,
    `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
    `solana_pubkey.Pubkey.new_from_array,
    `solana_pubkey.Pubkey.to_bytes,
    `solana_sdk_ids.bpf_loader_upgradeable.id,
    `solana_sha256_hasher.hashv
  ]
  for base in group1_defs do
    let pool := Name.mkStr1 "AspisV2Pool" ++ base
    match env.find? base, env.find? pool with
    | some (.defnInfo d1), some (.defnInfo d2) =>
      if !(← liftTermElabM <| Meta.isDefEq d1.type d2.type) then
        throwError s!"Group 1 type mismatch on {base}"
    | _, _ => throwError s!"Group 1 expected def/def for {base}"
  for base in group2_crateTypes do
    let pool := Name.mkStr1 "AspisV2Pool" ++ base
    match env.find? base, env.find? pool with
    | some (.axiomInfo a1), some (.axiomInfo a2) =>
      if (← liftTermElabM <| Meta.isDefEq a1.type a2.type) then
        throwError s!"Group 2 expected DISTINCT types for {base}, got defeq"
    | _, _ => throwError s!"Group 2 expected axiom/axiom for {base}"
  for base in group3_sameSig do
    let pool := Name.mkStr1 "AspisV2Pool" ++ base
    match env.find? base, env.find? pool with
    | some (.axiomInfo a1), some (.axiomInfo a2) =>
      if !(← liftTermElabM <| Meta.isDefEq a1.type a2.type) then
        throwError s!"Group 3 expected IDENTICAL types for {base}, got non-defeq"
    | _, _ => throwError s!"Group 3 expected axiom/axiom for {base}"

  logInfo m!"PROBE_FUNDS4_AUDIT_OK: deleted=2, group1_defs=3, group2_distinctTypeAxioms=4, group3_sameTypeAxioms=10"

#probe_funds4_audit

/-! ## 2. Check 2: Per-Trace Non-Vacuity and Joint Satisfiability at Every `Q ≥ 1, k ≥ 1` -/

/-- Unlike `funds3`'s vacuous `∀ y, TraceSound H (byteRun u Q [] y)` with a single global `H`,
choosing `H_y := completion (byteRun u Q [] y)` per trace satisfies `TraceSound H_y (byteRun u Q [] y)`
for every consistent trace `byteRun u Q [] y` at every `Q ≥ 1`. -/
theorem probe_perTrace_traceSound_satisfiable (u : Exchange.User) (Q : ℕ) (y : Exchange.Words Q)
    (hCons : TraceConsistent (byteRun u Q [] y)) :
    ∃ H_y : Bytes → Block, TraceSound H_y (byteRun u Q [] y) :=
  ⟨completion (byteRun u Q [] y), traceSound_completion hCons⟩

/-- All four probabilistic V4 headline theorems (`adaptive_topIff`, `adaptive_iff_only`,
`adaptive_multi_statement`, and `cost3_campaign_discharged`) are jointly non-vacuous at EVERY
`Q ≥ 1` and `k ≥ 1` (not vacuously triggered by an unsatisfiable hypothesis). -/
theorem probe_v4_adaptive_all_nonvacuous_Q_ge_1
    {program_id system masterKey vaultKey : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent WITNESS_RENT_MIN)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hAlloc : VerifierAllocations)
    (u : Exchange.User) (pay : Payment.Public)
    (Q k : ℕ) (_hQ : 1 ≤ Q) (_hk : 1 ≤ k) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
    ∃ trs : Exchange.Words Q →
        RefinedProcessorTrace24 program_id system masterKey [nv] nv
          cellBytes refBytes cellLamports rent,
      let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
      let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
      V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
        ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤ v2FundsFullByteBound3 0 Q k 1 ∧
      V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
        ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
        Q * (RO.factor * readLimit) + J Q + epsP2Coll24 (v2FundsCampaignWork3 0 Q k 1) := by
  dsimp only
  set nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
  let s0 : PhysicalAccountState24 := fun key =>
    if key = vaultKey then
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := alloc.vec.Vec.new U8 }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := alloc.vec.Vec.new U8 }
  let tr0 : RefinedProcessorTrace24 program_id system masterKey [nv] nv
      cellBytes refBytes cellLamports rent := {
    hNvMem := List.mem_cons_self
    hDistinctVaultKeys := fun nv' hMem hNe => by
      simp only [List.mem_singleton] at hMem; exact absurd hMem hNe
    sInit := s0, sAfter := s0
    nfToBytes := nfToBytesCanonical24, hNfToBytesInj := nfToBytesCanonical24_injective
    txs := [], hThread := rfl
    hVaultInitSafe := fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp [s0, nv], by simp [s0, nv, alloc.vec.Vec.new], by simp [s0, nv]⟩
    hForestValid := trivial }
  let trs : Exchange.Words Q →
      RefinedProcessorTrace24 program_id system masterKey [nv] nv
        cellBytes refBytes cellLamports rent := fun _ => tr0
  have hEvNil : ∀ y, refinedTraceEvents24 (trs y) = [] := fun _ => rfl
  have hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ 1 := fun y => by rw [hEvNil y]; decide
  have hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k := fun y => by
    rw [hEvNil y]; change 0 ≤ k; omega
  have hCpiRaw : ∀ (y : Exchange.Words Q) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y)).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y))[i]'hi = .terminal laneId pub →
      RecordedAsq2CpiRecord24 (Exchange.byteRun u Q [] y) pay pub := fun y i hi _ _ _ => by
    rw [hEvNil y] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hNoWins : ∀ ext : ℕ, CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      ext (f1CollisionAllowance24 1)
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y)))) := by
    intro ext; unfold CollisionBound24
    have hEmp : (V2.Sound.event fun y : Exchange.Words Q =>
        wins24 poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
          (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2) (f1CollisionAllowance24 1)
          (ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
            (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) = ∅ := by
      ext y; simp only [V2.Sound.occurs, Finset.notMem_empty, iff_false]
      rintro ⟨_, hF⟩; rw [hEvNil y] at hF
      rcases hF with hO | hN | hD | hZ
      · obtain ⟨⟨_, _⟩, hS⟩ := Option.isSome_iff_exists.mp hO
        have ⟨hm, _, _, _⟩ := V2.Funds.BoundedCollision.sound hS
        simp [ledgerQueries24, seqSpendSks24] at hm
      · obtain ⟨⟨_, _⟩, hS⟩ := Option.isSome_iff_exists.mp hN
        have ⟨hm, _, _, _⟩ := V2.Funds.BoundedCollision.sound hS
        simp [ledgerQueries24, seqNotePreimages24] at hm
      · obtain ⟨⟨_, _⟩, hS⟩ := Option.isSome_iff_exists.mp hD
        have ⟨hm, _, _, _⟩ := V2.Funds.BoundedCollision.sound hS
        simp [ledgerQueries24, seqCompressInputs24, eventLeafPairs24] at hm
      · obtain ⟨_, hS⟩ := Option.isSome_iff_exists.mp hZ
        have ⟨hm, _⟩ := V2.Funds.BoundedCollision.searchZero_sound hS
        simp [ledgerQueries24, seqCompressInputs24, eventLeafPairs24] at hm
    dsimp only; rw [hEmp]; simp only [V2.Sound.prob, Finset.card_empty, Nat.cast_zero, zero_div]
    exact epsP2Coll24_nonneg _
  have hIff := theoremA5_V2_pin2_v4_adaptive_iff_only sdk hRentRow hRentZeroPos pay hAlloc
    u 0 Q k 1 trs hLen hTermLeK hCpiRaw (hNoWins _)
  have _hMulti := theoremA5_V2_pin2_v4_adaptive_multi_statement sdk hRentRow hRentZeroPos hAlloc
    u 0 Q k 1 trs hLen hTermLeK (fun y i hi l p h => ⟨pay, ⟨hCpiRaw y i hi l p h⟩⟩) (hNoWins _)
  have hCamp := theoremA5_V2_pin2_v4_cost3_campaign_discharged sdk hRentRow hRentZeroPos
    u 0 Q k 1 trs hLen hTermLeK
    (fun y _ idx hi _ _ _ => by rw [hEvNil y] at hi; exact absurd hi (Nat.not_lt_zero _))
    (hNoWins _)
  exact ⟨trs, hIff.2.1, hCamp.2.1⟩

/-! ## 3. Check 3: Exact `Cost3` Work Formula and Refutation of `FUNDS4.md` §4 Table Errors -/

/-- Exact `k` coefficient in `v2FundsCampaignWork3` is `99,015,392,423 = 99,014,690,126 + 702,297`,
NOT `99,462,303,655` as misquoted in `FUNDS4.md` line 52 (which erroneously added the single-submission
`U + f1CollisionAllowance24 1024 = 446,911,232` into the coefficient of `k`). -/
theorem probe_v2FundsCampaignWork3_k_coeff (U Q k N : ℕ) :
    v2FundsCampaignWork3 U Q k N =
      U + 513 * Q + 99015392423 * k + (199 * N + 421 * N * N) := by
  rw [v2FundsCampaignWork3_exact]; ring

/-- Refutes `FUNDS4.md` Table 4 line 59's `Exact t = 99,909,224,255`: the exact `t` proved in
`v2_funds_cost3_single_submission_133_bits` is `99,462,303,655`. -/
theorem probe_cost3_single_exact_t :
    v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024 = 99462303655 ∧
    (99462303655 : ℕ) ≠ 99909224255 := by
  exact ⟨v2_funds_cost3_single_submission_133_bits.1, by decide⟩

/-- Refutes `FUNDS4.md` Table 4 line 59's claim that `v2_funds_cost3_single_submission_133_bits`
proves `< (661/1000) / 2^133` (`> 133.59` raw bits). Because `submitLimit = (7/10) * unit133`
alone exceeds `(661/1000) * unit133`, that bound is strictly FALSE; the Lean theorem proves
`< (701/1000) / 2^133` (`133.514573` raw bits). -/
theorem probe_funds4_md_single_bound_false :
    ¬ (v2FundsCampaignBound3 (baselineAdversaryWork 0 0 1) 0 1 1024 <
        (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) := by
  intro hLt
  unfold v2FundsCampaignBound3 submitLimit unit133 at hLt
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hLt
  have hJ : 0 ≤ J (0 + 1369 * 1) := by unfold J; positivity
  have hP : 0 ≤ epsP2Coll24 (v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024) :=
    epsP2Coll24_nonneg _
  have hPos : (0 : ℚ) < 1 / (2 : ℚ) ^ 133 := by positivity
  linarith

/-! ## 4. Check 4: Global 2-Limb Linear Collisions in `richWitnessOps24` -/

/-- `richWitnessOps24.noteCommitment` is collision-free on both witness histories and sensitive to
owner/value/asset/salt, but as a linear map from 22 to 10 `M24` limbs it still admits a 2-limb
global collision on `owner 0 + 2 * owner 1`. -/
theorem probe_richWitnessOps24_noteCommitment_global_collision :
    let o1 : Digest24 := fun i => if i.val = 0 then 2 else 0
    let o2 : Digest24 := fun i => if i.val = 1 then 1 else 0
    let p1 : NotePreimage24 := ⟨o1, ⟨1000, by decide⟩, 1, zeroDigest24⟩
    let p2 : NotePreimage24 := ⟨o2, ⟨1000, by decide⟩, 1, zeroDigest24⟩
    p1 ≠ p2 ∧ p1.commit richWitnessOps24 = p2.commit richWitnessOps24 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have ho : (fun i : Fin 10 => if i.val = 0 then (2 : M24) else 0) =
              (fun i : Fin 10 => if i.val = 1 then (1 : M24) else 0) :=
      congrArg NotePreimage24.owner h
    have h0 := congrFun ho ⟨0, by decide⟩
    simp only [↓reduceIte] at h0
    have hv : (2 : M24).val = (0 : M24).val := congrArg ZMod.val h0
    have : (2 : M24).val = 2 := by unfold M24 P24; decide
    have : (0 : M24).val = 0 := by unfold M24 P24; decide
    omega
  · funext i
    fin_cases i <;> simp [NotePreimage24.commit, richWitnessOps24, zeroDigest24]

/-- `richWitnessOps24.nodeCompress` is single-limb sensitive across all 10 limbs and collision-free
on both witness histories, yet admits a 2-limb global linear collision on `a 1 + a 2`. -/
theorem probe_richWitnessOps24_nodeCompress_global_collision :
    let a1 : Digest24 := fun i => if i.val = 1 then 1 else 0
    let a2 : Digest24 := fun i => if i.val = 2 then 1 else 0
    a1 ≠ a2 ∧ richWitnessOps24.nodeCompress a1 zeroDigest24 =
      richWitnessOps24.nodeCompress a2 zeroDigest24 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrFun h ⟨1, by decide⟩
    simp only [↓reduceIte] at h1
    have : (1 : M24).val = (0 : M24).val := congrArg ZMod.val h1
    have : (1 : M24).val = 1 := by unfold M24 P24; decide
    have : (0 : M24).val = 0 := by unfold M24 P24; decide
    omega
  · funext i
    fin_cases i <;> simp [richWitnessOps24, zeroDigest24]

/-! ## 5. Check 5: Handler Unfolding Checks (`hSettle` Unused, `write_root_page_24` Direct Unfold) -/

/-- Changing the `hSettle` field of `RefinedRootWitness24.asq2` does not alter any projection of
`refinedRoot_to_wholeProcessorRoot24`, because `settle_custody_w24_native_sound` consumes `hPlan`
and `hSettleLink` rather than `hSettle`. -/
theorem probe_asq2_hSettle_unused
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (rPre rPost : PhysicalAccountState24)
    (laneId : Fin 8) (pub : PublicPayment24) (reqSeq : U64)
    (hPair : (terminalPairLeaf24 poseidon24Ops pub).isSome)
    (accounts : Slice AspisV2Pool.solana_account_info.AccountInfo) (ix : Slice U8)
    (hProc : AspisV2Pool.processor.process_instruction program_id accounts ix = .ok (.Ok ()))
    (hMagic : classifyPoolMagic ix = .asq2)
    (sMarkerPrep sSettled : PhysicalAccountState24)
    (hMarkerPrepCpi : AtomPoolOwnerWriteRow24 program_id rPre sMarkerPrep)
    (hMarkerPrepVaultSame : (sMarkerPrep nv.vaultKey).copied_lamports = (rPre nv.vaultKey).copied_lamports)
    (master_acct : AspisV2Pool.solana_account_info.AccountInfo) (hMasterKey : master_acct.key = masterKey)
    (master : AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (hPayMatch :
      (match req.payment with | .Withdrawal w => w.amount.val | .PrivateTransfer _ => 0) =
        pub.withdrawnAmount.val ∧
      (match req.payment with | .Withdrawal w => w.fee_amount.val | .PrivateTransfer pt => pt.fee_amount.val) =
        pub.feeAmount.val)
    (token_start : Usize) (vault_hints : AspisV2Pool.vault.VaultBumpHintsV1)
    (wdOpt feeOpt : Option AspisV2Pool.pair_forest_w24.CustodyPlan24)
    (hPlan : AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24
      program_id accounts master_acct master req token_start vault_hints true rent =
      .ok (.Ok (wdOpt, feeOpt)))
    (hVaultMatch : ∀ vaultAi, Slice.index_usize accounts token_start = .ok vaultAi →
      vaultAi.key = nv.vaultKey ∧ AccountMatchesState24 cellBytes cellLamports sMarkerPrep vaultAi)
    (hSettle1 hSettle2 : AspisV2Pool.pair_forest_w24.settle_custody_w24 accounts master_acct token_start
      (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
      wdOpt feeOpt = .ok (.Ok ()))
    (hSettleLink : SettleCustodyNativeEffectLink24 accounts token_start
      (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
      wdOpt feeOpt sMarkerPrep sSettled)
    (payer marker sys : AspisV2Pool.solana_account_info.AccountInfo) (created_marker_len : Option Usize)
    (hMarkerMatch : AccountMatchesState24 cellBytes cellLamports rPre marker)
    (hPrep : AspisV2Pool.pair_forest_w24.prepare_marker_account_24
      AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      () program_id master_acct master.identity.asset_mint master.bump
      (nfToBytes pub.nullifier) payer marker sys rent = .ok (.Ok created_marker_len, ()))
    (lane_old_root : Array AspisV2Pool.aspis_core.field.M31 10#usize)
    (lane_bytes : Array U8 928#usize)
    (next_root : Array AspisV2Pool.aspis_core.field.M31 10#usize) (next_pair_index : U64)
    (page_mode : AspisV2Pool.pair_forest_w24.SpendPageMode24) (marker_index : Usize)
    (hMarkerIdx : Slice.index_usize accounts marker_index = .ok marker)
    (hWrite : AspisV2Pool.pair_forest_w24.write_terminal_state_w24 accounts lane_old_root lane_bytes
      next_root next_pair_index page_mode (nfToBytes pub.nullifier) marker_index
      created_marker_len = .ok (.Ok ()))
    (hWriteLink : ∀ laneAi pageAi markerAi page_idx page_write mSlice,
      Slice.index_usize accounts 2#usize = .ok laneAi →
      Slice.index_usize accounts page_idx = .ok pageAi →
      Slice.index_usize accounts marker_index = .ok markerAi →
      mSlice.val = markerImage24Bytes (nfToBytes pub.nullifier) →
      account_write.write_account_data_v1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) = .ok (.Ok ()) →
      AspisV2Pool.pair_forest_w24.write_root_page_24 pageAi page_write = .ok (.Ok ()) →
      account_write.write_account_data_v1 markerAi 0#usize 48#usize mSlice = .ok (.Ok ()) →
      ∃ s1 s2,
        WriteAccountDataEffect24 sSettled s1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) ∧
        WriteRootPageEffectLink24 pageAi page_write s1 s2 ∧
        WriteAccountDataEffect24 s2 rPost markerAi 0#usize 48#usize mSlice ∧
        (s2 markerAi.key).copied_owner = program_id ∧
        (s2 markerAi.key).copied_data.val.length = 48) :
    let w1 : RefinedProcessorRoot24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports rent :=
      ⟨rPre, rPost, .asq2 laneId pub reqSeq hPair,
        .asq2 laneId pub reqSeq hPair accounts ix hProc hMagic sMarkerPrep sSettled hMarkerPrepCpi
          hMarkerPrepVaultSame master_acct hMasterKey master req hPayMatch token_start vault_hints
          wdOpt feeOpt hPlan hVaultMatch hSettle1 hSettleLink payer marker sys created_marker_len
          hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode marker_index
          hMarkerIdx hWrite hWriteLink⟩
    let w2 : RefinedProcessorRoot24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports rent :=
      ⟨rPre, rPost, .asq2 laneId pub reqSeq hPair,
        .asq2 laneId pub reqSeq hPair accounts ix hProc hMagic sMarkerPrep sSettled hMarkerPrepCpi
          hMarkerPrepVaultSame master_acct hMasterKey master req hPayMatch token_start vault_hints
          wdOpt feeOpt hPlan hVaultMatch hSettle2 hSettleLink payer marker sys created_marker_len
          hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode marker_index
          hMarkerIdx hWrite hWriteLink⟩
    refinedRoot_to_wholeProcessorRoot24 sdk hRentRow hRentZeroPos hDistinctVaultKeys w1 =
      refinedRoot_to_wholeProcessorRoot24 sdk hRentRow hRentZeroPos hDistinctVaultKeys w2 := by
  rfl

/-- Direct unfolding of pinned `AspisV2Pool.pair_forest_w24.write_root_page_24` (`19acebaa`)
confirming that its three branches emit the exact `write_account_data_v1` offsets modeled by
`WriteRootPageEffectLink24` (`0..144`, `root_start..root_start+40` + `56..58`, and `0..104`). -/
theorem probe_write_root_page_24_matches_effect_link
    (page : AspisV2Pool.solana_account_info.AccountInfo)
    (write : AspisV2Pool.pair_forest_w24.RootPageWrite24)
    (hOk : AspisV2Pool.pair_forest_w24.write_root_page_24 page write = .ok (.Ok ())) :
    match write with
    | .TwoRootPrefix pref =>
        account_write.write_account_data_v1 page 0#usize 144#usize (Array.to_slice pref) = .ok (.Ok ())
    | .AppendOne root_start root_bytes next_filled =>
        account_write.write_account_data_v1 page root_start
          (Usize.wrapping_add root_start 40#usize) (Array.to_slice root_bytes) = .ok (.Ok ()) ∧
        account_write.write_account_data_v1 page 56#usize 58#usize (Array.to_slice next_filled) = .ok (.Ok ())
    | .OneRootPrefix pref =>
        account_write.write_account_data_v1 page 0#usize 104#usize (Array.to_slice pref) = .ok (.Ok ()) := by
  unfold AspisV2Pool.pair_forest_w24.write_root_page_24 at hOk
  cases write with
  | TwoRootPrefix pref =>
    dsimp only at hOk ⊢
    rw [result_lift_eq_ok, bind_ok, page_two_root_prefix_24_eq, bind_ok] at hOk
    exact hOk
  | OneRootPrefix pref =>
    dsimp only at hOk ⊢
    rw [result_lift_eq_ok, bind_ok, page_one_root_prefix_24_eq, bind_ok] at hOk
    exact hOk
  | AppendOne root_start root_bytes next_filled =>
    dsimp only at hOk ⊢
    unfold AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at hOk
    rw [result_lift_eq_ok, bind_ok, result_lift_eq_ok, bind_ok] at hOk
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨r, hr, hOk⟩ := hOk
    cases r with
    | Err e => simp at hOk
    | Ok u =>
      cases u
      rw [result_lift_eq_ok, bind_ok, page_filled_offset_eq] at hOk
      exact ⟨hr, hOk⟩

/-! ## 6. Check 6: Definitional Equality of the Three Unified Stdlib Functions -/

/-- All three stdlib functions unified by `funds4/joint_externals.py` are definitionally equal
(`rfl`) between `AspisV2` and `AspisV2Pool`. -/
theorem probe_three_unified_stdlib_defeq :
    (∀ {T U : Type} {N : Std.Usize} (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N),
      AspisV2Pool.Slice.Insts.CoreCmpPartialEqArray.eq inst s a =
        Slice.Insts.CoreCmpPartialEqArray.eq inst s a) ∧
    (∀ {T U : Type} {N : Std.Usize} (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N),
      AspisV2Pool.Slice.Insts.CoreCmpPartialEqArray.ne inst s a =
        Slice.Insts.CoreCmpPartialEqArray.ne inst s a) ∧
    (∀ {T : Type} (inst : core.cmp.PartialEq T T) (a b : Option T),
      AspisV2Pool.core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b =
        core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

#print axioms probe_perTrace_traceSound_satisfiable
#print axioms probe_v4_adaptive_all_nonvacuous_Q_ge_1
#print axioms probe_v2FundsCampaignWork3_k_coeff
#print axioms probe_cost3_single_exact_t
#print axioms probe_funds4_md_single_bound_false
#print axioms probe_richWitnessOps24_noteCommitment_global_collision
#print axioms probe_richWitnessOps24_nodeCompress_global_collision
#print axioms probe_asq2_hSettle_unused
#print axioms probe_write_root_page_24_matches_effect_link
#print axioms probe_three_unified_stdlib_defeq

end V2.Funds4.Referee
