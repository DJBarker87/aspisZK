import Lean
import AspisV2Pool.Funs
import BCHLink.Cost
import Cost2.Security
import Sound.Campaign
import funds.DoubleSpend
import funds.BoundedCollision
import funds.MerkleForest24
import funds.UtxoConservation24
import funds2.RuntimeRows24
import funds2.MarkerUniqueness24
import funds2.VaultCustody24
import funds2.CheckpointProvenance24
import funds2.SoundnessReduction24
import funds2.TheoremA5V2Pin2
import funds2.NonVacuity24

/-!
# Independent Referee Probes for Aspis V2 Funds (`docs/v2-128/funds2/*`)

Machine-checked referee probes verifying Checks 1 through 5 of `REFEREE-FUNDS2.md` against the
pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa...`) and the clean-room
recompiled `funds2/*` library:

1. **Check 1 (Statements, Pinned Pool Cone Audit, Marker Uniqueness)**:
   - Prints full signatures of `theoremA5_V2_pin2_deterministic`, `theoremA5_V2_pin2_campaign`,
     and `theoremA5_V2_pin2_byteOracle`.
   - Transitive `Lean.Expr` constant-cone audit showing which `AspisV2Pool.*` declarations enter
     the headline theorems versus standalone helper lemmas.
2. **Check 2 (`O1`–`O6`, Refereed Bounds Consumption, `t` Constraint)**:
   - Cone verification that `theoremA5_V2_pin2_byteOracle` consumes
     `V2.Cost2.v2_costed_campaign_byteOracle_proved` and `V2.Sound.Geom.v2_proximity` (with zero
     `BCH25_Theorem_4_6` premise) and targets unscaled `Cost2` (`Geom.v2Layout`), while
     `theoremA5_V2_pin2_campaign` consumes `V2.Sound.campaign`.
   - Exact deficit proof `v2FundsPoseidonWork + 513 * 1369 * k = U + extractorWorkShared + f1Allow`.
   - Exact kernel verification of the `FUNDS2.md` §4 table arithmetic discrepancies (`U = 0` vs
     `U = baselineAdversaryWork`, plus the `4,704` typo at single submission) and proof that
     restoring `513 * 1369 * k` preserves `< 1 / 2^133`.
3. **Check 3 (Runtime Rows)**:
   - Cone verification that `ProposedSliceArrayEq8Row`, `ProposedOptionEqU64Row`, and
     `verify_return_data_w24_next_index_proposed` are absent from every headline theorem and
     `non_vacuity_v2_pin2_five_step_history`.
4. **Check 4 (Non-Vacuity Audit, Stronger Witness, and Structural Obstructions)**:
   - Explicit collisions in `witnessOps24` (`noteCommitment` and `nodeCompress`), refuting any
     global collision-freeness reading.
   - Structural proof that on `Ω = Bool`, any `O5_CampaignCpiBridge 0 1` forces
     `MissingSpendWitness24` to be empty (`prob = 0`), explaining why `Ω = Bool` cannot witness
     non-zero failure probability under `V2.Sound.prob`.
   - Structural proof that implication-only V1 adopted SDK rows (`PoolBorrowCarried24`,
     `PoolLamportsCarried24`, `DataIsEmptyLinkRow24`) admit always-failing interpretations,
     explaining why unconditional payout execution through pinned `AspisV2Pool` is blocked without
     conditional execution hypotheses.
   - Direct execution of pure pinned `AspisV2Pool.vault.value_to_base_units_v1` on `400` and `37`.
   - Strictly stronger non-constant `Ω = Bool` witness at `Q = 1, k = 1` separating a native
     withdrawal (`totalWithdrawn = 400`, vault `563,890,880`) on `true` from a fee-paying private
     transfer (`totalWithdrawn = 0`, vault `963,890,880`) on `false`, invoking
     `v2_pin1_bump_exploit_impossible` live on both post-states.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds2.Referee

open Lean Elab Command
open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24
open V2.Funds2.MarkerUniqueness24
open V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24
open V2.Funds2.SoundnessReduction24
open V2.Funds2.TheoremA5V2Pin2
open V2.Funds2.NonVacuity24

/-! ## 1. Metaprogramming Cone Audits (Checks 1, 2, 3, and 5) -/

private def isExternalLib (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Init." || s.startsWith "Std." || s.startsWith "Lean." ||
  s.startsWith "Mathlib." || s.startsWith "Batteries." || s.startsWith "Aesop." ||
  s.startsWith "Qq." || s.startsWith "Nat." || s.startsWith "Int." ||
  s.startsWith "Rat." || s.startsWith "List." || s.startsWith "Finset." ||
  s.startsWith "Fin." || s.startsWith "BitVec." || s.startsWith "UInt" ||
  s.startsWith "ZMod." || s.startsWith "Polynomial." || s.startsWith "MvPolynomial." ||
  s.startsWith "ArkLib." || s.startsWith "CompPoly."

private def collectCone (env : Environment) (roots : List Name) : NameSet :=
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) : NameSet :=
    match fuel, work with
    | 0, _ => seen
    | _, [] => seen
    | fuel + 1, n :: rest =>
      if seen.contains n || isExternalLib n then
        go fuel rest seen
      else
        let seen' := seen.insert n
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
  go 500000 roots {}

private def hasAny (cone : NameSet) (ns : List Name) : List Name :=
  ns.filter fun n => cone.contains n

private def poolFnConsts (cone : NameSet) : List Name :=
  (cone.toList.filter fun n =>
    let s := n.toString
    (s.startsWith "AspisV2Pool.pair_forest_w24." ||
     s.startsWith "AspisV2Pool.vault." ||
     s.startsWith "AspisV2Pool.processor." ||
     s.startsWith "AspisV2Pool.history." ||
     s.startsWith "AspisV2Pool.account_write." ||
     s.startsWith "pair_forest_w24." ||
     s.startsWith "vault." ||
     s.startsWith "processor." ||
     s.startsWith "history." ||
     s.startsWith "account_write.") &&
    !(s.startsWith "AspisV2Pool.account_write.AccountCopyV1") &&
    !(s.startsWith "account_write.AccountCopyV1")).mergeSort (fun a b => a.toString < b.toString)

elab "#probe_funds2_audit" : command => do
  let env ← getEnv
  let detCone := collectCone env [``theoremA5_V2_pin2_deterministic]
  let campCone := collectCone env [``theoremA5_V2_pin2_campaign]
  let byteCone := collectCone env [``theoremA5_V2_pin2_byteOracle]
  let o1Cone := collectCone env [``pinned_pool_no_double_spend_24]
  let o2Cone := collectCone env [``pinned_pool_ledger_nullifier_alignment_24]
  let o3Cone := collectCone env [``pinned_pool_native_vault_custody_and_accounting_24]
  let o4Cone := collectCone env [``pinned_pool_checkpoint_provenance_24]
  let exploitCone := collectCone env [``v2_pin1_bump_exploit_impossible]
  let nvCone := collectCone env [``non_vacuity_v2_pin2_five_step_history]
  let vaultModCone := collectCone env [
    ``native_sol_unit_eq_million,
    ``value_to_base_units_native_eq,
    ``plan_native_withdrawal_some_sound,
    ``plan_custody_transfers_w24_withdrawal_native_sound,
    ``nativeVault_after_withdrawal_and_fee,
    ``pinned_pool_native_vault_custody_and_accounting_24,
    ``no_unearned_physical_vault_payout_24]

  -- Check 1 assertions: what AspisV2Pool functions actually enter the 3 headline theorems
  let absentFromHeadlines : List Name := [
    ``pair_forest_w24.prepare_marker_account_24,
    ``pair_forest_w24.classify_marker_24,
    ``pair_forest_w24.write_terminal_state_w24,
    ``pair_forest_w24.plan_custody_transfers_w24,
    ``pair_forest_w24.settle_custody_w24,
    ``vault.plan_native_withdrawal_transfer_from_identity_v1,
    ``pair_forest_w24.pair_forest_global_root_24_pool,
    ``pair_forest_w24.check_inputs_identity_w24,
    ``pair_forest_w24.compute_deposit_append_w24,
    ``pair_forest_w24.verify_return_data_w24,
    ``pair_forest_w24.process_pair_forest_terminal_w24,
    ``processor.process_instruction
  ]
  for (lbl, c) in [("deterministic", detCone), ("campaign", campCone), ("byteOracle", byteCone)] do
    if !c.contains ``pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address then
      throwError s!"{lbl}: expected marker_24_address in cone"
    let unexpected := hasAny c absentFromHeadlines
    if !unexpected.isEmpty then
      throwError s!"{lbl}: unexpectedly contains {unexpected}"

  -- Verify O2/O3/O4 induction theorems contain zero AspisV2Pool functions (only AccountCopyV1 data struct)
  for (lbl, c) in [("O2", o2Cone), ("O3", o3Cone), ("O4", o4Cone)] do
    let pc := poolFnConsts c
    if !pc.isEmpty then
      throwError s!"{lbl}: expected zero Pool fns in cone, found {pc}"

  -- Verify settle_custody_w24 is absent from all VaultCustody24 theorems despite docstring claim
  if vaultModCone.contains ``pair_forest_w24.settle_custody_w24 then
    throwError "VaultCustody24 unexpectedly references settle_custody_w24"

  -- Verify v2_pin1_bump_exploit_impossible genuinely touches pinned Pool functions
  for req in [``pair_forest_w24.process_pair_forest_terminal_w24,
              ``pair_forest_w24.prepare_marker_account_24,
              ``pair_forest_w24.classify_marker_24,
              ``pair_forest_w24.pool_v1_pair_forest_nullifier_marker_24_address,
              ``solana_pubkey.Pubkey.create_with_seed] do
    if !exploitCone.contains req then
      throwError s!"v2_pin1_bump_exploit_impossible missing {req}"

  -- Check 2 assertions: O5 reductions consume refereed bounds; byteOracle has zero BCH25 premise
  if !campCone.contains ``V2.Sound.campaign then
    throwError "theoremA5_V2_pin2_campaign does not depend on V2.Sound.campaign"
  if !byteCone.contains ``V2.Cost2.v2_costed_campaign_byteOracle_proved then
    throwError "theoremA5_V2_pin2_byteOracle does not depend on v2_costed_campaign_byteOracle_proved"
  -- Directly inspect v2_costed_campaign_byteOracle_proved's proof body for v2_proximity
  match env.find? ``V2.Cost2.v2_costed_campaign_byteOracle_proved with
  | none => throwError "missing v2_costed_campaign_byteOracle_proved"
  | some ci =>
    let used := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.toList
      | none => []
    if !used.contains ``V2.Sound.Geom.v2_proximity then
      throwError s!"v2_costed_campaign_byteOracle_proved value missing v2_proximity; used={used}"
  if !byteCone.contains ``V2.Sound.Geom.v2Layout then
    throwError "theoremA5_V2_pin2_byteOracle expected to depend on unscaled Geom.v2Layout (Cost2)"
  -- Check that BCH25_Theorem_4_6 is not in the TYPE of theoremA5_V2_pin2_byteOracle
  match env.find? ``theoremA5_V2_pin2_byteOracle with
  | none => throwError "missing theoremA5_V2_pin2_byteOracle"
  | some ci =>
    if ci.type.getUsedConstants.contains ``V2.Sound.BCH25_Theorem_4_6 then
      throwError "theoremA5_V2_pin2_byteOracle type still contains BCH25_Theorem_4_6"

  -- Check 3 assertions: Proposed rows unused across all headline theorems and NonVacuity24
  let proposed : List Name := [
    ``V2.Funds2.RuntimeRows24.ProposedSliceArrayEq8Row,
    ``V2.Funds2.RuntimeRows24.ProposedSliceArrayEq8Param,
    ``V2.Funds2.CheckpointProvenance24.ProposedOptionEqU64Row,
    ``V2.Funds2.CheckpointProvenance24.verify_return_data_w24_next_index_proposed
  ]
  for (lbl, c) in [("deterministic", detCone), ("campaign", campCone), ("byteOracle", byteCone),
                   ("O1", o1Cone), ("O2", o2Cone), ("O3", o3Cone), ("O4", o4Cone),
                   ("exploit", exploitCone), ("nonvacuity", nvCone)] do
    let bad := hasAny c proposed
    if !bad.isEmpty then
      throwError s!"{lbl}: uses proposed row(s) {bad}"

  logInfo m!"PROBE_CONE_AUDIT_OK: det_pool={poolFnConsts detCone}"

#probe_funds2_audit

/-! ## 2. Check 2: Exact `t` Constraint Audit and `FUNDS2.md` §4 Table Verification -/

/-- Exact discrepancy between `v2FundsPoseidonWork` and `Cost2.Security.reductionWorkShared`:
on the general campaign path (`Q + 1369 * k` oracle calls), `v2FundsPoseidonWork` omits
`C_log * 1369 * k = 513 * 1369 * k = 702,297 * k`. -/
theorem probe_t_deficit_vs_cost2_shared (U Q k N : ℕ) :
    v2FundsPoseidonWork U Q k N + 702297 * k =
      V2.Cost2.Security.reductionWorkShared Q 0 k U + f1CollisionAllowance24 N := by
  unfold v2FundsPoseidonWork V2.Cost2.Security.reductionWorkShared
    V2.Cost2.Security.extractorWorkShared V2.Cost2.Security.totalOracleCalls
  rw [C_log_eq, C_acc_eq]
  ring

/-- Kernel verification of the `FUNDS2.md` §4 Table arithmetic discrepancies:
1. At `U = 0, Q = 0, k = 1, N = 1024`, `v2FundsPoseidonWork = 99,036,913,998` (not `99,036,909,294`
   printed in `FUNDS2.md:150`, off by `4,704`).
2. `SoundnessReduction24.v2_funds_single_submission_133_bits` actually uses
   `U = baselineAdversaryWork 0 0 1 = 5,256,960`, giving `t = 99,042,170,958`.
3. At `Q = 2^64` and `Q = 2^96` (`k = N = 2^20`), `SoundnessReduction24` uses
   `U = baselineAdversaryWork Q 0 k`, giving `2^76 < t` (not `< 2^74`) and `2^108 < t`
   (not `< 2^106`). -/
theorem probe_funds2_table_exact_values :
    v2FundsPoseidonWork 0 0 1 1024 = 99036913998 ∧
    99036913998 - 99036909294 = 4704 ∧
    v2FundsPoseidonWork (baselineAdversaryWork 0 0 1) 0 1 1024 = 99042170958 ∧
    2 ^ 76 < v2FundsPoseidonWork (baselineAdversaryWork (2 ^ 64) 0 (2 ^ 20)) (2 ^ 64) (2 ^ 20) (2 ^ 20) ∧
    2 ^ 108 < v2FundsPoseidonWork (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · unfold v2FundsPoseidonWork f1CollisionAllowance24; rw [C_log_eq, C_acc_eq]
  · unfold v2FundsPoseidonWork baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
    rw [C_log_eq, C_acc_eq]
  · unfold v2FundsPoseidonWork baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
    rw [C_log_eq, C_acc_eq]
    have h1 : 2 ^ 76 = 4096 * 2 ^ 64 := by decide
    have h2 : 4096 * 2 ^ 64 < 3840 * 2 ^ 64 + 513 * 2 ^ 64 := by
      have : 0 < 2 ^ 64 := by positivity
      omega
    have h3 : 3840 * 2 ^ 64 + 513 * 2 ^ 64 ≤
        3840 * (2 ^ 64 + 0 + 1369 * 2 ^ 20) + 513 * 2 ^ 64 +
          98595259726 * 2 ^ 20 + (199 * 2 ^ 20 + 421 * 2 ^ 20 * 2 ^ 20) := by omega
    omega
  · unfold v2FundsPoseidonWork baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
    rw [C_log_eq, C_acc_eq]
    have h1 : 2 ^ 108 = 4096 * 2 ^ 96 := by decide
    have h2 : 4096 * 2 ^ 96 < 3840 * 2 ^ 96 + 513 * 2 ^ 96 := by
      have : 0 < 2 ^ 96 := by positivity
      omega
    have h3 : 3840 * 2 ^ 96 + 513 * 2 ^ 96 ≤
        3840 * (2 ^ 96 + 0 + 1369 * 2 ^ 20) + 513 * 2 ^ 96 +
          98595259726 * 2 ^ 20 + (199 * 2 ^ 20 + 421 * 2 ^ 20 * 2 ^ 20) := by omega
    omega

/-- Restoring the missing `702,297 * k` term on single submission (`Q = 0, k = 1, N = 1024`) still
keeps `t < 2^37`, `epsP2Coll24 t < 1 / 2^234`, and total failure below `(701 / 1000) * 2^-133`. -/
theorem probe_corrected_t_single_still_133_bits :
    let U := baselineAdversaryWork 0 0 1
    let tCorr := V2.Cost2.Security.reductionWorkShared 0 0 1 U + f1CollisionAllowance24 1024
    tCorr = 99042873255 ∧
    tCorr < 2 ^ 37 ∧
    epsP2Coll24 tCorr < 1 / (2 : ℚ) ^ 234 := by
  dsimp only
  have htEq : V2.Cost2.Security.reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1) +
      f1CollisionAllowance24 1024 = 99042873255 := by
    unfold V2.Cost2.Security.reductionWorkShared V2.Cost2.Security.extractorWorkShared
      baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
    rw [C_log_eq, C_acc_eq]
  refine ⟨htEq, by rw [htEq]; decide, ?_⟩
  rw [epsP2Coll24_eq_poseidonBound_zero, htEq]
  have h0le1 : poseidonBound 99042873255 0 ≤ poseidonBound 99042873255 1 := by
    unfold poseidonBound poseidonPre
    split_ifs with ht
    · refine min_le_min le_rfl ?_
      have ht' : (99042873255 : ℚ) < pM ^ 10 := by exact_mod_cast ht
      have h10 : 0 < pM ^ 10 - (99042873255 : ℚ) := by linarith
      have hp1 : (1 : ℚ) ≤ pM := by unfold pM; norm_num
      have h14 : 0 < pM ^ 14 - (99042873255 : ℚ) := by
        have : pM ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ hp1 (by decide); linarith
      have h24 : 0 < pM ^ 24 - (99042873255 : ℚ) := by
        have : pM ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ hp1 (by decide); linarith
      have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
      have hpos : (0 : ℚ) ≤ (99042873255 : ℚ) * (1 / (pM ^ 10 - (99042873255 : ℚ)) +
          1 / (pM ^ 14 - (99042873255 : ℚ)) + pM ^ 14 / (pM ^ 24 - (99042873255 : ℚ))) := by
        positivity
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, le_add_iff_nonneg_right]
      exact_mod_cast hpos
    · exact le_rfl
  refine lt_of_le_of_lt h0le1 ?_
  have hdom : (99042873255 : ℚ) ≤ (2 : ℚ) ^ 300 :=
    (by norm_num : (99042873255 : ℚ) ≤ (2 : ℚ) ^ 37).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  refine lt_of_le_of_lt (poseidonBound_le_simple 99042873255 1 hdom) ?_
  have hnum : (5 * (99042873255 : ℚ) ^ 2 + (7 + 3 * 1) * 99042873255) <
      (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
  rw [one_mul, hpow]
  nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]

/-! ## 3. Check 4: Non-Vacuity Audit (`witnessOps24` Collisions and Structural Obstructions) -/

/-- `witnessOps24.noteCommitment` is NOT globally collision-free: it discards `owner`, `assetId`,
and `salt`, so any two distinct notes of equal value collide immediately. -/
theorem probe_witnessOps24_noteCommitment_collides :
    let p1 : NotePreimage24 := ⟨fun _ => 1, ⟨1000, by decide⟩, 0, fun _ => 1⟩
    let p2 : NotePreimage24 := ⟨fun _ => 2, ⟨1000, by decide⟩, 0, fun _ => 1⟩
    p1 ≠ p2 ∧ p1.commit witnessOps24 = p2.commit witnessOps24 := by
  dsimp only
  refine ⟨?_, rfl⟩
  intro h
  have hOwn : (fun _ : Fin 10 => (1 : M24)) = (fun _ : Fin 10 => (2 : M24)) :=
    congrArg NotePreimage24.owner h
  have h0 := congrFun hOwn ⟨0, by decide⟩
  have hVal : (1 : M24).val = (2 : M24).val := congrArg ZMod.val h0
  have h1 : (1 : M24).val = 1 := by unfold M24 P24; decide
  have h2 : (2 : M24).val = 2 := by unfold M24 P24; decide
  omega

/-- `witnessOps24.nodeCompress` is NOT globally collision-free: it ignores limbs `1..8` of both
inputs, so two distinct digests differing in limb `2` collide. -/
theorem probe_witnessOps24_nodeCompress_collides :
    let a1 : Digest24 := fun i => if i.val = 2 then 1 else 0
    let a2 : Digest24 := fun i => if i.val = 2 then 2 else 0
    a1 ≠ a2 ∧ witnessOps24.nodeCompress a1 zeroDigest24 = witnessOps24.nodeCompress a2 zeroDigest24 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := congrFun h ⟨2, by decide⟩
    simp only [↓reduceIte] at h2
    have hVal : (1 : M24).val = (2 : M24).val := congrArg ZMod.val h2
    have h1 : (1 : M24).val = 1 := by unfold M24 P24; decide
    have h2v : (2 : M24).val = 2 := by unfold M24 P24; decide
    omega
  · funext i
    unfold witnessOps24
    simp

/-- **Structural `Ω = Bool` Degeneracy Theorem**: on `Ω = Bool` (cardinality `2`), any
`O5_CampaignCpiBridge 0 1` forces `MissingSpendWitness24` to be identically false on both sample
points (`prob = 0`), because every `submit` and `sha` event has probability at most `cost i < 1/2`
or `(i + 2*(i+1)) / 2^256 < 1/2`, while any nonempty subset of `Bool` has probability `≥ 1/2`. -/
theorem probe_bool_o5_forces_empty_failure
    (ops : HashOps24)
    (events : Bool → List LedgerEvent24)
    (extW : Bool → Nat → Option SpendWitness24)
    (hO5 : O5_CampaignCpiBridge 0 1 ops events extW) :
    ∀ ω : Bool, ¬ MissingSpendWitness24 ops (events ω) (extW ω) := by
  have hBound : V2.Sound.prob
      (Finset.univ.filter fun ω : Bool => MissingSpendWitness24 ops (events ω) (extW ω)) ≤
      (0 : ℕ) * readLimit + (1 : ℕ) * submitLimit + J (0 + 1369 * 1) :=
    o5_reduction_campaign 0 1 ops events extW hO5
  have hLtHalf :
      (0 : ℕ) * readLimit + (1 : ℕ) * submitLimit + J (0 + 1369 * 1) < (1 / 2 : ℚ) := by
    have hSub : submitLimit < (1 / 4 : ℚ) := by
      unfold submitLimit unit133
      have hPow : (4 : ℚ) ≤ (2 : ℚ) ^ 133 :=
        (by norm_num : (4 : ℚ) ≤ (2 : ℚ) ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by decide))
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hJ : J 1369 < (1 / 4 : ℚ) := by
      refine lt_of_le_of_lt (J_le_simple 1369) ?_
      have hPow : (2 : ℚ) ^ 25 ≤ (2 : ℚ) ^ 256 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hNum : 3 / 2 * (1369 : ℚ) ^ 2 + 1369 < (1 / 4 : ℚ) * (2 : ℚ) ^ 25 := by norm_num
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    change submitLimit + J 1369 < 1 / 2
    linarith
  intro ω hMiss
  have hMem : ω ∈ Finset.univ.filter fun b : Bool => MissingSpendWitness24 ops (events b) (extW b) := by
    simp [hMiss]
  have hCardPos : 1 ≤ (Finset.univ.filter fun b : Bool =>
      MissingSpendWitness24 ops (events b) (extW b)).card :=
    Finset.one_le_card.mpr ⟨ω, hMem⟩
  have hProbGe : (1 / 2 : ℚ) ≤ V2.Sound.prob
      (Finset.univ.filter fun ω : Bool => MissingSpendWitness24 ops (events ω) (extW ω)) := by
    unfold V2.Sound.prob
    have hUniv : (Fintype.card Bool : ℚ) = 2 := by decide
    rw [hUniv]
    have hCast : (1 : ℚ) ≤ ((Finset.univ.filter fun ω : Bool =>
        MissingSpendWitness24 ops (events ω) (extW ω)).card : ℚ) := by exact_mod_cast hCardPos
    linarith
  exact not_lt_of_ge (hProbGe.trans hBound) hLtHalf

/-- **Structural Obstruction for Unconditional Pinned-Code Payout Execution**:
the implication-only V1 adopted SDK rows (`PoolBorrowCarried24`, `PoolLamportsCarried24`,
`DataIsEmptyLinkRow24`) are simultaneously satisfied by always-failing `Result.fail` / `.Err`
models of the opaque SDK externals, so no theorem depending solely on those implication-only rows
can derive that pinned `plan_native_withdrawal_transfer_from_identity_v1`,
`plan_custody_transfers_w24`, `settle_custody_w24`, or `process_pair_forest_terminal_w24` returns
`.ok (.Ok _)` without additional conditional execution hypotheses. -/
theorem probe_implication_only_sdk_rows_allow_always_fail
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24) :
    let borrowFn : solana_account_info.AccountInfo →
        Result (core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError ×
          (core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError →
            Result solana_account_info.AccountInfo)) :=
      fun _ => .fail .panic
    let derefFn : core.cell.Ref (Slice U8) → Result (Slice U8) := fun _ => .fail .panic
    let lenFn : solana_account_info.AccountInfo → Result Usize := fun _ => .fail .panic
    let lampFn : solana_account_info.AccountInfo → Result U64 := fun _ => .fail .panic
    let emptyFn : solana_account_info.AccountInfo → Result Bool := fun _ => .fail .panic
    (∀ a r back, borrowFn a = .ok (.Ok r, back) → refBytes r = cellBytes a.data) ∧
    (∀ r s, derefFn r = .ok s → s = refBytes r) ∧
    (∀ a n, lenFn a = .ok n → n.val = (cellBytes a.data).val.length) ∧
    (∀ a l, lampFn a = .ok l → l = cellLamports a.lamports) ∧
    (∀ a b, emptyFn a = .ok b → (b = true ↔ (cellBytes a.data).val.length = 0)) ∧
    (∀ a, ∀ x, lampFn a ≠ .ok x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;> simp

/-- Direct constructive execution of pure pinned `AspisV2Pool.vault.value_to_base_units_v1`
on the witness withdrawal (`400`) and fee (`37`) amounts (zero opaque SDK axioms). -/
theorem probe_pinned_pure_conversion_executes :
    vault.value_to_base_units_v1 400#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 400000000#u64) ∧
    vault.value_to_base_units_v1 37#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 37000000#u64) := by
  have h1M : (1000000#u64).val = 1000000 := rfl
  have hMax : U64.max = 2 ^ 64 - 1 := by scalar_tac
  constructor
  · unfold vault.value_to_base_units_v1
    rw [native_sol_unit_eq_million, bind_ok, try_branch_ok, bind_ok]
    dsimp only
    rw [result_lift_eq_ok, bind_ok, result_lift_eq_ok, bind_ok]
    have hMul : U64.checked_mul (core.convert.num.FromU64U32.from 400#u32) 1000000#u64 =
        some 400000000#u64 := by
      have hSpec := U64.checked_mul_bv_spec (core.convert.num.FromU64U32.from 400#u32) 1000000#u64
      have hVal : (core.convert.num.FromU64U32.from 400#u32).val = 400 := by decide
      have h400M : (400000000#u64).val = 400000000 := rfl
      cases h : U64.checked_mul (core.convert.num.FromU64U32.from 400#u32) 1000000#u64 with
      | none => rw [h, hVal, h1M, hMax] at hSpec; exfalso; omega
      | some c =>
        rw [h, hVal, h1M] at hSpec
        congr 1; exact UScalar.eq_of_val_eq (by omega)
    rw [hMul]
  · unfold vault.value_to_base_units_v1
    rw [native_sol_unit_eq_million, bind_ok, try_branch_ok, bind_ok]
    dsimp only
    rw [result_lift_eq_ok, bind_ok, result_lift_eq_ok, bind_ok]
    have hMul : U64.checked_mul (core.convert.num.FromU64U32.from 37#u32) 1000000#u64 =
        some 37000000#u64 := by
      have hSpec := U64.checked_mul_bv_spec (core.convert.num.FromU64U32.from 37#u32) 1000000#u64
      have hVal : (core.convert.num.FromU64U32.from 37#u32).val = 37 := by decide
      have h37M : (37000000#u64).val = 37000000 := rfl
      cases h : U64.checked_mul (core.convert.num.FromU64U32.from 37#u32) 1000000#u64 with
      | none => rw [h, hVal, h1M, hMax] at hSpec; exfalso; omega
      | some c =>
        rw [h, hVal, h1M] at hSpec
        congr 1; exact UScalar.eq_of_val_eq (by omega)
    rw [hMul]

/-! ## 4. Stronger Non-Constant `Ω = Bool` Campaign Witness (`Q = 1, k = 1`) -/

private def transferRecipientOwner : Digest24 := fun _ => 19
private def transferRecipientSalt : Digest24 := fun _ => 23
private def transferRecipientCm : Digest24 :=
  witnessOps24.noteCommitment transferRecipientOwner (witnessWithdrawAmt.val : M24)
    witnessAssetId transferRecipientSalt

/-- Public private-transfer payment for `ω = false`: transfers `400` privately (recipient note
commitment), pays fee `37` (`37,000,000` lamports), and returns change `563` (`400 + 37 + 563 = 1000`). -/
private def witnessTransferPub : PublicPayment24 where
  kind := .privateTransfer
  assetId := witnessAssetId
  anchorRoot := witnessCheckpointRoot0
  nullifier := witnessNullifier
  recipientCommitment := some transferRecipientCm
  changeCommitment := witnessChangeCm
  withdrawnAmount := ⟨0, by decide⟩
  feeAmount := witnessFeeAmt
  kindShape := by
    exact ⟨rfl, rfl⟩

private def witnessTransferW0 : SpendWitness24 where
  sk := witnessSk
  salt := witnessSalt
  inputValue := witnessDepositAmt
  outputValue := witnessWithdrawAmt
  changeValue := witnessChangeAmt
  recipientOwner := transferRecipientOwner
  recipientSalt := transferRecipientSalt
  changeOwner := witnessChangeOwner
  changeSalt := witnessChangeSalt
  pair := {
    firstCommitment := witnessDepositCm
    secondCommitment := zeroDigest24
    secondOccupied := false
    occupancyValid := ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  }
  path := singletonLane0Path24 witnessOps24.nodeCompress

private theorem witnessTransferW0_relation :
    SpendRelation24 witnessOps24 witnessTransferPub witnessTransferW0 where
  nullifierEq := rfl
  balanceEq := by decide
  changeEq := rfl
  variantEq := rfl
  pairSelectedEq := by
    simp [witnessTransferW0, singletonLane0Path24, PairLeaf24.selectedCommitment,
      inputCommitment24, witnessDepositCm, witnessOwner, witnessTransferPub]
  pairSiblingEq := by
    simp [witnessTransferW0, singletonLane0Path24]
  slotSpendable := by
    simp [witnessTransferW0, singletonLane0Path24]
  anchorEq := by
    change merklePathFold witnessOps24.nodeCompress witnessDepositCm 24
        (singletonLane0Path24 witnessOps24.nodeCompress) =
      forestGlobalRoot witnessOps24.nodeCompress zeroDigest24 witnessLaneLeavesAfterDeposit
    unfold witnessLaneLeavesAfterDeposit
    exact merklePathFold_singletonLane0_eq_globalRoot witnessOps24.nodeCompress witnessDepositCm

private def transferForestSteps : List (PinnedForestStep24 witnessOps24) :=
  [ .deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
    .checkpoint 0#u64,
    .terminal 0 witnessTransferPub 0#u64 (by simp [terminalPairLeaf24, witnessTransferPub]),
    .neutral ]

private theorem transferForestSteps_valid :
    ValidForestTrace24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps := by
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  simp only [stepForest24, genesisForestSnapshot24, List.mem_cons, Prod.mk.injEq, true_and]
  left
  unfold witnessTransferPub witnessCheckpointRoot0 forestGlobalRoot
  congr 1

private def transferExtW : Nat → Option SpendWitness24
  | 2 => some witnessTransferW0
  | _ => none

private theorem transferEvents_eq :
    forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps =
      [ .deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
        .checkpoint witnessLaneLeavesAfterDeposit,
        .terminal 0 witnessTransferPub ] := by
  simp only [transferForestSteps, forestTraceEvents24, stepForest24, genesisForestSnapshot24,
    List.nil_append]
  congr 1

private theorem transferEvents_no_missing_witness :
    ¬ MissingSpendWitness24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps)
        transferExtW := by
  rw [transferEvents_eq]
  rintro ⟨i, hi, laneId, pub, hEv, hNo⟩
  match i with
  | 0 => simp at hEv
  | 1 => simp at hEv
  | 2 =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, LedgerEvent24.terminal.injEq] at hEv
    obtain ⟨_, rfl⟩ := hEv
    exact hNo ⟨witnessTransferW0, rfl, witnessTransferW0_relation⟩
  | i + 3 => simp at hi

-- Helper for collision-freeness of the transfer branch (`transferRecipientCm` has limb 0 = 400,
-- distinct from 0, 1..22, 563, 1000, 1001..1023).
private def leftSpineNodeR : Nat → Digest24
  | 0 => witnessOps24.nodeCompress witnessDepositCm zeroDigest24
  | d + 1 => witnessOps24.nodeCompress (leftSpineNodeR d) (emptyNode witnessOps24.nodeCompress zeroDigest24 d)

private theorem emptyNodeR_zero_limb :
    ∀ d : Nat, emptyNode witnessOps24.nodeCompress zeroDigest24 d ⟨0, by decide⟩ = (d : M24)
  | 0 => rfl
  | d + 1 => by
    change emptyNode witnessOps24.nodeCompress zeroDigest24 d ⟨0, by decide⟩ + 1 = ((d + 1 : Nat) : M24)
    rw [emptyNodeR_zero_limb d]; push_cast; rfl

private theorem leftSpineNodeR_zero_limb :
    ∀ d : Nat, leftSpineNodeR d ⟨0, by decide⟩ = ((1001 + d : Nat) : M24)
  | 0 => by
    change witnessDepositCm ⟨0, by decide⟩ + 1 = ((1001 + 0 : Nat) : M24)
    have hD : witnessDepositCm ⟨0, by decide⟩ = (1000 : M24) := rfl
    rw [hD]; norm_num
  | d + 1 => by
    change leftSpineNodeR d ⟨0, by decide⟩ + 1 = ((1001 + (d + 1) : Nat) : M24)
    rw [leftSpineNodeR_zero_limb d]; push_cast; ring

private def transferNodeOfTag (n : Nat) : Digest24 :=
  if n = 0 then zeroDigest24
  else if n ≤ 22 then emptyNode witnessOps24.nodeCompress zeroDigest24 n
  else if n = 400 then transferRecipientCm
  else if n = 563 then witnessChangeCm
  else if n = 1000 then witnessDepositCm
  else leftSpineNodeR (n - 1001)

private def InTransferTagSet (x : Digest24) : Prop :=
  x = zeroDigest24 ∨ x = witnessDepositCm ∨ x = transferRecipientCm ∨ x = witnessChangeCm ∨
  (∃ d ≤ 22, x = emptyNode witnessOps24.nodeCompress zeroDigest24 d) ∨
  (∃ d ≤ 22, x = leftSpineNodeR d)

private theorem transfer_node_eq_of_in_tag_set {x : Digest24} (hx : InTransferTagSet x) :
    ∃ n : Nat, n ≤ 1023 ∧ x ⟨0, by decide⟩ = (n : M24) ∧ x = transferNodeOfTag n := by
  rcases hx with rfl | rfl | rfl | rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨0, by omega, rfl, rfl⟩
  · exact ⟨1000, by omega, rfl, by unfold transferNodeOfTag; simp⟩
  · exact ⟨400, by omega, rfl, by unfold transferNodeOfTag; simp⟩
  · exact ⟨563, by omega, rfl, by unfold transferNodeOfTag; simp⟩
  · cases d with
    | zero => exact ⟨0, by omega, rfl, rfl⟩
    | succ d' =>
      refine ⟨d' + 1, by omega, emptyNodeR_zero_limb (d' + 1), ?_⟩
      unfold transferNodeOfTag; simp [hd]
  · refine ⟨1001 + d, by omega, leftSpineNodeR_zero_limb d, ?_⟩
    unfold transferNodeOfTag
    have h2 : ¬ (1001 + d ≤ 22) := by omega
    have h3 : ¬ (1001 + d = 400) := by omega
    have h4 : ¬ (1001 + d = 563) := by omega
    have h5 : ¬ (1001 + d = 1000) := by omega
    simp [h2, h3, h4, h5]

private theorem transfer_node_tag_unique {a b : Digest24}
    (ha : InTransferTagSet a) (hb : InTransferTagSet b)
    (h0 : a ⟨0, by decide⟩ = b ⟨0, by decide⟩) : a = b := by
  obtain ⟨na, hnaLe, hna0, rfl⟩ := transfer_node_eq_of_in_tag_set ha
  obtain ⟨nb, hnbLe, hnb0, rfl⟩ := transfer_node_eq_of_in_tag_set hb
  have hMod : (na : M24) = (nb : M24) := hna0.symm.trans (h0.trans hnb0)
  have hEqNat : na = nb := by
    have hVal := congrArg ZMod.val hMod
    have hPa : na < P24 := by unfold P24; omega
    have hPb : nb < P24 := by unfold P24; omega
    rwa [ZMod.val_natCast_of_lt hPa, ZMod.val_natCast_of_lt hPb] at hVal
  rw [hEqNat]

private theorem transfer_subtree_singleton_eq_leftSpine :
    ∀ d : Nat,
      subtreeAt witnessOps24.nodeCompress zeroDigest24 d 0
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] = leftSpineNodeR d
  | 0 => rfl
  | d + 1 => by
    simp only [subtreeAt, List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte]
    have hRight : subtreeAt witnessOps24.nodeCompress zeroDigest24 d (0 + 2 ^ d)
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
        emptyNode witnessOps24.nodeCompress zeroDigest24 d := by
      cases d with
      | zero => rfl
      | succ d' =>
        have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
        simp [subtreeAt, hGe]
    rw [transfer_subtree_singleton_eq_leftSpine d, hRight]; rfl

private theorem transfer_in_tag_set_of_empty_subtree (d : Nat) (hd : d ≤ 20) (start : Nat) :
    ∀ p ∈ subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 d start [],
      InTransferTagSet p.1 ∧ InTransferTagSet p.2 := by
  induction d generalizing start with
  | zero => intro p hp; simp [subtreeCompressPairs] at hp
  | succ d ih =>
    intro p hp
    simp only [subtreeCompressPairs, List.length_nil, Nat.zero_le, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hpRest
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩)))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩))))⟩
    · exact ih (by omega) start p hpRest

private theorem transfer_in_tag_set_of_singleton_subtree (d : Nat) (hd : d ≤ 20) :
    ∀ p ∈ subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 d 0
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24],
      InTransferTagSet p.1 ∧ InTransferTagSet p.2 := by
  induction d with
  | zero => intro p hp; simp [subtreeCompressPairs] at hp
  | succ d ih =>
    intro p hp
    simp only [subtreeCompressPairs, List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one,
      ↓reduceIte, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hpL | hpR
    · have hRight : subtreeAt witnessOps24.nodeCompress zeroDigest24 d (0 + 2 ^ d)
          [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
          emptyNode witnessOps24.nodeCompress zeroDigest24 d := by
        cases d with
        | zero => rfl
        | succ d' =>
          have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
          simp [subtreeAt, hGe]
      rw [transfer_subtree_singleton_eq_leftSpine d, hRight]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, by omega, rfl⟩)))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩))))⟩
    · exact ih (by omega) p hpL
    · cases d with
      | zero => simp [subtreeCompressPairs] at hpR
      | succ d' =>
        have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
        have hEqEmpty : subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 (d' + 1)
            (0 + 2 ^ (d' + 1)) [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
            subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 (d' + 1)
            (0 + 2 ^ (d' + 1)) [] := by
          simp [subtreeCompressPairs, hGe]
        rw [hEqEmpty] at hpR
        exact transfer_in_tag_set_of_empty_subtree (d' + 1) (by omega) (0 + 2 ^ (d' + 1)) p hpR

private theorem transfer_in_tag_set_of_path21 (k : Nat) (hk : k ≤ 20) :
    ∀ p ∈ pathCompressPairs witnessOps24.nodeCompress witnessDepositCm (k + 1)
        (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩),
      InTransferTagSet p.1 ∧ InTransferTagSet p.2 := by
  induction k with
  | zero =>
    intro p hp
    simp only [pathCompressPairs, merklePathFold, singletonLane0Path24, ↓reduceIte,
      Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
    exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  | succ k ih =>
    intro p hp
    have hPrev := merklePathFold_leftmost_singleton witnessOps24.nodeCompress zeroDigest24
      (witnessOps24.nodeCompress witnessDepositCm zeroDigest24) k
    have hFold : merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
        (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) =
        leftSpineNodeR k := by
      have hSub : merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
          (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) =
          subtreeAt witnessOps24.nodeCompress zeroDigest24 k 0
            [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] := by
        clear hPrev ih hp
        induction k with
        | zero => simp [merklePathFold, merkleStep, singletonLane0Path24, subtreeAt]
        | succ m ihm =>
          have hStep : singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 m) := by
            unfold singletonLane0Path24; simp [show m + 1 ≤ 20 by omega]
          have hRight : subtreeAt witnessOps24.nodeCompress zeroDigest24 m (0 + 2 ^ m)
              [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
              emptyNode witnessOps24.nodeCompress zeroDigest24 m := by
            cases m with
            | zero => rfl
            | succ m' =>
              have hGe : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by decide)
              simp [subtreeAt, hGe]
          change merkleStep witnessOps24.nodeCompress
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm (m + 1)
                (fun i : Fin (m + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩))
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩).1
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩).2 = _
          rw [ihm (by omega), hStep]
          simp only [merkleStep, Bool.false_eq_true, ↓reduceIte, subtreeAt, List.length_singleton,
            Nat.not_le_of_lt Nat.zero_lt_one, hRight]
      exact hSub.trans (transfer_subtree_singleton_eq_leftSpine k)
    have hStep : singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩ =
        (false, emptyNode witnessOps24.nodeCompress zeroDigest24 k) := by
      unfold singletonLane0Path24; simp [hk]
    change p ∈ (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).1
        then ((singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).2,
              merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
                (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩))
        else (merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
                (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩),
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).2)) ::
        pathCompressPairs witnessOps24.nodeCompress witnessDepositCm (k + 1)
          (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) at hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hpRest
    · rw [hStep, hFold]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩))))⟩
    · exact ih (by omega) p hpRest

private theorem transferEvents_no_poseidon_break :
    ¬ SeqPoseidon2Break24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps)
        transferExtW := by
  rw [transferEvents_eq]
  rintro (hNode | hNote | hOwn | hZero)
  · obtain ⟨p1, hp1, p2, hp2, hNe, hEq⟩ := hNode
    have hAllIn : ∀ p ∈ seqCompressInputs24 witnessOps24
        [.deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
         .checkpoint witnessLaneLeavesAfterDeposit,
         .terminal 0 witnessTransferPub] transferExtW,
        InTransferTagSet p.1 ∧ InTransferTagSet p.2 := by
      intro p hp
      unfold seqCompressInputs24 at hp
      rw [List.mem_append] at hp
      rcases hp with hpEv | hpPath
      · unfold eventLeafPairs24 at hpEv
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_singleton, witnessTransferPub] at hpEv
        rcases hpEv with rfl | hpFor | rfl
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · unfold forestCompressPairs at hpFor
          rw [List.mem_append] at hpFor
          rcases hpFor with hpSup | hpLanes
          · have hL0 : subtreeAt witnessOps24.nodeCompress zeroDigest24 20 0
                (witnessLaneLeavesAfterDeposit 0) = leftSpineNodeR 20 := by
              simpa [witnessLaneLeavesAfterDeposit] using transfer_subtree_singleton_eq_leftSpine 20
            have hLne : ∀ l : Fin 8, l ≠ 0 →
                subtreeAt witnessOps24.nodeCompress zeroDigest24 20 0
                  (witnessLaneLeavesAfterDeposit l) = emptyNode witnessOps24.nodeCompress zeroDigest24 20 := by
              intro l hl; simp [witnessLaneLeavesAfterDeposit, hl, subtreeAt]
            have hL1 := hLne 1 (by decide); have hL2 := hLne 2 (by decide)
            have hL3 := hLne 3 (by decide); have hL4 := hLne 4 (by decide)
            have hL5 := hLne 5 (by decide); have hL6 := hLne 6 (by decide)
            have hL7 := hLne 7 (by decide)
            simp only [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, List.mem_cons,
              List.not_mem_nil, or_false] at hpSup
            rcases hpSup with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨22, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨22, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨21, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))),
                     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))))⟩
          · rw [List.mem_flatMap] at hpLanes
            obtain ⟨l, _, hpl⟩ := hpLanes
            by_cases hl : l = 0
            · subst hl
              simp only [witnessLaneLeavesAfterDeposit, ↓reduceIte] at hpl
              exact transfer_in_tag_set_of_singleton_subtree 20 (le_refl 20) p hpl
            · simp only [witnessLaneLeavesAfterDeposit, hl, ↓reduceIte] at hpl
              exact transfer_in_tag_set_of_empty_subtree 20 (le_refl 20) 0 p hpl
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, transferExtW,
          List.mem_cons] at hpPath
        rcases hpPath with rfl | hpPath24
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · have hInpEq : inputCommitment24 witnessOps24 witnessTransferPub witnessTransferW0 =
              witnessDepositCm := rfl
          rw [hInpEq] at hpPath24
          have hF21 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc) =
              leftSpineNodeR 20 := by
            have hAux : ∀ k, (hk : k ≤ 20) →
                merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
                  (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) =
                  leftSpineNodeR k := by
              intro k
              induction k with
              | zero => intro _; simp [merklePathFold, merkleStep, singletonLane0Path24, leftSpineNodeR]
              | succ m ihm =>
                intro hm
                have hStep : singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩ =
                    (false, emptyNode witnessOps24.nodeCompress zeroDigest24 m) := by
                  unfold singletonLane0Path24; simp [show m + 1 ≤ 20 by omega]
                change merkleStep witnessOps24.nodeCompress
                    (merklePathFold witnessOps24.nodeCompress witnessDepositCm (m + 1)
                      (fun i : Fin (m + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩))
                    (singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩).1
                    (singletonLane0Path24 witnessOps24.nodeCompress ⟨m + 1, by omega⟩).2 = _
                rw [ihm (by omega), hStep]; rfl
            exact hAux 20 (le_refl 20)
          have hS21 : singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 20) := by
            simp [singletonLane0Path24]
          have hS22 : singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 21) := by
            simp [singletonLane0Path24, emptyNode]
          have hS23 : singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 22) := by
            simp [singletonLane0Path24, emptyNode]
          have hF22 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc) =
              leftSpineNodeR 21 := by
            change merkleStep witnessOps24.nodeCompress
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc))
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).1
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).2 = leftSpineNodeR 21
            rw [hF21, hS21]; rfl
          have hF23 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 23
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc) =
              leftSpineNodeR 22 := by
            change merkleStep witnessOps24.nodeCompress
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc))
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).1
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).2 = leftSpineNodeR 22
            rw [hF22, hS22]; rfl
          change p ∈
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 23
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩).2)) ::
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).2)) ::
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).2)) ::
            pathCompressPairs witnessOps24.nodeCompress witnessDepositCm 21
              (fun i : Fin 21 => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) at hpPath24
          rw [hF23, hS23, hF22, hS22, hF21, hS21] at hpPath24
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpPath24
          rcases hpPath24 with rfl | rfl | rfl | hp21
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨22, by decide, rfl⟩)))),
                   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨22, by decide, rfl⟩))))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨21, by decide, rfl⟩)))),
                   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩))))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, rfl⟩)))),
                   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))))⟩
          · exact transfer_in_tag_set_of_path21 20 (le_refl 20) p hp21
    have ⟨h11, h12⟩ := hAllIn p1 hp1
    have ⟨h21, h22⟩ := hAllIn p2 hp2
    have hA0 : p1.1 ⟨0, by decide⟩ = p2.1 ⟨0, by decide⟩ := by
      have h0 := congrFun hEq ⟨0, by decide⟩
      simp only [witnessOps24, ↓reduceIte] at h0
      exact add_right_cancel h0
    have hB0 : p1.2 ⟨0, by decide⟩ = p2.2 ⟨0, by decide⟩ := by
      have h1 := congrFun hEq ⟨1, by decide⟩
      simpa [witnessOps24] using h1
    exact hNe.elim (fun h => h (transfer_node_tag_unique h11 h21 hA0))
      (fun h => h (transfer_node_tag_unique h12 h22 hB0))
  · obtain ⟨p1, hp1, p2, hp2, hNe, hEq⟩ := hNote
    unfold seqNotePreimages24 at hp1 hp2
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, transferExtW,
      witnessTransferPub, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    have hVal : (p1.value.val : M24) = (p2.value.val : M24) := by
      have h0 := congrFun hEq ⟨0, by decide⟩
      simpa [NotePreimage24.commit, witnessOps24] using h0
    rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl | rfl
    all_goals first | exact hNe rfl | exact absurd hVal (by decide)
  · obtain ⟨s1, hs1, s2, hs2, hNe, _⟩ := hOwn
    unfold seqSpendSks24 at hs1 hs2
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, transferExtW,
      List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
    rw [hs1, hs2] at hNe
    exact hNe rfl
  · obtain ⟨p, _, hz⟩ := hZero
    exact witnessOps24_nodeCompress_ne_zero p.1 p.2 hz

private def mkEmptyVecR : alloc.vec.Vec U8 := alloc.vec.Vec.new U8

private theorem le_usize_max_48_R : 48 ≤ Usize.max := by
  simpa using (Array.repeat 48#usize 0#u8).to_slice.property

private def mkMarkerData48R (nf : Array U8 40#usize) : alloc.vec.Vec U8 :=
  ⟨Slice.from (markerImage24Bytes nf) (by rw [markerImage24Bytes_length]; exact le_usize_max_48_R)⟩

private theorem mkMarkerData48R_val (nf : Array U8 40#usize) :
    (mkMarkerData48R nf).val = markerImage24Bytes nf := by
  simp [mkMarkerData48R, alloc.vec.Vec.val]

private theorem mkMarkerData48R_occupied (program_id : solana_pubkey.Pubkey)
    (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey) (nf : Array U8 40#usize)
    (hOwn : (s k).copied_owner = program_id)
    (hData : (s k).copied_data = mkMarkerData48R nf) :
    MarkerOccupied24 program_id s k := by
  refine ⟨hOwn, ?_, 0, ?_, ?_⟩
  · rw [hData, mkMarkerData48R_val, markerImage24Bytes_length]
  · rw [hData, mkMarkerData48R_val, markerImage24Bytes_length]; decide
  · simp only [hData, mkMarkerData48R_val]
    unfold markerImage24Bytes pair_forest_w24.NULLIFIER_MARKER_24_MAGIC
    rw [List.getElem_append_left (by decide)]
    decide

/-- **Stronger Non-Constant Campaign Non-Vacuity Witness (`Q = 1, k = 1, Ω = Bool`)**:
improves over `NonVacuity24.non_vacuity_v2_pin2_five_step_history` by making `run : Bool → ...`
genuinely sample-dependent across `Ω = Bool` with nonzero `Q = 1, k = 1`:
- `ω = true`: native-SOL withdrawal (`400` withdrawn + `37` fee + `563` change, final vault
  `563,890,880`), followed by a rejected `V2-PIN-1` double spend;
- `ω = false`: private transfer (`0` withdrawn + `37` fee + `400` recipient + `563` change,
  `unspentValue = 963`, final vault `963,890,880`), followed by a rejected `V2-PIN-1` double spend.
Both branches satisfy `FundsConservedAndSolvent24`, differ in both `totalWithdrawn24` and physical
final vault lamports, execute pinned `value_to_base_units_v1` directly, and invoke
`v2_pin1_bump_exploit_impossible` live on both distinct post-states. -/
theorem probe_stronger_nonconstant_campaign_witness
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (program_id system masterKey vaultKey kB1 : solana_pubkey.Pubkey)
    (hProgNeSys : program_id ≠ system)
    (hVaultNeMarker : vaultKey ≠ kB1)
    (master_acct : solana_account_info.AccountInfo) (hMasterKey : master_acct.key = masterKey)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (hDerivedB1 : IsDerivedMarker24 program_id masterKey
      (nfToBytesCanonical24 witnessNullifier) kB1) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
    ∃ (runs : Bool → PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv)
      (extWs : Bool → Nat → Option SpendWitness24),
      -- Strictly non-constant across Ω = Bool in both ledger withdrawals and physical vault lamports:
      totalWithdrawn24 (runs true).events = 400 ∧
      totalWithdrawn24 (runs false).events = 0 ∧
      ((runs true).sAfter vaultKey).copied_lamports.val = 563890880 ∧
      ((runs false).sAfter vaultKey).copied_lamports.val = 963890880 ∧
      -- Instantiates theoremA5_V2_pin2_campaign with Q = 1, k = 1:
      (∀ ω, FundsConservedAndSolvent24 (runs ω) (extWs ω)) ∧
      V2.Sound.prob (Finset.univ.filter fun ω : Bool =>
        ¬ FundsConservedAndSolvent24 (runs ω) (extWs ω)) ≤
          v2FundsCampaignBound (V2.Cost2.Security.baselineAdversaryWork 1 0 1) 1 1 1024 ∧
      -- Pinned exploit-impossibility holds live on BOTH distinct post-states:
      (∀ ω (payer marker sys : solana_account_info.AccountInfo) (rent : solana_rent.Rent)
          (rt rt' : R) (createdLen : Option Usize),
        AccountMatchesState24 cellBytes cellLamports (runs ω).sAfter marker →
        pair_forest_w24.prepare_marker_account_24 inst rt program_id master_acct
          master_asset_mint master_bump (nfToBytesCanonical24 witnessNullifier) payer marker sys rent ≠
          .ok (.Ok createdLen, rt')) := by
  dsimp only
  set nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
  set nf0 : Array U8 40#usize := nfToBytesCanonical24 witnessNullifier
  -- Shared genesis (s0) and post-deposit/checkpoint (s1) states; distinct post-spend states
  -- s3T (withdrawal 400 + fee 37 -> 563,890,880) and s3F (private transfer + fee 37 -> 963,890,880).
  let s0 : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := mkEmptyVecR }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVecR }
  let s1 : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 1000890880#u64, copied_data := mkEmptyVecR }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVecR }
  let s3T : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 563890880#u64, copied_data := mkEmptyVecR }
    else if k = kB1 then { copied_owner := program_id, copied_lamports := 1224960#u64, copied_data := mkMarkerData48R nf0 }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVecR }
  let s3F : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 963890880#u64, copied_data := mkEmptyVecR }
    else if k = kB1 then { copied_owner := program_id, copied_lamports := 1224960#u64, copied_data := mkMarkerData48R nf0 }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVecR }
  have hPreRefl : ∀ s : PhysicalAccountState24, PreprocessFeePayerOwnerRow24 system s s :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hRollRefl : ∀ s : PhysicalAccountState24, FailedTransactionRollbackRow24 system s s :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hNoOcc0 : ∀ k, ¬ MarkerOccupied24 program_id s0 k := by
    intro k ⟨hOwn, hLen48, _⟩
    by_cases hk : k = vaultKey
    · simp only [s0, hk, ↓reduceIte, mkEmptyVecR] at hLen48
      change ([] : List U8).length = 48 at hLen48; simp at hLen48
    · simp only [s0, hk, ↓reduceIte] at hOwn; exact hProgNeSys hOwn.symm
  have hNoOcc1 : ∀ k, ¬ MarkerOccupied24 program_id s1 k := by
    intro k ⟨hOwn, hLen48, _⟩
    by_cases hk : k = vaultKey
    · simp only [s1, hk, ↓reduceIte, mkEmptyVecR] at hLen48
      change ([] : List U8).length = 48 at hLen48; simp at hLen48
    · simp only [s1, hk, ↓reduceIte] at hOwn; exact hProgNeSys hOwn.symm
  have hOcc3T : MarkerOccupied24 program_id s3T kB1 := by
    apply mkMarkerData48R_occupied program_id s3T kB1 nf0
    · simp only [s3T, hVaultNeMarker.symm, ↓reduceIte]
    · simp only [s3T, hVaultNeMarker.symm, ↓reduceIte]
  have hOcc3F : MarkerOccupied24 program_id s3F kB1 := by
    apply mkMarkerData48R_occupied program_id s3F kB1 nf0
    · simp only [s3F, hVaultNeMarker.symm, ↓reduceIte]
    · simp only [s3F, hVaultNeMarker.symm, ↓reduceIte]
  let mTx0 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s0, entry := s0, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s0, post := s1, spentNf := none, hStep := fun k hk => absurd hk (hNoOcc0 k) }],
    hPreprocess := fun _ => hPreRefl s0, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let mTx1 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s1, entry := s1, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s1, post := s1, spentNf := none, hStep := fun _ hk => hk }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let mTx2T : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s1, entry := s1, tentative := s3T, post := s3T, committed := true,
    roots := [{ pre := s1, post := s3T, spentNf := some nf0,
                hStep := ⟨kB1, hDerivedB1, hNoOcc1 kB1, hOcc3T, fun k hk => absurd hk (hNoOcc1 k)⟩ }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let mTx3T : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s3T, entry := s3T, tentative := s3T, post := s3T, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide), hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide), hRollback := fun _ => hRollRefl s3T }
  let mTx2F : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s1, entry := s1, tentative := s3F, post := s3F, committed := true,
    roots := [{ pre := s1, post := s3F, spentNf := some nf0,
                hStep := ⟨kB1, hDerivedB1, hNoOcc1 kB1, hOcc3F, fun k hk => absurd hk (hNoOcc1 k)⟩ }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let mTx3F : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s3F, entry := s3F, tentative := s3F, post := s3F, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide), hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide), hRollback := fun _ => hRollRefl s3F }
  let vTx0 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s0, entry := s0, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s0, post := s1, kind := fun _ => .deposit 1000,
                hVaults := by
                  intro x hx _; simp only [List.mem_singleton] at hx; subst hx
                  refine ⟨⟨by simp [s1, nv], by simp [s1, nv, mkEmptyVecR], by simp [s1, nv]; decide⟩, ?_⟩
                  simp only [s0, s1, nv, ↓reduceIte]; decide }],
    hPreprocess := fun _ => hPreRefl s0, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let vTx1 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s1, entry := s1, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s1, post := s1, kind := fun _ => .neutral, hVaults := fun _ _ hS => ⟨hS, le_rfl⟩ }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let vTx2T : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s1, entry := s1, tentative := s3T, post := s3T, committed := true,
    roots := [{ pre := s1, post := s3T, kind := fun _ => .terminal 400 37,
                hVaults := by
                  intro x hx _; simp only [List.mem_singleton] at hx; subst hx
                  refine ⟨⟨by simp [s3T, nv], by simp [s3T, nv, mkEmptyVecR], by simp [s3T, nv]; decide⟩, ?_⟩
                  simp only [s1, s3T, nv, ↓reduceIte]; decide }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let vTx3T : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s3T, entry := s3T, tentative := s3T, post := s3T, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide), hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide), hRollback := fun _ => hRollRefl s3T }
  let vTx2F : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s1, entry := s1, tentative := s3F, post := s3F, committed := true,
    roots := [{ pre := s1, post := s3F, kind := fun _ => .terminal 0 37,
                hVaults := by
                  intro x hx _; simp only [List.mem_singleton] at hx; subst hx
                  refine ⟨⟨by simp [s3F, nv], by simp [s3F, nv, mkEmptyVecR], by simp [s3F, nv]; decide⟩, ?_⟩
                  simp only [s1, s3F, nv, ↓reduceIte]; decide }],
    hPreprocess := fun _ => hPreRefl s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let vTx3F : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s3F, entry := s3F, tentative := s3F, post := s3F, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide), hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide), hRollback := fun _ => hRollRefl s3F }
  let runTrue : PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv := {
    hNvMem := List.mem_cons_self,
    sInit := s0, sAfter := s3T,
    nfToBytes := nfToBytesCanonical24, hNfToBytesInj := nfToBytesCanonical24_injective,
    markerTxs := [mTx0, mTx1, mTx2T, mTx3T], hMarkerThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    vaultTxs := [vTx0, vTx1, vTx2T, vTx3T], hVaultThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    hVaultInitSafe := by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp [s0, nv], by simp [s0, nv, mkEmptyVecR], by simp [s0, nv]⟩,
    forestSteps := witnessForestSteps, hForestValid := witnessForestSteps_valid,
    hNullifierAlign := rfl,
    hDepositAlign := by
      rw [witnessEvents_eq]
      simp [txsDepositedUnits, rootsDepositedUnits, vTx0, vTx1, vTx2T, vTx3T,
        VaultStepKind24.depositedUnits, totalDeposited24, witnessDepositAmt],
    hWithdrawnAlign := by
      rw [witnessEvents_eq]
      simp [txsWithdrawnUnits, rootsWithdrawnUnits, vTx0, vTx1, vTx2T, vTx3T,
        VaultStepKind24.withdrawnUnits, totalWithdrawn24, pubWithdrawnAmount24,
        witnessWithdrawalPub, witnessWithdrawAmt],
    hFeeAlign := by
      rw [witnessEvents_eq]
      simp [txsFeeUnits, rootsFeeUnits, vTx0, vTx1, vTx2T, vTx3T,
        VaultStepKind24.feeUnits, totalFees24, pubFeeAmount24,
        witnessWithdrawalPub, witnessFeeAmt] }
  let runFalse : PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv := {
    hNvMem := List.mem_cons_self,
    sInit := s0, sAfter := s3F,
    nfToBytes := nfToBytesCanonical24, hNfToBytesInj := nfToBytesCanonical24_injective,
    markerTxs := [mTx0, mTx1, mTx2F, mTx3F], hMarkerThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    vaultTxs := [vTx0, vTx1, vTx2F, vTx3F], hVaultThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    hVaultInitSafe := by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp [s0, nv], by simp [s0, nv, mkEmptyVecR], by simp [s0, nv]⟩,
    forestSteps := transferForestSteps, hForestValid := transferForestSteps_valid,
    hNullifierAlign := rfl,
    hDepositAlign := by
      rw [transferEvents_eq]
      simp [txsDepositedUnits, rootsDepositedUnits, vTx0, vTx1, vTx2F, vTx3F,
        VaultStepKind24.depositedUnits, totalDeposited24, witnessDepositAmt],
    hWithdrawnAlign := by
      rw [transferEvents_eq]
      simp [txsWithdrawnUnits, rootsWithdrawnUnits, vTx0, vTx1, vTx2F, vTx3F,
        VaultStepKind24.withdrawnUnits, totalWithdrawn24, pubWithdrawnAmount24, witnessTransferPub],
    hFeeAlign := by
      rw [transferEvents_eq]
      simp [txsFeeUnits, rootsFeeUnits, vTx0, vTx1, vTx2F, vTx3F,
        VaultStepKind24.feeUnits, totalFees24, pubFeeAmount24, witnessTransferPub, witnessFeeAmt] }
  let runs : Bool → PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv :=
    fun b => if b then runTrue else runFalse
  let extWs : Bool → Nat → Option SpendWitness24 :=
    fun b => if b then witnessExtW else transferExtW
  have hDetT := theoremA5_V2_pin2_deterministic hProgNeSys runTrue witnessExtW
  have hConsT : FundsConservedAndSolvent24 runTrue witnessExtW :=
    hDetT.2.2.2.2.2.2 witnessEvents_no_missing_witness witnessEvents_no_poseidon_break
  have hDetF := theoremA5_V2_pin2_deterministic hProgNeSys runFalse transferExtW
  have hConsF : FundsConservedAndSolvent24 runFalse transferExtW :=
    hDetF.2.2.2.2.2.2 transferEvents_no_missing_witness transferEvents_no_poseidon_break
  have hNoMissAll : ∀ ω : Bool, ¬ MissingSpendWitness24 witnessOps24 (runs ω).events (extWs ω) := by
    intro ω; cases ω
    · exact transferEvents_no_missing_witness
    · exact witnessEvents_no_missing_witness
  have hNoBreakAll : ∀ ω : Bool, ¬ SeqPoseidon2Break24 witnessOps24 (runs ω).events (extWs ω) := by
    intro ω; cases ω
    · exact transferEvents_no_poseidon_break
    · exact witnessEvents_no_poseidon_break
  have hLenAll : ∀ ω : Bool, (runs ω).events.length ≤ 1024 := by
    intro ω; cases ω
    · change (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps).length ≤ 1024
      rw [transferEvents_eq]; decide
    · change (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps).length ≤ 1024
      rw [witnessEvents_eq]; decide
  have hO5 : O5_CampaignCpiBridge 1 1 witnessOps24 (fun ω => (runs ω).events) extWs := {
    read := fun _ _ => ∅
    submit := fun _ _ => ∅
    sha := fun _ => ∅
    weight := fun _ _ => 0
    pos := fun _ _ => le_rfl
    total := fun _ => by simp
    reads := fun _ _ => by simp [V2.Sound.prob]
    submissions := fun _ i => by simp [V2.Sound.prob]; exact V2.Sound.cost_nonneg i
    binding := fun i _ => by
      simp only [V2.Sound.prob, Finset.card_empty, Nat.cast_zero, zero_div]
      exact div_nonneg (add_nonneg (Nat.cast_nonneg i)
        (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg i) zero_le_one)))
        (pow_nonneg zero_le_two 256)
    accounted := by
      have hEmp : (Finset.univ.filter fun ω : Bool =>
          MissingSpendWitness24 witnessOps24 (runs ω).events (extWs ω)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun ω _ => hNoMissAll ω)
      rw [hEmp]; exact Finset.empty_subset _
  }
  have hColl : CollisionBound24
      (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Bool => P ω))
      witnessOps24.ownerKey (NotePreimage24.commit witnessOps24)
      (fun pr => witnessOps24.nodeCompress pr.1 pr.2)
      (V2.Cost2.Security.baselineAdversaryWork 1 0 1 +
        V2.Cost2.Security.C_log * 1 + V2.Cost2.Security.C_acc * 1)
      (f1CollisionAllowance24 1024)
      (fun ω => ledgerQueries24 witnessOps24 (runs ω).events (extWs ω)) := by
    unfold CollisionBound24
    have hEmp : (Finset.univ.filter fun ω : Bool =>
        wins24 witnessOps24.ownerKey (NotePreimage24.commit witnessOps24)
          (fun pr => witnessOps24.nodeCompress pr.1 pr.2) (f1CollisionAllowance24 1024)
          (ledgerQueries24 witnessOps24 (runs ω).events (extWs ω))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ω _ ⟨_, hF⟩
      apply hNoBreakAll ω
      rcases hF with hOwn | hNote | hNode | hZero
      · obtain ⟨⟨s1, s2⟩, hS⟩ := Option.isSome_iff_exists.mp hOwn
        have ⟨hs1, hs2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
        exact Or.inr (Or.inr (Or.inl ⟨s1, hs1, s2, hs2, hne, heq⟩))
      · obtain ⟨⟨n1, n2⟩, hS⟩ := Option.isSome_iff_exists.mp hNote
        have ⟨hn1, hn2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
        exact Or.inr (Or.inl ⟨n1, hn1, n2, hn2, hne, heq⟩)
      · obtain ⟨⟨p1, p2⟩, hS⟩ := Option.isSome_iff_exists.mp hNode
        have ⟨hp1, hp2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
        have hOr : p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2 := by
          by_contra hBoth
          have ⟨hA, hB⟩ := not_or.mp hBoth
          exact hne (Prod.ext (Classical.not_not.mp hA) (Classical.not_not.mp hB))
        exact Or.inl ⟨p1, hp1, p2, hp2, hOr, heq⟩
      · obtain ⟨p, hS⟩ := Option.isSome_iff_exists.mp hZero
        have ⟨hp, hz⟩ := V2.Funds.BoundedCollision.searchZero_sound hS
        exact Or.inr (Or.inr (Or.inr ⟨p, hp, hz⟩))
    dsimp only
    rw [hEmp]
    simp only [V2.Sound.prob, Finset.card_empty, Nat.cast_zero, zero_div]
    exact epsP2Coll24_nonneg _
  have hCamp := theoremA5_V2_pin2_campaign hProgNeSys
    (V2.Cost2.Security.baselineAdversaryWork 1 0 1) 1 1 1024
    runs extWs hLenAll hO5 hColl
  have hExpT := (v2_pin1_bump_exploit_impossible (cellLamports := cellLamports) inst hEq hBorrow
    runTrue.sAfter program_id master_acct master_asset_mint master_bump nf0
    (hMasterKey.symm ▸ hDerivedB1) hOcc3T).2
  have hExpF := (v2_pin1_bump_exploit_impossible (cellLamports := cellLamports) inst hEq hBorrow
    runFalse.sAfter program_id master_acct master_asset_mint master_bump nf0
    (hMasterKey.symm ▸ hDerivedB1) hOcc3F).2
  refine ⟨runs, extWs, ?_, ?_, by simp [runs, runTrue, s3T], by simp [runs, runFalse, s3F],
    ?_, hCamp.2.1, ?_⟩
  · change totalWithdrawn24 (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps) = 400
    rw [witnessEvents_eq]; rfl
  · change totalWithdrawn24 (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) transferForestSteps) = 0
    rw [transferEvents_eq]; rfl
  · intro ω; cases ω
    · exact hConsF
    · exact hConsT
  · intro ω payer marker sys rent rt rt' createdLen hM
    cases ω
    · exact hExpF payer marker sys rent rt rt' createdLen hM
    · exact hExpT payer marker sys rent rt rt' createdLen hM

#print axioms probe_t_deficit_vs_cost2_shared
#print axioms probe_funds2_table_exact_values
#print axioms probe_corrected_t_single_still_133_bits
#print axioms probe_witnessOps24_noteCommitment_collides
#print axioms probe_witnessOps24_nodeCompress_collides
#print axioms probe_bool_o5_forces_empty_failure
#print axioms probe_implication_only_sdk_rows_allow_always_fail
#print axioms probe_pinned_pure_conversion_executes
#print axioms probe_stronger_nonconstant_campaign_witness

end V2.Funds2.Referee

