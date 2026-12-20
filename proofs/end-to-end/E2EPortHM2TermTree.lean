import E2EPortHM2PrefixS
import E2EPortHM2Prefix
import E2EPortHM2TermShape

/-!
# E2EPortHM2TermTree: `terminal_preserves_tree_invS` with the zero-assign row

Row version of `terminal_preserves_tree_invS` (`E2EPortH2Tree`): `zeroAssign` is replaced by `hZ`/`hOk` on the `Entry` log of `runS`;
the stage rows come from `E2EPortHM2Prefix(S)` prefixes and `zeroAssignCpiLog_append`.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2.TT
open AspisE2E.LeafProvenance AspisE2E.LeafProvenance.PortS AspisE2E.LeafTreeCore AspisE2E.LeafTreeCore.PortS AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.CheckpointRoots.PortS AspisE2E.PoolDispatch32 AspisE2E.PoolDispatch32.PortS AspisE2E.ForestBase.PortS AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS
variable {sp : TerminalSpec}

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:1054-1189 (AspisE2E.LeafProvenance.verifyTrace_extract_authenticated)
/-- Extract `result`, `nextLane`, `next_pair_forest_lane_v1`, and `encode_lane_from_authenticated_result_v1`
from `verifyTrace` (both `none` and `some index` checkpoint branches)! -/
theorem verifyTrace_extract_authenticatedS {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hVer : verifyTraceS (sp := sp) pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
      (nextLane : Lane12),
      pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok result ∧
      pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok nextLane) ∧
      pair_forest.encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok verified.next_lane_image) := by
  have hNextBox : ∀ (res : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
      (img : Array U8 768#usize),
      pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) →
      ∃ nextLane,
        pair_forest.next_pair_forest_lane_v1 inputs.lane res = .ok (.Ok nextLane) ∧
        pair_forest.encode_lane_from_authenticated_result_v1 nextLane = .ok (.Ok img) := by
    intro res img hB
    unfold pair_forest.next_lane_image_box_v1 at hB
    obtain ⟨r1, hr1, hB⟩ := bind_ok_inv _ _ _ hB
    obtain ⟨cf1, hcf1, hB⟩ := bind_ok_inv _ _ _ hB
    cases cf1 with | Break e => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue nl =>
    have hNL : pair_forest.next_pair_forest_lane_v1 inputs.lane res = .ok (.Ok nl) := by
      rw [← try_branch_continue_inv r1 nl hcf1]; exact hr1
    obtain ⟨r2, hr2, hB⟩ := bind_ok_inv _ _ _ hB
    obtain ⟨cf2, hcf2, hB⟩ := bind_ok_inv _ _ _ hB
    cases cf2 with | Break e => exact False.elim (from_residual_not_ok _ _ _ hB) | Continue out =>
    have hOutEq := core.result.Result.Ok.inj (Result.ok_injective hB); subst hOutEq
    have hEnc : pair_forest.encode_lane_from_authenticated_result_v1 nl = .ok (.Ok out) := by
      rw [← try_branch_continue_inv r2 out hcf2]; exact hr2
    exact ⟨nl, hNL, hEnc⟩
  unfold verifyTraceS at hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', _, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hVEq := core.result.Result.Ok.inj (Prod.mk.inj hP).1
            subst hVEq
            obtain ⟨nl, hNL, hEnc⟩ := hNextBox res img hImgBox
            exact ⟨res, nl, hRes, hNL, hEnc⟩
  | some idx =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', _, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hVEq := core.result.Result.Ok.inj (Prod.mk.inj hP).1
            subst hVEq
            obtain ⟨nl, hNL, hEnc⟩ := hNextBox res img hImgBox
            exact ⟨res, nl, hRes, hNL, hEnc⟩

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3140-3186 (AspisE2E.LeafProvenance.foreign_settle_spl)
private theorem foreign_settle_spl {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maSettle : solana_account_info.AccountInfo)
    (start : Usize) (sp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokEq : sp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start (some (.Spl sp)) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨⟨r0, _⟩, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hSettle)).1
  | Ok infos =>
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨⟨r1, ⟨s1, l1⟩⟩, hInv, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    simp only [logged] at hInv
    obtain ⟨⟨r1', s1'⟩, _, hInvEq⟩ := bind_ok_inv _ _ _ hInv
    have hInvP := Prod.mk.inj (Result.ok_injective hInvEq)
    have hL1Eq : l1 = [CallRecord.invoke_signed_copy_two_v1 r s1' sp.instruction _ _ 0#usize 2#usize r1'] :=
      (Prod.mk.inj hInvP.2).2.symm
    obtain ⟨cf1, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    cases cf1 with
    | Break _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm
    | Continue _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3188-3246 (AspisE2E.LeafProvenance.foreign_settle_withdrawal)
private theorem foreign_settle_withdrawal {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maPlan maSettle : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (isNative : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (hPlan : pair_forest.plan_terminal_withdrawal_v1 pool accounts maPlan master req start hints isNative rent = .ok (.Ok plan))
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start plan =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  cases plan with
  | none =>
    unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
    have hP := Prod.mk.inj (Result.ok_injective hSettle)
    have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
    subst hEmpty; intro _ h; cases h
  | some tw =>
    cases tw with
    | Native np =>
      unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
      subst hEmpty; intro _ h; cases h
    | Spl sp =>
      have hNotNative : isNative = false := by
        cases isNative with
        | false => rfl
        | true =>
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlan
          cases hp : req.public with
          | PrivateTransfer _ => rw [hp] at hPlan; simp at hPlan
          | Withdrawal _ =>
            rw [hp] at hPlan; simp only [↓reduceIte] at hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨rN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨cfN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases cfN with
            | Break res => exact False.elim (from_residual_not_ok _ res _ hPlan)
            | Continue _ => dsimp only at hPlan; cases Result.ok_injective hPlan
      subst hNotNative
      obtain ⟨_, _, _, _, _, hTC, _⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8 eqRow metas pool accounts maPlan master req start hints rent sp hPlan
      have hTokEq : sp.instruction.program_id = token := Result.ok_injective (hTC.1.symm.trans tokenId)
      exact foreign_settle_spl pool token hPoolNeTok inst accounts maSettle start sp hTokEq r s post hSettle

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3248-3305 (AspisE2E.LeafProvenance.plan_terminal_fee_spl_program_id)
private theorem plan_terminal_fee_spl_program_id
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ma : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts ma master req start hints withdrawal false rent =
      .ok (.Ok (.Spl raw))) :
    raw.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨feeAmt, payout⟩, _, h⟩ := bind_ok_inv _ _ _ h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with
  | Break res => exact False.elim (from_residual_not_ok _ res _ h)
  | Continue _ =>
    dsimp only at h
    obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res _ h)
    | Continue val =>
      dsimp only at h
      have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
      cases hOk
      have hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool ma.key master.identity s5 p feeAmt (some vbhv) =
          .ok (.Ok raw) := by
        rw [← try_branch_continue_inv r1 raw hcf1]; exact hr1
      obtain ⟨_, _, _, _, _, _, _, hTC⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8 eqRow metas pool ma.key p master.identity s5 feeAmt (some vbhv) raw hPlan
      exact Result.ok_injective (hTC.1.symm.trans tokenId)

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3307-3337 (AspisE2E.LeafProvenance.foreign_settle_fee)
private theorem foreign_settle_fee {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (ma : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : fp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hFee : pair_forest.settle_terminal_fee_v1 (logged inst) (r, []) accounts ma start withdrawal (.Spl fp) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_fee_v1 at hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨s5, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  exact foreign_settle_spl pool token hPoolNeTok inst s5 ma 0#usize fp hTokProg r s post hFee

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3339-3363 (AspisE2E.LeafProvenance.logged_seed_calls_foreign)
private theorem logged_seed_calls_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (r s : R) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord R))
    (h : LoggedSeedCalls inst payer account base system seed size owner seeds r copy s calls) :
    ∀ c ∈ calls, (instruction c).program_id ≠ pool := by
  cases h with
  | create _ _ _ ix hB _ =>
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact system_built_ne_pool builders pool hPoolNeSys ix (SystemBuilt.createSeed _ _ _ _ _ _ _ hB)
  | allocate _ _ _ ixAl ixAs hAl hAs _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)
  | fundAllocate _ _ _ _ _ ixTr ixAl ixAs hTr hAl hAs _ _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixTr (SystemBuilt.transfer _ _ _ hTr)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)

-- source proofs/end-to-end/E2ELeafProvenanceInvariant.lean:3365-4140 (AspisE2E.LeafProvenance.terminal_preserves_tree_inv)
/-- **Handler 4 (`ASQ8` `terminal`, PrivateTransfer & Withdrawal, SPL & native)**:
(A) Every accepted terminal anchor root targeting `master` equals `snap.globalRoot` of an earlier
    `snap ∈ snapshots` (whose leaves all came from earlier deposit/terminal events in `events`), AND
(B) Advances `PoolTreeStateInv` by appending `terminalOutputPairDigest inputs.request` to
    `laneLeaves output_lane` (and recording `.terminalTransfer` or `.terminalWithdrawal`) when
    targeting `master`, or preserves `PoolTreeStateInv` unchanged when targeting another Pool! -/
theorem terminal_preserves_tree_invS_row_lane
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : VRBoundary sp.vr invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hRootEq : root = .call ix infos sg b a ok body)
    (hProg : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (clock : solana_clock.Clock) (slot : U64) (rent : solana_rent.Rent)
    (hClock : env.clock = .ok (.Ok clock))
    (hRent : env.rent = .ok (.Ok rent))
    (hAccEq : accounts = infos) (hDataEq : data = ix.data.slice) (hSlotEq : slot = clock.slot)
    (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : runS (sp := sp) solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminalS (sp := sp) solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (hAppendSound : TerminalRootAppendSoundS (sp := sp) env pool masterBytes root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.TerminalInputsV1) (hLt : inputs.output_lane.val < 8),
          pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          terminalPoolBytes inputs.request = masterBytes ∧
          ((∃ pub, inputs.request.public = .PrivateTransfer pub ∧
              ev = .terminalTransfer ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.recipient_commitment pub.change_commitment) rfl) ∨
           (∃ pub, inputs.request.public = .Withdrawal pub ∧
              ev = .terminalWithdrawal ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.change_commitment zeroDigest) rfl))) ∧
      (∃ a0, Slice.index_usize accounts 0#usize = .ok a0 ∧
        (newEvents.length = 1 ↔ a0.key = master)) ∧
      AspisE2E.LeafProvenance.LaneHistoryStep laneLeaves nextLeaves newEvents ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  -- Part A: Anchor-root lookup in `snapshots`
  have hAnchor : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request := by
    intro inputs hLoad hTarget
    obtain ⟨_, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
      terminal_load_anchor_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
    rw [hTarget] at hCkDec
    obtain ⟨snap, hMem, hR, hS⟩ := hInv.checkpointsBacked ca.key inputs.checkpoint hCkDec
    exact ⟨snap, hMem, hR.symm.trans hRootEq, hS.symm.trans hSeqEq⟩
  refine ⟨hAnchor, ?_⟩
  -- Part B: Unpack `terminal_source_stages`
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  have hSrc0 := hSrc
  unfold runS at hSrc
  obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hSrc⟩ := bind_ok_inv _ _ _ hSrc
  have hP := Prod.mk.inj (Result.ok_injective hSrc)
  have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
  have hLogEq : lOut = log := hP.2
  subst hAnsOk; subst lOut
  obtain ⟨inputs, layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, settleMaster, markerImg,
    l1, l2, l3, l4, hload, hp, hv, hs, hf, hw⟩ :=
    (terminal_source_stagesS (sp := sp)) solana pool accounts data slot rent r0 sOut hostOut log hTerm
  -- Stages 1–4: foreign CPIs + read-only `verifier_fold` preserve `PoolTreeStateInv`!
  have hp0 := hp
  unfold prepareTrace at hp
  obtain ⟨pre, hprep, hl1⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hp
  simp only [List.nil_append] at hl1
  obtain ⟨mstAcc, isNative, mkAcc, payerAcc, sysAcc, plannedMk, _, _, hMkIdx, _, _, hPlanW, hMakeMk⟩ :=
    prepare_terminal_creation_exact (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created hprep
  have hP12 : l1 <+: l2 := verifyTraceS_prefixS (List.prefix_refl _) hv
  have hP23 : l2 <+: l3 := by
    unfold settleTrace at hs
    exact collectPool_prefix (List.prefix_refl _) hs
  have hP34 : l3 <+: l4 := by
    cases hfp : feePlan with
    | none => rw [hfp] at hf; rw [hf.2]; try exact List.prefix_refl _
    | some ftp =>
      rw [hfp] at hf
      cases ftp with
      | Native nfp => unfold feeTrace at hf; exact collectPool_prefix (List.prefix_refl _) hf
      | Spl fp => unfold feeTrace at hf; exact collectPool_prefix (List.prefix_refl _) hf
  have hP4w : l4 <+: log := terminalWrites_prefix (List.prefix_refl _) hw
  have hP1L : l1 <+: log := hP12.trans (hP23.trans (hP34.trans hP4w))
  have hZl1 : ZeroAssignCpiLog pool u s v w root.pre l1 := zeroAssignCpiLog_ofPrefix hP1L hZ
  have hOkl1 : ∀ e ∈ l1, EntryCpiOk e := fun e he => hOk e (hP1L.subset he)
  have hPreF : ∀ e ∈ l1, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    rw [hl1]; intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    refine ⟨c, rfl, ?_⟩
    obtain ⟨_, hNoCreate | ⟨seed, copy, hSeedCall, _⟩⟩ :=
      marker_creation_result (logged solana) (r0, []) (rt1, pre) pool mstAcc mkAcc payerAcc sysAcc
        (terminalMarkerSeeds inputs) plannedMk marker rent created hMakeMk
    · have hEmpty : pre = [] := (Prod.mk.inj hNoCreate.2).2; subst hEmpty; cases hc
    · obtain ⟨calls, hPreEqCalls, hLogged⟩ :=
        seed_creation_log solana clone payerAcc mkAcc mstAcc sysAcc seed
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          pool (terminalMarkerSeeds inputs) rent (r0, []) (rt1, pre) copy hSeedCall
      simp only [List.nil_append] at hPreEqCalls
      rw [hPreEqCalls] at hc
      exact logged_seed_calls_foreign builders pool hPoolNeSys solana payerAcc mkAcc mstAcc sysAcc
        seed aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        pool (terminalMarkerSeeds inputs) r0 rt1 copy calls hLogged c hc
  have hInv1 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l1) :=
    foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame l1 root.pre hZl1 hOkl1 hPreF hInv
  have hVerEq : fold u s v w root.pre l2 = fold u s v w root.pre l1 :=
    (verifier_foldS (sp := sp)) metas invoke verifierBoundary u s v w verifierFrame
      root.pre pool accounts inputs layout slot () host1 verified l1 l2 hv
  have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l2) := by
    rw [hVerEq]; exact hInv1
  unfold settleTrace at hs
  obtain ⟨post, hSettle, hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
  have hPostF : ∀ e ∈ (post.map Entry.pool), ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, foreign_settle_withdrawal eqRow metas pool token hPoolNeTok tokenId solana accounts mstAcc settleMaster inputs.master
      inputs.request layout.token_start inputs.hints isNative rent plan hPlanW rt1 rt2 post hSettle c hc⟩
  have hP3L : l3 <+: log := hP34.trans hP4w
  have hZpost : ZeroAssignCpiLog pool u s v w (fold u s v w root.pre l2) (post.map Entry.pool) := by
    have hZl3 : ZeroAssignCpiLog pool u s v w root.pre (l2 ++ post.map Entry.pool) := by
      rw [← hl3]; exact zeroAssignCpiLog_ofPrefix hP3L hZ
    exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp hZl3).2
  have hOkpost : ∀ e ∈ post.map Entry.pool, EntryCpiOk e := fun e he =>
    hOk e (hP3L.subset (by rw [hl3]; exact List.mem_append_right _ he))
  have hInv3 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (fold u s v w root.pre l3) := by
    rw [hl3, fold_append]
    exact foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame (post.map Entry.pool) _ hZpost hOkpost hPostF hInv2
  obtain ⟨post2, hl4, hPost2F⟩ : ∃ post2 : List (CallRecord Unit),
      l4 = l3 ++ post2.map Entry.pool ∧ ∀ e ∈ (post2.map Entry.pool), ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    cases hfp : feePlan with
    | none => rw [hfp] at hf; exact ⟨[], by simp [hf.2], fun _ h => nomatch h⟩
    | some ftp =>
      cases ftp with
      | Native nfp =>
        rw [hfp] at hf; unfold feeTrace at hf
        obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        have hp2 : post2 = [] := congrArg Prod.snd (fee_settlement_native_log solana _ _ [] post2 accounts settleMaster
          layout.token_start inputs.withdrawal nfp hfs)
        subst hp2; exact ⟨[], h4, fun _ h => nomatch h⟩
      | Spl fp =>
        rw [hfp] at hf hprep
        have hn : inputs.has_fee = true := by
          by_contra hne; have hz : inputs.has_fee = false := by simpa using hne
          exact False.elim (by
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) pool accounts inputs rent
              (r0, []) (rt1, pre) layout marker plan (some (.Spl fp)) created hz hprep
            cases this)
        obtain ⟨_, raw, _, hraw, hins, _, _⟩ :=
          AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) pool
            accounts inputs rent (r0, []) (rt1, pre) layout marker plan fp created hn hprep
        have hTokProg : fp.instruction.program_id = token := by
          rw [hins]
          exact plan_terminal_fee_spl_program_id eqRow metas token tokenId pool accounts _ inputs.master
            inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hraw
        unfold feeTrace at hf
        obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        refine ⟨post2, h4, fun e he => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        exact ⟨c, rfl, foreign_settle_fee pool token hPoolNeTok solana accounts
          settleMaster layout.token_start inputs.withdrawal fp hTokProg rt2 sOut post2 hfs c hc⟩
  have hZpost2 : ZeroAssignCpiLog pool u s v w (fold u s v w root.pre l3) (post2.map Entry.pool) := by
    have hZl4 : ZeroAssignCpiLog pool u s v w root.pre (l3 ++ post2.map Entry.pool) := by
      rw [← hl4]; exact zeroAssignCpiLog_ofPrefix hP4w hZ
    exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp hZl4).2
  have hOkpost2 : ∀ e ∈ post2.map Entry.pool, EntryCpiOk e := fun e he =>
    hOk e (hP4w.subset (by rw [hl4]; exact List.mem_append_right _ he))
  let st4 := fold u s v w root.pre l4
  have hInv4 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st4 := by
    rw [show st4 = fold u s v w root.pre l4 from rfl, hl4, fold_append]
    exact foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame (post2.map Entry.pool) _ hZpost2 hOkpost2 hPost2F hInv3
  -- Pool-owned accounts at `root.pre` keep their exact `(owner, data)` across `l4`!
  have hPoolKeyStable4 : ∀ k, (root.pre k).copied_owner = pool →
      (st4 k).copied_owner = pool ∧ (st4 k).copied_data = (root.pre k).copied_data := by
    intro k hkO
    have hStepList : ∀ (es : List (Entry Unit)) (st : PhysicalAccountState),
        ZeroAssignCpiLog pool u s v w st es → (∀ e ∈ es, EntryCpiOk e) →
        (∀ e ∈ es, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool) →
        (st k).copied_owner = pool →
        (fold u s v w st es k).copied_owner = pool ∧ (fold u s v w st es k).copied_data = (st k).copied_data :=
      fun es st hZe hOke hF hO => (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame st es k hZe hOke
        (fun e he => by obtain ⟨c, rfl, hNe⟩ := hF e he; exact hNe)).1 hO
    have h1 := hStepList l1 root.pre hZl1 hOkl1 hPreF hkO
    have h2 : (fold u s v w root.pre l2 k).copied_owner = pool ∧ (fold u s v w root.pre l2 k).copied_data = (root.pre k).copied_data := by
      rw [hVerEq]; exact h1
    have h3 : (fold u s v w root.pre l3 k).copied_owner = pool ∧ (fold u s v w root.pre l3 k).copied_data = (root.pre k).copied_data := by
      rw [hl3, fold_append]
      have p3 := hStepList (post.map Entry.pool) _ hZpost hOkpost hPostF h2.1
      exact ⟨p3.1, p3.2.trans h2.2⟩
    rw [show st4 = fold u s v w root.pre l4 from rfl, hl4, fold_append]
    have p4 := hStepList (post2.map Entry.pool) _ hZpost2 hOkpost2 hPost2F h3.1
    exact ⟨p4.1, p4.2.trans h3.2⟩
  -- Stage 5: Extract lane, layout page, marker safety, and `terminalWrites`!
  obtain ⟨a0, a1, a2, maBytes, hA0, hA1, hA2, hToB, hOutLt, hLaneDec, hLaneHdr, hPoolBytesEq⟩ :=
    terminal_load_lane_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hload
  obtain ⟨result, nextLane, hResAuth, hNextLane, hEncAuth⟩ :=
    (verifyTrace_extract_authenticatedS (sp := sp)) pool accounts inputs layout slot verified host1 l1 l2 hv
  obtain ⟨isNat', _, hLayout⟩ :=
    prepare_layout_call (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created hprep
  obtain ⟨hLayoutGen, hLayoutSame, hLayoutRoll⟩ :=
    spend_layout_page_owner_and_len eqRow cellBytes carried root.pre pool accounts inputs.lane
      inputs.withdrawal inputs.has_fee isNat' inputs.hints layout hEntryOwner hEntryData hLayout
  -- Peel `terminalWrites`
  unfold terminalWrites at hw
  obtain ⟨aiLane, hAiLane, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hPageWrite, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨aiPage, hAiPage, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨aiMk, hAiMk, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨rL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL0 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len0 =>
  dsimp only at hw
  obtain ⟨rL1, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL1 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len1 =>
  dsimp only at hw
  obtain ⟨rL2, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases rL2 with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok len2 =>
  dsimp only at hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨laneLen, hLaneLen, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨b0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨b1, hFits1, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨b2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
  cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | true =>
  simp only [↓reduceIte] at hw
  obtain ⟨sLane, hSLane, hw⟩ := trace_lift_inv _ _ _ _ hw
  unfold AspisRefine.Pool.Combined30.write at hw
  obtain ⟨rLaneWr, hLaneWr, hw⟩ := trace_emit_inv _ _ _ _ _ hw
  cases rLaneWr with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok _ =>
  dsimp only at hw
  obtain ⟨rPageWr, lAfterPage, hRW, hw⟩ := trace_bind_inv _ _ _ _ hw
  cases rPageWr with | Err _ => dsimp only at hw; cases (trace_pure_ok_inv _ _ _ _ hw).1 | Ok _ =>
  dsimp only at hw
  obtain ⟨sMk, hSMk, hw⟩ := trace_lift_inv _ _ _ _ hw
  obtain ⟨hMkWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hw
  have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans LeafTreeCore.lane_bytes_const_768)
  have hSLaneEq : sLane = Array.to_slice verified.next_lane_image := (Result.ok_injective hSLane).symm
  have hSMkEq : sMk = Array.to_slice markerImg := (Result.ok_injective hSMk).symm
  have hAiLaneEq : aiLane = a2 := Result.ok_injective (hAiLane.symm.trans hA2)
  subst hL768; subst hSLaneEq; subst hSMkEq; subst aiLane
  -- Marker safety & byte 2 = 78 (`'N'`)!
  have hMarkerSliceEq : Array.to_slice markerImg = Array.to_slice marker.encoded_marker := by
    have hLastOfTW : ∀ {img' : Array U8 208#usize} {base : List (Entry Unit)},
        terminalWrites accounts layout inputs.lane verified img' created base = .ok (.Ok (), log) →
        ∃ pref', log = pref' ++ [Entry.WRITE aiMk 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice img') (.Ok ())] := by
      intro img' base htw'
      unfold terminalWrites at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨⟨_, _, _⟩, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨aiMk', hAiMk', htw'⟩ := trace_lift_inv _ _ _ _ htw'
      have hSameMk : aiMk' = aiMk := Result.ok_injective (hAiMk'.symm.trans hAiMk); subst aiMk'
      obtain ⟨rL0, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL0 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rL1, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL1 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rL2, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases rL2 with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨b0, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨b1, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      obtain ⟨b2, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at htw'; obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | true =>
      simp only [↓reduceIte] at htw'
      obtain ⟨_, _, htw'⟩ := trace_lift_inv _ _ _ _ htw'
      unfold AspisRefine.Pool.Combined30.write at htw'
      obtain ⟨rLW, _, htw'⟩ := trace_emit_inv _ _ _ _ _ htw'
      cases rLW with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨rPW, lAP', _, htw'⟩ := trace_bind_inv _ _ _ _ htw'
      cases rPW with | Err _ => dsimp only at htw'; cases (trace_pure_ok_inv _ _ _ _ htw').1 | Ok _ =>
      dsimp only at htw'
      obtain ⟨sMk', hSMk', htw'⟩ := trace_lift_inv _ _ _ _ htw'
      have hSMk'Eq : sMk' = Array.to_slice img' := (Result.ok_injective hSMk').symm; subst sMk'
      obtain ⟨_, hLog'⟩ := trace_emit_end _ _ _ _ _ htw'
      exact ⟨lAP', hLog'⟩
    have hTWReal : ∃ base, terminalWrites accounts layout inputs.lane verified marker.encoded_marker created base = .ok (.Ok (), log) := by
      unfold terminalTraceS at hTerm
      obtain ⟨rLd', hrLd', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
      have hLdSame : rLd' = .Ok inputs := Result.ok_injective (hrLd'.symm.trans hload)
      subst hLdSame; dsimp only at hTerm
      obtain ⟨⟨r1', rt1'⟩, l1', hp', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      have hpEq := Prod.mk.inj (Result.ok_injective (hp'.symm.trans (by unfold prepareTrace; exact hp)))
      have hP1Eq := (Prod.mk.inj hpEq.1).1
      subst hP1Eq; dsimp only at hTerm
      obtain ⟨⟨r2', h1'⟩, l2', hv', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      have hvEq := Prod.mk.inj (Result.ok_injective (hv'.symm.trans (by rw [hpEq.2]; exact hv)))
      have hV1Eq := (Prod.mk.inj hvEq.1).1
      subst hV1Eq; dsimp only at hTerm
      obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
      obtain ⟨⟨r3', rt2'⟩, l3', _, hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
      cases r3' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
      dsimp only at hTerm
      cases feePlan with
      | none =>
        dsimp only at hTerm
        obtain ⟨img', hImg', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        have hImgEq : img' = marker.encoded_marker := (Result.ok_injective hImg').symm; subst img'
        obtain ⟨rW', lW', hTW', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
        cases rW' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
        dsimp only at hTerm
        obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        have hLWEq := (trace_pure_ok_inv _ _ _ _ hTerm).2
        rw [hLWEq] at hTW'
        exact ⟨l3', hTW'⟩
      | some _ =>
        dsimp only at hTerm
        obtain ⟨⟨rF', rt3'⟩, l4', _, hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
        obtain ⟨cfF, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
        cases cfF with
        | Break _ =>
          dsimp only at hTerm
          obtain ⟨rFR, hFR, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1
          rw [hOk] at hFR
          exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          dsimp only at hTerm
          obtain ⟨img', hImg', hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hImgEq : img' = marker.encoded_marker := (Result.ok_injective hImg').symm; subst img'
          obtain ⟨rW', lW', hTW', hTerm⟩ := trace_bind_inv _ _ _ _ hTerm
          cases rW' with | Err _ => dsimp only at hTerm; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hTerm).1).1 | Ok _ =>
          dsimp only at hTerm
          obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          obtain ⟨_, _, hTerm⟩ := trace_lift_inv _ _ _ _ hTerm
          have hLWEq := (trace_pure_ok_inv _ _ _ _ hTerm).2
          rw [hLWEq] at hTW'
          exact ⟨l4', hTW'⟩
    obtain ⟨base, hTWReal⟩ := hTWReal
    obtain ⟨pref', hLog2⟩ := hLastOfTW hTWReal
    have hEqApp : lAfterPage ++ [Entry.WRITE aiMk 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImg) (.Ok ())] =
      pref' ++ [Entry.WRITE aiMk 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice marker.encoded_marker) (.Ok ())] := by
      rw [← hLogForm, hLog2]
    have hLastEq := List.append_inj_right' hEqApp rfl
    have hEntryEq := List.cons.inj hLastEq |>.1
    injection hEntryEq
  obtain ⟨hMkNe, hMkByte78⟩ :=
    prepare_terminal_marker_safe eqRow cellBytes carried (logged solana) pool master masterBytes
      laneKeys laneLeaves events snapshots root.pre hInv accounts inputs rent (r0, []) (rt1, pre)
      layout marker plan feePlan created aiMk hEntryOwner hEntryData hprep hAiMk
  rw [← hMarkerSliceEq] at hMkByte78
  -- Page safety in ALL 3 `layout.page` branches!
  have hA2PreLen : (root.pre a2.key).copied_data.deref.val.length = 768 := hLaneHdr.1
  have hA2PreNz : HasNonzeroByte (root.pre a2.key).copied_data.deref.val :=
    hasMasterLaneHeader_nonzero maBytes _ hLaneHdr
  have hPageOL : (root.pre aiPage.key).copied_owner = pool ∧
      (aiPage.key ≠ master ∧ ∀ i : Fin 8, aiPage.key ≠ laneKeys i) ∧
      aiPage.key ≠ a2.key ∧
      (∀ app, pageWrite = .AppendOne app → (root.pre aiPage.key).copied_data.deref.val.length = 8256) ∧
      (∀ pref, pageWrite = .OneRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) ∧
      (∀ pref, pageWrite = .TwoRootPrefix pref → (Array.to_slice pref).val[2]? = some 80#u8) := by
    cases hLP : layout.page with
    | Genesis =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgZ⟩ := hLayoutGen hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => let ⟨x, hxM, hxN⟩ := hInv.masterPresent.2; hxN (hPgZ x (he ▸ hxM)),
         fun i he => let ⟨x, hxM, hxN⟩ := (poolTreeStateInv_lane_nonzero hInv i).2; hxN (hPgZ x (he ▸ hxM))⟩,
        (fun he => let ⟨x, hxM, hxN⟩ := hA2PreNz; hxN (hPgZ x (he ▸ hxM))),
        (fun _ h => by cases h),
        (fun _ h => by cases h),
        (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_two_byte2_80 _ _ _ pref hPref)⟩
    | SamePage hdr =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨rpa, _, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgL⟩ := hLayoutSame hdr hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => by rw [he, hInv.masterLen] at hPgL; omega,
         fun i he => by have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hPgL; omega⟩,
        (fun he => by rw [he, hA2PreLen] at hPgL; omega),
        (fun _ _ => hPgL),
        (fun _ h => by cases h),
        (fun _ h => by cases h)⟩
    | Rollover nextIdx pn =>
      rw [hLP] at hPageWrite; unfold pair_forest.terminal_page_write_v1 at hPageWrite
      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
      rcases Prod.mk.inj hRest with ⟨hPW, _⟩; subst hPI; subst hPW
      obtain ⟨pg, hPgIdx, hPgO, hPgZ⟩ := hLayoutRoll nextIdx pn hLP
      have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hPgIdx); subst hEqP
      refine ⟨hPgO,
        ⟨fun he => let ⟨x, hxM, hxN⟩ := hInv.masterPresent.2; hxN (hPgZ x (he ▸ hxM)),
         fun i he => let ⟨x, hxM, hxN⟩ := (poolTreeStateInv_lane_nonzero hInv i).2; hxN (hPgZ x (he ▸ hxM))⟩,
        (fun he => let ⟨x, hxM, hxN⟩ := hA2PreNz; hxN (hPgZ x (he ▸ hxM))),
        (fun _ h => by cases h),
        (fun pref' h => by cases h; simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using prefix_one_byte2_80 _ _ _ _ pref hPref),
        (fun _ h => by cases h)⟩
  have hPageNe : aiPage.key ≠ master ∧ ∀ i : Fin 8, aiPage.key ≠ laneKeys i := hPageOL.2.1
  have hPageNeA2 : aiPage.key ≠ a2.key := hPageOL.2.2.1
  -- Extract `a2` stability across `l4`
  have hA2St4 := hPoolKeyStable4 a2.key hLaneDec.1
  have hA2NeM : a2.key ≠ master := fun he => by rw [he, hInv.masterLen] at hA2PreLen; omega
  -- Step-wise bounds splitting across `l4`, lane write, `rwLog`, and marker write!
  -- First extract `rwLog` from `hRW`
  have hRWLogEx : ∃ rwLog, lAfterPage = (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())]) ++ rwLog := by
    cases pageWrite with
    | AppendOne _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨r1, _, hRW⟩ := trace_emit_inv _ _ _ _ _ hRW
      cases r1 with | Err _ => dsimp only at hRW; cases (trace_pure_ok_inv _ _ _ _ hRW).1 | Ok _ =>
      dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | OneRootPrefix _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | TwoRootPrefix _ =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW; try dsimp only at hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, _, hRW⟩ := trace_lift_inv _ _ _ _ hRW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hRW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
  obtain ⟨rwLog0, hAfterPageEq⟩ := hRWLogEx
  have hLogTotal : log = l4 ++ ([Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())] ++
      rwLog0 ++ [Entry.WRITE aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImg) (.Ok ())]) := by
    rw [hLogForm, hAfterPageEq]; simp only [List.append_assoc]
  rw [hLogTotal] at hBounds
  obtain ⟨_, hBSuf1⟩ := (writeLogInBounds_append u s v w root.pre l4 _).mp hBounds
  obtain ⟨hBLane, hBSuf2⟩ := hBSuf1
  obtain ⟨hBRW, hBMkAll⟩ := (writeLogInBounds_append u s v w _ rwLog0 _).mp hBSuf2
  obtain ⟨hBMk, _⟩ := hBMkAll
  have hLSub : (768#usize).val - (0#usize).val = (Array.to_slice verified.next_lane_image).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hL768Len : (Array.to_slice verified.next_lane_image).val.length = (768#usize).val := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  let stL := w a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) st4
  have hwdL := writeData a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) st4 (by scalar_tac) hLSub hBLane hLaneWr
  have hwdLs : ∀ k, k ≠ a2.key → stL k = st4 k := fun k hk => hwdL.2.2.2 k hk
  have hStLA2Data : (stL a2.key).copied_data.deref = Array.to_slice verified.next_lane_image :=
    write_zero_exact_slice_of_len w writeData a2 768#usize (Array.to_slice verified.next_lane_image) st4
      hL768Len.symm hBLane hLaneWr
      (by rw [hwdL.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA2St4.2, hA2PreLen]; simp)
  have hStLA2Own : (stL a2.key).copied_owner = pool := hwdL.1.trans hA2St4.1
  have hPageLenStL : ∀ app, pageWrite = .AppendOne app → (stL aiPage.key).copied_data.deref.val.length = 8256 := by
    intro app hApp
    have hPSt4 := hPoolKeyStable4 aiPage.key hPageOL.1
    rw [hwdLs aiPage.key hPageNeA2, hPSt4.2]; exact hPageOL.2.2.2.1 app hApp
  -- Reusable marker-write preservation helper for any `(nextLeaves, nextEvents)`
  have hMkPres : ∀ (nLeaves : Fin 8 → List Digest12) (nEvents : List InsertedLeafEvent) (stP : PhysicalAccountState),
      (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val ≤
        (stP aiMk.key).copied_data.deref.val.length →
      PoolTreeStateInv pool master masterBytes laneKeys nLeaves nEvents snapshots stP →
      PoolTreeStateInv pool master masterBytes laneKeys nLeaves nEvents snapshots
        (w aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice markerImg) stP) := by
    intro nLeaves nEvents stP hInBMk hIP
    have hMkLen208 : (Array.to_slice markerImg).val.length =
        (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val := by
      simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
        Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hMkSub : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val -
        (0#usize).val = (Array.to_slice markerImg).val.length := by simpa using hMkLen208.symm
    have hwdM := writeData aiMk 0#usize _ (Array.to_slice markerImg) stP (Nat.zero_le _) hMkSub hInBMk hMkWr
    exact {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdM.2.2.2 master (Ne.symm hMkNe.1)]; exact hIP.masterPresent
      masterLen := by rw [hwdM.2.2.2 master (Ne.symm hMkNe.1)]; exact hIP.masterLen
      lanesDistinct := hIP.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hIP.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdM.2.2.2 (laneKeys i) (Ne.symm (hMkNe.2 i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = aiMk.key
        · subst hk
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMk _ (Array.to_slice markerImg)
            stP hMkLen208.symm hInBMk hMkWr ⟨78#u8, hMkByte78, by decide⟩ hAHdr)
        · rw [hwdM.2.2.2 k hk] at hAO hAHdr; exact hIP.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hIP.leavesFromEvents
      eventsCanonical := hIP.eventsCanonical
      snapshotsValid := hIP.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = aiMk.key
        · subst hk
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMk _ (Array.to_slice markerImg)
            stP hMkLen208.symm hInBMk hMkWr ⟨78#u8, hMkByte78, by decide⟩ ck hCk.2.1)
        · have hS := hwdM.2.2.2 k hk; exact hIP.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
  -- Extract `nextLane` fields and non-zero `next_leaf_index`
  obtain ⟨hNextLaneEq, hNextIdxEq⟩ := next_pair_forest_lane_v1_extract inputs.lane result nextLane hNextLane
  have hNonzeroIdx : nextLane.tree.next_leaf_index ≠ 0#u64 := by
    intro h0; have hv : nextLane.tree.next_leaf_index.val = 0 := by rw [h0]; rfl
    rw [hNextLaneEq] at hv; simp at hv; omega
  obtain ⟨hImgExact, _, _, _⟩ :=
    encode_lane_from_authenticated_eq_laneBytes3 nextLane verified.next_lane_image hNonzeroIdx hEncAuth
  -- Case split on `a0.key = master` vs `a0.key ≠ master`!
  by_cases hTarget : a0.key = master
  · subst hTarget
    have hMaBytesEq : maBytes = masterBytes := Result.ok_injective (hToB.symm.trans hMasterBytes)
    subst hMaBytesEq
    obtain ⟨hA2Own, bmpA2, hA2DecInv⟩ := hLaneDec
    obtain ⟨i', hIdEq, hKeyEq, hOldDec, hOldValid⟩ :=
      poolTreeStateInv_decode_lane_inv_eq hInv hMasterBytes a2.key inputs.output_lane bmpA2 inputs.lane hA2Own hA2DecInv
    have hIVal : i'.val = inputs.output_lane.val := hIdEq.symm
    have hA2IsLane : a2.key = laneKeys i' := hKeyEq
    -- Apply retied `hAppendSound` on `root`'s own forward run (`ix`, `infos`, `clock`, `rent`, `hp0`, `hv`, `hResAuth`)!
    have hAppVer : TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate := by
      subst hRootEq; subst hAccEq; subst hDataEq; subst hSlotEq
      cases r0
      exact hAppendSound hProg clock rent inputs layout marker plan feePlan created rt1 l1
        verified host1 l2 result hClock hRent hload hPoolBytesEq hp0 hv hResAuth
    -- Advance `IncrTreeValid` via `E2EMerkleForestModel.incrTreeValid_of_terminal_append`!
    let pairLeaf := terminalOutputPairDigest inputs.request
    have hNextValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextLane.tree) (laneLeaves i' ++ [pairLeaf]) := by
      have hToNext : toIncrTree nextLane.tree =
          { nextIdx := result.verified_afterstate.next_pair_index.val
            root := result.verified_afterstate.next_root
            frontier := frontierAt result.verified_afterstate.next_frontier } := by
        rw [hNextLaneEq]; rfl
      rw [hToNext]
      exact (incrTreeValid_of_terminal_append poolCompress poolEmptyLeaf
        (toIncrTree inputs.lane.tree)
        { nextIdx := result.verified_afterstate.next_pair_index.val
          root := result.verified_afterstate.next_root
          frontier := frontierAt result.verified_afterstate.next_frontier }
        (laneLeaves i') pairLeaf
        hOldValid hAppVer.1 hAppVer.2.2.1 hAppVer.2.2.2.1 hAppVer.2.2.2.2.1 hAppVer.2.2.2.2.2).2
    have hLeavesCanon' : ∀ x ∈ laneLeaves i' ++ [pairLeaf], CanonicalWords11 x := by
      intro x hx; rcases List.mem_append.mp hx with hO | hN
      · obtain ⟨ev, hev, _, rfl⟩ := hInv.leavesFromEvents i' x hO; exact hInv.eventsCanonical ev hev
      · simp at hN; subst hN; exact hAppVer.2.1
    have hNextDec := encode_lane_authenticated_decode_roundtrip nextLane verified.next_lane_image
      (laneLeaves i' ++ [pairLeaf]) hNonzeroIdx hNextValid hLeavesCanon' hEncAuth
    let evNew : InsertedLeafEvent :=
      match inputs.request.public with
      | .PrivateTransfer pub =>
        .terminalTransfer i' pub (poolCompress pub.recipient_commitment pub.change_commitment) rfl
      | .Withdrawal pub =>
        .terminalWithdrawal i' pub (poolCompress pub.change_commitment zeroDigest) rfl
    have hEvPair : evNew.pairLeaf = pairLeaf := by
      cases hPub : inputs.request.public <;> simp [evNew, hPub, InsertedLeafEvent.pairLeaf, pairLeaf, terminalOutputPairDigest]
    have hEvLane : evNew.lane = i' := by
      cases hPub : inputs.request.public <;> simp [evNew, hPub, InsertedLeafEvent.lane]
    let nextLeaves : Fin 8 → List Digest12 := fun i => if i = i' then laneLeaves i' ++ [pairLeaf] else laneLeaves i
    have hIValLt : i'.val < 2 ^ UScalarTy.U8.numBits := by
      have := i'.isLt; change i'.val < 2 ^ 8; omega
    have hNextMasterEq : nextLane.master = maBytes := by rw [hNextLaneEq]; exact hOldDec.2.2.1
    have hNextLidEq : nextLane.lane_id = UScalar.ofNatCore i'.val hIValLt := by rw [hNextLaneEq]; exact hOldDec.2.2.2.1
    have hInvStL : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs a0.key (Ne.symm hA2NeM)]; exact hInv4.masterPresent
      masterLen := by rw [hwdLs a0.key (Ne.symm hA2NeM)]; exact hInv4.masterLen
      lanesDistinct := hInv4.lanesDistinct
      lanesValid := fun i => by
        by_cases hi : i = i'
        · subst hi
          refine ⟨nextLane, ?_, by simp only [nextLeaves, ↓reduceIte]; exact hNextValid⟩
          refine ⟨hA2IsLane ▸ hStLA2Own, ?_, hNextMasterEq, hNextLidEq, ?_, hOldDec.2.2.2.2.2.1, hOldDec.2.2.2.2.2.2⟩
          · rw [← hA2IsLane, hStLA2Data]; exact hNextDec
          · rw [← hA2IsLane, hStLA2Data, hImgExact, hNextMasterEq, hNextLidEq]
        · have hNeKey : laneKeys i ≠ a2.key := fun he => hi (hInv4.lanesDistinct.1 i i' (he.trans hA2IsLane))
          obtain ⟨l, hD, hV⟩ := hInv4.lanesValid i
          exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) hNeKey]; exact hD, by simpa [nextLeaves, hi] using hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a2.key
        · subst hk; exact ⟨i', hA2IsLane⟩
        · rw [hwdLs k hk] at hAO hAHdr; exact hInv4.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := by
        intro i x hx
        by_cases hi : i = i'
        · subst hi; simp only [nextLeaves, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · obtain ⟨ev, hev, h1, h2⟩ := hInv4.leavesFromEvents i x hOld
            exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
          · exact ⟨evNew, List.mem_cons_self, hEvLane, hEvPair⟩
        · simp only [nextLeaves, hi, ↓reduceIte] at hx
          obtain ⟨ev, hev, h1, h2⟩ := hInv4.leavesFromEvents i x hx
          exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      eventsCanonical := by
        intro ev hev; rcases List.mem_cons.mp hev with rfl | hOld
        · rw [hEvPair]; exact hAppVer.2.1
        · exact hInv4.eventsCanonical ev hOld
      snapshotsValid := by
        intro snap hSnap i x hx
        obtain ⟨ev, hev, h1, h2⟩ := hInv4.snapshotsValid snap hSnap i x hx
        exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a2.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA2Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk; exact hInv4.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEqP, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        aiPage pageWrite len1 (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())])
        lAfterPage stL hFits1 hRW ⟨hPageNe, hPageLenStL, hPageOL.2.2.2.2.1, hPageOL.2.2.2.2.2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := List.append_cancel_left (hLogEqP.symm.trans hAfterPageEq)
    subst hRWLogSame
    have hInvP := hRWPres hBRW
    have hInvMk := hMkPres nextLeaves (evNew :: events) (fold u s v w stL rwLog) hBMk hInvP
    have hInvFinal : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        (fold u s v w root.pre log) := by
      rw [hLogTotal, fold_append, fold_append, fold_append]
      simpa [fold, List.foldl, effect, st4, stL] using hInvMk
    have hStep : AspisE2E.LeafProvenance.LaneHistoryStep laneLeaves nextLeaves [evNew] := by
      simpa only [nextLeaves, hEvLane, hEvPair] using
        AspisE2E.LeafProvenance.LaneHistoryStep.append (before := laneLeaves) evNew
    refine ⟨nextLeaves, [evNew], ?_, ⟨a0, hA0, by simp⟩, hStep, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩
    intro ev hev; simp only [List.mem_singleton] at hev; subst hev
    have hIFinEq : i' = ⟨inputs.output_lane.val, hOutLt⟩ := Fin.ext hIVal
    refine ⟨inputs, hOutLt, hload, hPoolBytesEq, ?_⟩
    cases hPub : inputs.request.public with
    | PrivateTransfer pub =>
      exact Or.inl ⟨pub, rfl, by simp [evNew, hPub, hIFinEq]⟩
    | Withdrawal pub =>
      exact Or.inr ⟨pub, rfl, by simp [evNew, hPub, hIFinEq]⟩
  · -- Different Pool (`a0.key ≠ master`): `maBytes ≠ masterBytes` via adopted `SdkTypeModels.poolPubkeyBytes`!
    have hMaNe : maBytes ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 a0.key maBytes hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hTarget (Result.ok_injective (hNew1.symm.trans hNew2))
    have hA2NeLane : ∀ i : Fin 8, a2.key ≠ laneKeys i := by
      intro i he
      obtain ⟨l, hD, _⟩ := hInv.lanesValid i
      have hM1 := hLaneHdr.2.2
      rw [he, hD.2.2.2.2.1] at hM1
      have hM2 := (lane_parts3 masterBytes (UScalar.ofNatCore i.val (by scalar_tac)) l.bump l.tree).2.2.2.2.2.2.1
      have hSlEq := Result.ok_injective (hM1.symm.trans hM2)
      apply hMaNe
      apply Aeneas.Std.Array.ext
      have := congrArg Slice.val hSlEq
      simpa [Array.to_slice] using this
    have hNextMasterMa : nextLane.master = maBytes := by
      rw [hNextLaneEq]
      obtain ⟨_, bmpA2, hDecInvA2⟩ := hLaneDec
      have hD := hDecInvA2
      unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at hD
      have hIteErr : ∀ {α : Type} {c : Prop} [Decidable c] {e : error.PoolV1ProgramError}
          {t : Result (core.result.Result α solana_program_error.ProgramError)} {x : α},
          (if c then do
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
            Result.ok (core.result.Result.Err pe)
          else t) = .ok (.Ok x) → ¬ c ∧ t = .ok (.Ok x) := by
        intro α c _ e t x h
        by_cases hc : c
        · rw [if_pos hc] at h; obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h; simp at h
        · rw [if_neg hc] at h; exact ⟨hc, h⟩
      dsimp only at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨b, _, hD⟩ := bind_ok_inv _ _ _ hD; cases b with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b1, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b1 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b2, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b2 with | false => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | true =>
      simp only [↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨encM, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b3, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b3 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨a2m, ha2m, hD⟩ := bind_ok_inv _ _ _ hD
      have ha2Eq : a2m = maBytes := Result.ok_injective (ha2m.symm.trans hToB); subst a2m
      obtain ⟨b4, hb4, hD⟩ := bind_ok_inv _ _ _ hD
      cases b4 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      have hEncEq : encM = maBytes := by
        unfold core.array.equality.PartialEqArray.ne at hb4
        rw [AspisRefine.PoolHash3.byte_array_eq3] at hb4
        simp only [bind_tc_eq, bind_ok] at hb4
        have hF := Result.ok_injective hb4
        simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hF
        apply Aeneas.Std.Array.ext; exact hF
      subst encM
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨b5, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases b5 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      try simp only [lift, bind_ok] at hD
      obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; try simp only [lift, bind_ok] at hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, hD⟩ := hIteErr hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨r3, _, hD⟩ := bind_ok_inv _ _ _ hD
      cases r3 with | Err _ => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | Ok _ =>
      obtain ⟨⟨_, _⟩, _, hD⟩ := bind_ok_inv _ _ _ hD
      obtain ⟨_, hD⟩ := hIteErr hD; obtain ⟨_, hD⟩ := hIteErr hD
      split at hD
      · obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        obtain ⟨b6, _, hD⟩ := bind_ok_inv _ _ _ hD
        cases b6 with | true => obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD; simp at hD | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hD
        obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        have he := core.result.Result.Ok.inj (Result.ok_injective hD); rw [← he]
      · obtain ⟨_, _, hD⟩ := bind_ok_inv _ _ _ hD
        have he := core.result.Result.Ok.inj (Result.ok_injective hD); rw [← he]
    have hNextNotHdr : ¬ HasMasterLaneHeader masterBytes (Array.to_slice verified.next_lane_image) := by
      rw [hImgExact, hNextMasterMa]
      exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes maBytes nextLane.lane_id nextLane.bump nextLane.tree hMaNe
    have hInvStL : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs master (Ne.symm hA2NeM)]; exact hInv4.masterPresent
      masterLen := by rw [hwdLs master (Ne.symm hA2NeM)]; exact hInv4.masterLen
      lanesDistinct := hInv4.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv4.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) (Ne.symm (hA2NeLane i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a2.key
        · subst hk; rw [hStLA2Data] at hAHdr; exact False.elim (hNextNotHdr hAHdr)
        · rw [hwdLs k hk] at hAO hAHdr; exact hInv4.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv4.leavesFromEvents
      eventsCanonical := hInv4.eventsCanonical
      snapshotsValid := hInv4.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a2.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA2Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk; exact hInv4.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEqP, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool master masterBytes laneKeys laneLeaves events snapshots
        aiPage pageWrite len1 (l4 ++ [Entry.WRITE a2 0#usize 768#usize (Array.to_slice verified.next_lane_image) (.Ok ())])
        lAfterPage stL hFits1 hRW ⟨hPageNe, hPageLenStL, hPageOL.2.2.2.2.1, hPageOL.2.2.2.2.2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := List.append_cancel_left (hLogEqP.symm.trans hAfterPageEq)
    subst hRWLogSame
    have hInvP := hRWPres hBRW
    have hInvMk := hMkPres laneLeaves events (fold u s v w stL rwLog) hBMk hInvP
    have hInvFinal : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
        (fold u s v w root.pre log) := by
      rw [hLogTotal, fold_append, fold_append, fold_append]
      simpa [fold, List.foldl, effect, st4, stL] using hInvMk
    exact ⟨laneLeaves, [], (fun _ h => nomatch h), ⟨a0, hA0, by simp [hTarget]⟩,
      .unchanged, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩

theorem terminal_preserves_tree_invS_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : VRBoundary sp.vr invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hRootEq : root = .call ix infos sg b a ok body)
    (hProg : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (clock : solana_clock.Clock) (slot : U64) (rent : solana_rent.Rent)
    (hClock : env.clock = .ok (.Ok clock))
    (hRent : env.rent = .ok (.Ok rent))
    (hAccEq : accounts = infos) (hDataEq : data = ix.data.slice) (hSlotEq : slot = clock.slot)
    (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : runS (sp := sp) solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminalS (sp := sp) solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (hAppendSound : TerminalRootAppendSoundS (sp := sp) env pool masterBytes root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ snap ∈ snapshots,
        snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.TerminalInputsV1) (hLt : inputs.output_lane.val < 8),
          pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          terminalPoolBytes inputs.request = masterBytes ∧
          ((∃ pub, inputs.request.public = .PrivateTransfer pub ∧
              ev = .terminalTransfer ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.recipient_commitment pub.change_commitment) rfl) ∨
           (∃ pub, inputs.request.public = .Withdrawal pub ∧
              ev = .terminalWithdrawal ⟨inputs.output_lane.val, hLt⟩ pub
                (poolCompress pub.change_commitment zeroDigest) rfl))) ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by

  obtain ⟨anchors, ls, es, source, _, _, inv⟩ :=
    terminal_preserves_tree_invS_row_lane pool token system master masterBytes hMasterBytes eqRow bytesRow clone metas invoke verifierBoundary cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w ownerRow verifierFrame writeData writeFrame root hSucc env ix infos sg b a ok body hRootEq hProg accounts data clock slot rent hClock hRent hAccEq hDataEq hSlotEq r0 r1 log hSrc hFaithful hBounds hZ hOk hEntryOwner hEntryData hAppendSound laneKeys laneLeaves events snapshots hInv
  exact ⟨anchors, ls, es, source, inv⟩

#print axioms terminal_preserves_tree_invS_row_lane
#print axioms terminal_preserves_tree_invS_row


#print axioms terminal_preserves_tree_invS_row

end AspisE2E.PortH.M2.TT
