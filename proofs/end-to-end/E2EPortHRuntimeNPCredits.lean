import E2EPortHRuntimeNPFrames

/-! Exact credits and debits on the physical root. The bounds calculations follow E2EPortH8Native. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment
open AspisRefine.NativeSol
open AspisRefine.Pool
open AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.State.Log5
open AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.Exhaustiveness
open AspisE2E.ForeignPoolCpis
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.PoolDispatch32.PortS AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.InvocationEnv7.PortS AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.State.MarkerFold33.PortS
open AspisE2E.Exhaustiveness.PortS AspisX2.PortS
variable {sp : TerminalSpec}

set_option maxHeartbeats 750000 in
theorem withdraw_credit
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc destAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hNoF : inputs.has_fee = false)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hDest : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc)
    (hTr : account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ())) :
    (root.post vaultAcc.key).copied_lamports.val + wplan.amount.val =
      (root.pre vaultAcc.key).copied_lamports.val ∧
    (root.post destAcc.key).copied_lamports.val =
      (root.pre destAcc.key).copied_lamports.val + wplan.amount.val := by
  obtain ⟨plan, feePlan, r1, r2, l2, l3, l4, hPlanW, hPlanF, hs32, hf32, hFrame, h1, h2, unique⟩ :=
    settlement_frames env program_id vaultKey rentMin accounts instruction_data root hSucc hProc b
      rent inputs masterAcc layout hRent hLoad hMaster hNat hLay
  obtain ⟨hSt2V, hv⟩ := hFrame _ _ (le_refl _) hVault
  obtain ⟨hSt2D, hd⟩ := hFrame _ _ (by omega) hDest
  have : plan = some (.Native wplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanW.symm.trans hWPlan)); subst plan
  have hFeeNone : feePlan = none := by
    unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
    rw [hNoF] at hPlanF; simp only [Bool.false_eq_true, ↓reduceIte] at hPlanF
    exact (core.result.Result.Ok.inj (Result.ok_injective hPlanF)).symm
  subst feePlan
  obtain ⟨_, va, da, hva, hda, _, hl3⟩ :=
    settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start wplan l2 l3 hs32
  have : va = vaultAcc := Result.ok_injective (hva.symm.trans hVault); subst va
  have : da = destAcc := Result.ok_injective (hda.symm.trans hDest); subst da
  obtain ⟨_, hl4⟩ := hf32
  obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
    plan_withdrawal_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints true rent wplan hWPlan
  have : va' = vaultAcc := Result.ok_injective (hva'.symm.trans hVault); subst va'
  have : da' = destAcc := Result.ok_injective (hda'.symm.trans hDest); subst da'
  have hPreV : (root.pre vaultAcc.key).copied_lamports = wplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLam
  have hPreD : (root.pre destAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ destAcc _ hDest hDLam
  have hSubPre : wplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSub
  have hAddPre : (root.pre destAcc.key).copied_lamports.val + wplan.amount.val < 2 ^ 64 := by rw [hPreD]; exact hAdd
  have hEff2 := b.lamportBoundary vaultAcc destAcc wplan.amount
    (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) hNe
    (by rw [hSt2V]; exact hSubPre) (by rw [hSt2D]; exact hAddPre) hTr
  have hDeb := hEff2.1
  have hCred := hEff2.2.1
  rw [hSt2V] at hDeb
  rw [hSt2D] at hCred
  rw [hv, hd, ← hl4, hl3, fold32_append]
  exact ⟨hDeb, hCred⟩

set_option maxHeartbeats 750000 in
theorem transfer_credit
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc payAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (fplan : vault.NativeWithdrawalTransferPlanV1)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hNoW : inputs.withdrawal = false)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hPay : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payAcc)
    (hTr : account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ())) :
    (root.post vaultAcc.key).copied_lamports.val + fplan.amount.val =
      (root.pre vaultAcc.key).copied_lamports.val ∧
    (root.post payAcc.key).copied_lamports.val =
      (root.pre payAcc.key).copied_lamports.val + fplan.amount.val := by
  obtain ⟨plan, feePlan, r1, r2, l2, l3, l4, hPlanW, hPlanF, hs32, hf32, hFrame, h1, h2, unique⟩ :=
    settlement_frames env program_id vaultKey rentMin accounts instruction_data root hSucc hProc b
      rent inputs masterAcc layout hRent hLoad hMaster hNat hLay
  obtain ⟨hSt2V, hv⟩ := hFrame _ _ (le_refl _) hVault
  obtain ⟨hSt2P, hp⟩ := hFrame _ _ (by omega) hPay
  have hPlanNone : plan = none := by
    have hFields := load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad
    cases hPub : inputs.request.public with
    | Withdrawal pub =>
      have := (hFields.1 pub hPub).1; rw [hNoW] at this; cases this
    | PrivateTransfer pub =>
      unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
      rw [hPub] at hPlanW
      exact (core.result.Result.Ok.inj (Result.ok_injective hPlanW)).symm
  subst plan
  have : feePlan = some (.Native fplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanF.symm.trans hFPlan)); subst feePlan
  obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts masterAcc layout.token_start l2 l3 hs32
  subst l3
  obtain ⟨_, va, pa, hva, hpa, _, hl4⟩ :=
    feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal fplan l2 l4 hf32
  rw [hNoW] at hpa; simp only [Bool.false_eq_true, ↓reduceIte] at hpa
  have : va = vaultAcc := Result.ok_injective (hva.symm.trans hVault); subst va
  have : pa = payAcc := Result.ok_injective (hpa.symm.trans hPay); subst pa
  obtain ⟨_, _, va', pa', hva', hpa', hNe, hPLam, hAdd, hVLam, hSub⟩ :=
    plan_fee_after_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true none fplan rent hPlanW hFPlan
  rw [hNoW] at hpa'; simp only [Bool.false_eq_true, ↓reduceIte] at hpa'
  have : va' = vaultAcc := Result.ok_injective (hva'.symm.trans hVault); subst va'
  have : pa' = payAcc := Result.ok_injective (hpa'.symm.trans hPay); subst pa'
  have hPreV : (root.pre vaultAcc.key).copied_lamports = fplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLam
  have hPreP : (root.pre payAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ payAcc _ hPay hPLam
  have hSubPre : fplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSub
  have hAddPre : (root.pre payAcc.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by rw [hPreP]; exact hAdd
  have hEff2 := b.lamportBoundary vaultAcc payAcc fplan.amount
    (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) hNe
    (by rw [hSt2V]; exact hSubPre) (by rw [hSt2P]; exact hAddPre) hTr
  have hDeb := hEff2.1
  have hCred := hEff2.2.1
  rw [hSt2V] at hDeb
  rw [hSt2P] at hCred
  rw [hv, hp, hl4, fold32_append]
  exact ⟨hDeb, hCred⟩

set_option maxHeartbeats 750000 in
theorem double_credit
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc destAcc payAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hW : inputs.withdrawal = true)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))))
    (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hDest : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc)
    (hPay : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payAcc)
    (hTrW : account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()))
    (hTrF : account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ())) :
    (root.post vaultAcc.key).copied_lamports.val + (wplan.amount.val + fplan.amount.val) =
      (root.pre vaultAcc.key).copied_lamports.val ∧
    (root.post destAcc.key).copied_lamports.val =
      (root.pre destAcc.key).copied_lamports.val + wplan.amount.val ∧
    (root.post payAcc.key).copied_lamports.val =
      (root.pre payAcc.key).copied_lamports.val + fplan.amount.val ∧
    destAcc.key ≠ payAcc.key := by
  obtain ⟨plan, feePlan, r1, r2, l2, l3, l4, hPlanW, hPlanF, hs32, hf32, hFrame, h1, h2, unique⟩ :=
    settlement_frames env program_id vaultKey rentMin accounts instruction_data root hSucc hProc b
      rent inputs masterAcc layout hRent hLoad hMaster hNat hLay
  obtain ⟨hSt2V, hv⟩ := hFrame _ _ (le_refl _) hVault
  obtain ⟨hSt2D, hd⟩ := hFrame _ _ (by omega) hDest
  obtain ⟨hSt2P, hp⟩ := hFrame _ _ (by omega) hPay
  have : plan = some (.Native wplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanW.symm.trans hWPlan)); subst plan
  have : feePlan = some (.Native fplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanF.symm.trans hFPlan)); subst feePlan
  have hDestNePay : destAcc.key ≠ payAcc.key := unique _ _ destAcc payAcc hDest hPay (by omega)
  have hVaultNePay : vaultAcc.key ≠ payAcc.key := unique _ _ vaultAcc payAcc hVault hPay (by omega)
  obtain ⟨_, va1, da1, hva1, hda1, _, hl3⟩ :=
    settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start wplan l2 l3 hs32
  have : va1 = vaultAcc := Result.ok_injective (hva1.symm.trans hVault); subst va1
  have : da1 = destAcc := Result.ok_injective (hda1.symm.trans hDest); subst da1
  obtain ⟨_, va2, pa2, hva2, hpa2, _, hl4⟩ :=
    feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal fplan l3 l4 hf32
  rw [hW] at hpa2; simp only [↓reduceIte] at hpa2
  have : va2 = vaultAcc := Result.ok_injective (hva2.symm.trans hVault); subst va2
  have : pa2 = payAcc := Result.ok_injective (hpa2.symm.trans hPay); subst pa2
  obtain ⟨_, vaW, daW, hvaW, hdaW, hNeW, hVLamW, hDLamW, hSubW, hAddW⟩ :=
    plan_withdrawal_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints true rent wplan hWPlan
  have : vaW = vaultAcc := Result.ok_injective (hvaW.symm.trans hVault); subst vaW
  have : daW = destAcc := Result.ok_injective (hdaW.symm.trans hDest); subst daW
  obtain ⟨_, _, vaF, paF, hvaF, hpaF, hNeF, hPLamF, hAddF, vbF, hVLamF, hSumLe⟩ :=
    plan_fee_after_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true (some (.Native wplan)) fplan rent hWPlan hFPlan
  rw [hW] at hpaF; simp only [↓reduceIte] at hpaF
  have : vaF = vaultAcc := Result.ok_injective (hvaF.symm.trans hVault); subst vaF
  have : paF = payAcc := Result.ok_injective (hpaF.symm.trans hPay); subst paF
  have hPreV : (root.pre vaultAcc.key).copied_lamports = wplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLamW
  have hPreVF : (root.pre vaultAcc.key).copied_lamports = vbF :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLamF
  have hPreD : (root.pre destAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ destAcc _ hDest hDLamW
  have hPreP : (root.pre payAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ payAcc _ hPay hPLamF
  have hSubWPre : wplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSubW
  have hAddWPre : (root.pre destAcc.key).copied_lamports.val + wplan.amount.val < 2 ^ 64 := by rw [hPreD]; exact hAddW
  have hSumPre : wplan.amount.val + fplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by
    rw [hPreVF]; exact hSumLe
  have hAddFPre : (root.pre payAcc.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by rw [hPreP]; exact hAddF
  set st2 := fold32 b.u b.s b.v b.w b.lamportPost root.pre l2
  set st3 := b.lamportPost vaultAcc destAcc wplan.amount st2
  have hEffW2 := b.lamportBoundary vaultAcc destAcc wplan.amount st2 hNeW
    (by rw [hSt2V]; exact hSubWPre) (by rw [hSt2D]; exact hAddWPre) hTrW
  have hSt3PEq : st3 payAcc.key = root.pre payAcc.key :=
    (hEffW2.2.2.2.2.2.2 payAcc.key (Ne.symm hVaultNePay) (Ne.symm hDestNePay)).trans hSt2P
  have hDebW : (st3 vaultAcc.key).copied_lamports.val + wplan.amount.val =
      (root.pre vaultAcc.key).copied_lamports.val := by rw [← hSt2V]; exact hEffW2.1
  have hEffF := b.lamportBoundary vaultAcc payAcc fplan.amount st3 hNeF
    (by omega) (by rw [hSt3PEq]; exact hAddFPre) hTrF
  rw [hv, hd, hp, hl4, fold32_append, hl3, fold32_append]
  refine ⟨?_, ?_, ?_, hDestNePay⟩
  · rw [Nat.add_comm wplan.amount.val, ← Nat.add_assoc]
    exact (congrArg (· + wplan.amount.val) hEffF.1).trans hDebW
  · have hKeep := hEffF.2.2.2.2.2.2 destAcc.key (Ne.symm hNeW) hDestNePay
    rw [← hSt2D]
    exact (congrArg (fun ac => ac.copied_lamports.val) hKeep).trans hEffW2.2.1
  · rw [← hSt3PEq]
    exact hEffF.2.1


#print axioms withdraw_credit
#print axioms transfer_credit
#print axioms double_credit
end AspisE2E.PortH.RuntimeNP
