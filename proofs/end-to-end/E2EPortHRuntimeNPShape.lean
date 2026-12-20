import E2EPortHRuntimeNPPayout

/-! Preserve native owner and empty data at every successful terminal in its own environment. -/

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

set_option maxHeartbeats 900000 in
theorem terminal_preserves_shape
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (hTake : instruction_data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (hShape : NativeVaultShape program_id (root.pre vaultKey)) :
    NativeVaultShape program_id (root.post vaultKey) := by
  have hMagic := asq8_magic hTake
  have hd : PoolVaultDisjointCall program_id vaultKey accounts instruction_data →
      NativeVaultShape program_id (root.post vaultKey) :=
    fun h => (faithful33_disjoint_nondebitingS env program_id vaultKey rentMin
      accounts instruction_data root hSucc hProc b h hShape).1
  obtain ⟨clock, rent, rt, _, hRent, hTerm⟩ :=
    processAt7V_terminal_of_magic _ env program_id accounts instruction_data hProc hTake
  cases rt
  · have hWith := (terminal_v1_to_with_hostS (sp := sp))
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program_id accounts instruction_data clock.slot rent () () hTerm
    rcases terminal_handler_cases_exhaustive
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        sp.host
        program_id vaultKey accounts instruction_data clock.slot rent () () () () hWith with
      ⟨inputs, pub, masterAcc, vaultAcc, destAcc, layout, wplan, hLoad, hM0, hNat, hPub, hW, hNoFee, hLay, hWPlan, hVault, hDest, hVK, hTrW⟩ |
      ⟨inputs, pub, masterAcc, vaultAcc, payAcc, layout, fplan, hLoad, hM0, hNat, hPub, hNoW, hFee, hLay, hFPlan, hVault, hPay, hVK, hTrF⟩ |
      ⟨inputs, pub, masterAcc, vaultAcc, destAcc, payAcc, layout, wplan, fplan, hLoad, hM0, hNat, hPub, hW, hFee, hLay, hWPlan, hFPlan, hVault, hDest, hPay, hVK, hTrW, hTrF⟩ |
      ⟨inputs, pub, _, hLoad, hNat, hPub, hNoFee⟩ |
      ⟨inputs, layout, vaultAcc, hLoad, hNat, hLay, hVault, hVNe⟩ |
      ⟨inputs, wplan, fplan, hLoad, hNotNat, hWNoNat, hFNoNat⟩
    · have hPost := faithful33_withdraw_syncS env program_id vaultKey rentMin
        accounts instruction_data root hSucc hProc b rent inputs masterAcc vaultAcc destAcc layout wplan
        hMagic hRent hLoad hM0 hNat hW hNoFee hLay hWPlan hVault hDest hTrW hVK
      subst vaultKey
      rw [hPost]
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
      have hEff0 := b.lamportBoundary vaultAcc destAcc wplan.amount root.pre hNe hSubPre hAddPre hTrW
      exact ⟨hEff0.2.2.1.trans hShape.1, by rw [hEff0.2.2.2.1]; exact hShape.2⟩
    · have hPost := faithful33_transfer_fee_syncS env program_id vaultKey rentMin
        accounts instruction_data root hSucc hProc b rent inputs masterAcc vaultAcc payAcc layout fplan
        hMagic hRent hLoad hM0 hNat hNoW hFee hLay hFPlan hVault hPay hTrF hVK
      subst vaultKey
      rw [hPost]
      have hPlanW : pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
          inputs.master inputs.request layout.token_start inputs.hints true rent = .ok (.Ok none) := by
        unfold pair_forest.plan_terminal_withdrawal_v1
        rw [hPub]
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
      have hEff0 := b.lamportBoundary vaultAcc payAcc fplan.amount root.pre hNe hSubPre hAddPre hTrF
      exact ⟨hEff0.2.2.1.trans hShape.1, by rw [hEff0.2.2.2.1]; exact hShape.2⟩
    · obtain ⟨hAlias, hPost⟩ := faithful33_withdraw_fee_syncS env program_id vaultKey rentMin
        accounts instruction_data root hSucc hProc b rent inputs masterAcc vaultAcc destAcc payAcc layout wplan fplan
        hMagic hRent hLoad hM0 hNat hW hFee hLay hWPlan hFPlan hVault hDest hPay hTrW hTrF hVK
      subst vaultKey
      rw [hPost]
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
      set st3Ref := b.lamportPost vaultAcc destAcc wplan.amount root.pre
      have hEffW0 := b.lamportBoundary vaultAcc destAcc wplan.amount root.pre hNeW hSubWPre hAddWPre hTrW
      have hSubFRef : fplan.amount.val ≤ (st3Ref vaultAcc.key).copied_lamports.val := by
        have hW0 := hEffW0.1
        change fplan.amount.val ≤ (b.lamportPost vaultAcc destAcc wplan.amount root.pre vaultAcc.key).copied_lamports.val
        omega
      have hAddFRef : (st3Ref payAcc.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by
        by_cases hEq : destAcc.key = payAcc.key
        · have hCredit := hEffW0.2.1
          rw [hEq] at hCredit
          unfold st3Ref
          rw [hCredit]
          exact hAlias hEq
        · rw [show st3Ref payAcc.key = root.pre payAcc.key from
            hEffW0.2.2.2.2.2.2 payAcc.key (Ne.symm hNeF) (Ne.symm hEq)]
          exact hAddFPre
      have hEffF0 := b.lamportBoundary vaultAcc payAcc fplan.amount st3Ref hNeF hSubFRef hAddFRef hTrF
      refine ⟨hEffF0.2.2.1.trans (hEffW0.2.2.1.trans hShape.1), ?_⟩
      rw [hEffF0.2.2.2.1.trans hEffW0.2.2.2.1]
      exact hShape.2
    · exact hd (.terminalNoFeeTransfer clock rent inputs pub hMagic hLoad hNat hPub hNoFee)
    · exact hd (.terminalOtherNativeVault clock rent inputs layout vaultAcc hMagic hLoad hNat hLay hVault hVNe)
    · exact hd (.terminalSpl clock rent inputs wplan fplan hMagic hLoad hNotNat hWNoNat hFNoNat)

#print axioms terminal_preserves_shape
end AspisE2E.PortH.RuntimeNP
