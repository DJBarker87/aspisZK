import E2EPortHRuntimeNPReceipt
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


open AspisRefine.Stage2 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisE2E.NativeJoin AspisE2E.FaithfulJoin

/-- Build the original debit projection using the invocation's own slot and
rent. The submission is required only for an actual balance decrease. -/
theorem terminal_debit_projection
    (H : Bytes → State) (runs : List (Submission Bytes State EntryContext Bool))
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (hTake : instruction_data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (hDebit : (root.post vaultKey).copied_lamports.val < (root.pre vaultKey).copied_lamports.val)
    (submitted : ∃ r ∈ runs, OracleTerminalVerifierCall H program_id accounts instruction_data r.context) :
    ∃ dep wit,
      VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit ∧
      (0 < wit → ∃ r ∈ runs,
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin (ixAsObservedTx root) dep wit r.context) := by
  have hMagic := asq8_magic hTake
  have hBad : PoolVaultDisjointCall program_id vaultKey accounts instruction_data → False :=
    fun hd => Nat.not_lt_of_le (faithful33_disjoint_nondebitingS env program_id vaultKey rentMin
      accounts instruction_data root hSucc hProc b hd hShape).2 hDebit
  have pkNe := pkNe_of_eqRow b.eqRow
  have pkEq := pkEq_of_eqRow b.eqRow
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
      ⟨inputs, pub, ma, va, da, layout, wp, hLoad, hM0, hNat, hPub, hIsW, hNoFee, hLay, hWPlan, hVIdx, hDIdx, hVK, hTrW⟩ |
      ⟨inputs, pub, ma, va, pa, layout, fp, hLoad, hM0, hNat, hPub, hNotW, hFee, hLay, hFPlan, hVIdx, hPIdx, hVK, hTrF⟩ |
      ⟨inputs, pub, ma, va, da, pa, layout, wp, fp, hLoad, hM0, hNat, hPub, hIsW, hFee, hLay, hWPlan, hFPlan, hVIdx, hDIdx, hPIdx, hVK, hTrW, hTrF⟩ |
      ⟨inputs, pub, _, hLoad, hNat, hPub, hNoFee⟩ |
      ⟨inputs, layout, va, hLoad, hNat, hLay, hVIdx, hVNe⟩ |
      ⟨inputs, wp, fp, hLoad, hNotNat, hWNoNat, hFNoNat⟩
    · let dep := 0
      let wit := pub.amount.val
      have hAfterV := faithful33_withdraw_syncS env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va da layout wp hMagic hRent hLoad hM0 hNat hIsW hNoFee
        hLay hWPlan hVIdx hDIdx hTrW hVK
      have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
        .base (.nativeWithdraw solana
          sp.host
          pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub ma va da layout wp
          rfl b.lamportBoundary (b.hRentEq rent hRent) (faithful33_before_sync b.entryLamports b.lamportsCarried) hWith hLoad hM0 hNat hPub hNoFee
          hLay hWPlan hVIdx hDIdx hVK rfl rfl hAfterV)
      refine ⟨dep, wit, hBase, fun _ => ?_⟩
      obtain ⟨r, hrMem, hCall⟩ := submitted
      exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
        Or.inl ⟨pub, hPub, Or.inl rfl⟩⟩⟩
    · let dep := 0
      let wit := pub.fee_amount.val
      have hAfterV := faithful33_transfer_fee_syncS env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va pa layout fp hMagic hRent hLoad hM0 hNat hNotW hFee
        hLay hFPlan hVIdx hPIdx hTrF hVK
      have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
        .base (.nativeTransferFee solana
          sp.host
          pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub ma va pa layout fp
          rfl b.lamportBoundary (b.hRentEq rent hRent) (faithful33_before_sync b.entryLamports b.lamportsCarried) hWith hLoad hM0 hNat hPub hNotW hFee
          hLay hFPlan hVIdx hPIdx hVK rfl rfl hAfterV)
      refine ⟨dep, wit, hBase, fun _ => ?_⟩
      obtain ⟨r, hrMem, hCall⟩ := submitted
      exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
        Or.inr ⟨pub, hPub, rfl⟩⟩⟩
    · let dep := 0
      let wit := pub.amount.val + pub.fee_amount.val
      obtain ⟨hAlias, hAfterV⟩ := faithful33_withdraw_fee_syncS env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va da pa layout wp fp hMagic hRent hLoad
        hM0 hNat hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVK
      have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
        .base (.nativeWithdrawFee solana
          sp.host
          pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub ma va da pa layout wp fp
          rfl b.lamportBoundary (b.hRentEq rent hRent) (faithful33_before_sync b.entryLamports b.lamportsCarried) hWith hLoad hM0 hNat hPub hIsW hFee
          hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVK hAlias rfl rfl hAfterV)
      refine ⟨dep, wit, hBase, fun _ => ?_⟩
      obtain ⟨r, hrMem, hCall⟩ := submitted
      exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
        Or.inl ⟨pub, hPub, Or.inr rfl⟩⟩⟩
    · exact False.elim (hBad (.terminalNoFeeTransfer clock rent inputs pub hMagic hLoad hNat hPub hNoFee))
    · exact False.elim (hBad (.terminalOtherNativeVault clock rent inputs layout va hMagic hLoad hNat hLay hVIdx hVNe))
    · exact False.elim (hBad (.terminalSpl clock rent inputs wp fp hMagic hLoad hNotNat hWNoNat hFNoNat))

#print axioms terminal_debit_projection
end AspisE2E.PortH.RuntimeNP
