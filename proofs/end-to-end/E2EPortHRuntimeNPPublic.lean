import E2EPortHRuntimeNPCredits

/-! Connect physical credits to the public request using the actual terminal plans. -/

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

theorem asq8_magic {data : Slice U8}
    (h : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]) :
    HasPoolMagic data 65#u8 83#u8 81#u8 56#u8 := by
  unfold HasPoolMagic
  simp only [core.slice.index.Slice.index]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  dsimp only
  split
  · refine ⟨_, rfl, ?_⟩
    simpa [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse] using h
  · have hn := congrArg List.length h
    simp only [List.length_take, List.length_cons, List.length_nil] at hn
    rename_i hlt
    change ¬ (4 : Nat) ≤ data.val.length at hlt
    omega

def credited (root : Execution21) (vaultKey key : solana_pubkey.Pubkey)
    (addr : Array U8 32#usize) (units : U32) : Prop :=
  0 < units.val ∧ key ≠ vaultKey ∧ solana_pubkey.Pubkey.new_from_array addr = .ok key ∧
  (root.post key).copied_lamports.val = (root.pre key).copied_lamports.val + units.val * NATIVE_SOL_UNIT

def exactDebit (root : Execution21) (vaultKey : solana_pubkey.Pubkey) (units : Nat) : Prop :=
  (root.post vaultKey).copied_lamports.val + units * NATIVE_SOL_UNIT = (root.pre vaultKey).copied_lamports.val

def paid (root : Execution21) (vaultKey : solana_pubkey.Pubkey) (inputs : pair_forest.TerminalInputsV1) : Prop :=
  (∃ pub dest, inputs.request.public = .Withdrawal pub ∧
    exactDebit root vaultKey (pub.amount.val + pub.fee_amount.val) ∧
    credited root vaultKey dest pub.destination_token_account pub.amount ∧
    (pub.fee_amount = 0#u32 ∨ ∃ payout, dest ≠ payout ∧
      credited root vaultKey payout pub.fee_payout_token_account pub.fee_amount)) ∨
  (∃ pub payout, inputs.request.public = .PrivateTransfer pub ∧
    exactDebit root vaultKey pub.fee_amount.val ∧
    credited root vaultKey payout pub.fee_payout_token_account pub.fee_amount)

set_option maxHeartbeats 900000 in
theorem terminal_debit_paid
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (hTake : instruction_data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (hDebit : (root.post vaultKey).copied_lamports.val < (root.pre vaultKey).copied_lamports.val) :
    ∃ inputs, pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧ paid root vaultKey inputs := by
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
    · obtain ⟨hDb, hCd⟩ := withdraw_credit env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va da layout wp hRent hLoad hM0 hNat hNoFee hLay hWPlan
        hVIdx hDIdx hTrW
      obtain ⟨va', da', dest, hints, wp', he, hv, hd, hAddr, _, hPlan⟩ :=
        plan_terminal_withdrawal_native_spec program_id accounts ma inputs.master inputs.request
          layout.token_start inputs.hints rent (some (.Native wp)) pub hPub hWPlan
      cases he
      have : va' = va := Result.ok_injective (hv.symm.trans hVIdx); subst va'
      have : da' = da := Result.ok_injective (hd.symm.trans hDIdx); subst da'
      obtain ⟨_, _, hPos, _, _, _, _, _, _, _, hKey, hNe, _, _, _, _, _, _, _, _, _, _, _, hAmt, _⟩ :=
        plan_native_withdrawal_spec pkNe pkEq program_id ma.key inputs.master.identity va da dest
          pub.amount (some hints) rent wp hPlan
      rw [← hKey] at hAddr
      rw [hAmt] at hCd hDb
      have hZero := (load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad).1 pub hPub
      have hz := hZero.2
      rw [hNoFee] at hz
      have heq : pub.fee_amount = 0#u32 := by simpa using hz.symm
      subst vaultKey
      exact ⟨inputs, hLoad, hNat, Or.inl ⟨pub, da.key, hPub, by rw [heq]; exact hDb,
        ⟨hPos, Ne.symm hNe, hAddr, hCd⟩, Or.inl heq⟩⟩
    · obtain ⟨hDb, hCp⟩ := transfer_credit env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va pa layout fp hRent hLoad hM0 hNat hNotW hLay hFPlan
        hVIdx hPIdx hTrF
      rw [hNotW, hFee] at hFPlan
      obtain ⟨raw, heq, hRaw⟩ := plan_terminal_fee_after_none_native_spec program_id accounts ma
        inputs.master inputs.request layout.token_start inputs.hints false (some (.Native fp)) rent hFPlan
      cases heq
      obtain ⟨amt, addr, va'', pa', payout, hints', fp'', he', hFeeData, hv', hp, hPAddr, _, hRawPlan⟩ :=
        plan_terminal_fee_native_spec program_id accounts ma inputs.master inputs.request
          layout.token_start inputs.hints false rent (.Native fp) hRaw
      cases he'
      unfold pair_forest.terminal_fee_v1 at hFeeData
      rw [hPub] at hFeeData
      obtain ⟨hUnits, hBytes⟩ := Prod.mk.inj (Result.ok_injective hFeeData)
      subst amt; subst addr
      have : va'' = va := Result.ok_injective (hv'.symm.trans hVIdx); subst va''
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      have : pa' = pa := Result.ok_injective (hp.symm.trans hPIdx); subst pa'
      obtain ⟨_, _, hFPos, _, _, _, _, _, _, _, hPKey, hPNe, _, _, _, _, _, _, _, _, _, _, _, hFAmt, _⟩ :=
        plan_native_withdrawal_spec pkNe pkEq program_id ma.key inputs.master.identity va pa payout
          pub.fee_amount (some hints') rent fp hRawPlan
      rw [← hPKey] at hPAddr
      rw [hFAmt] at hCp hDb
      subst vaultKey
      exact ⟨inputs, hLoad, hNat, Or.inr ⟨pub, pa.key, hPub, hDb, hFPos, Ne.symm hPNe, hPAddr, hCp⟩⟩
    · obtain ⟨hDb, hCd, hCp, hDist⟩ := double_credit env program_id vaultKey rentMin accounts instruction_data
        root hSucc hProc b rent inputs ma va da pa layout wp fp hRent hLoad hM0 hNat hIsW hLay hWPlan
        hFPlan hVIdx hDIdx hPIdx hTrW hTrF
      obtain ⟨va', da', dest, hints, wp', he, hv, hd, hAddr, _, hPlan⟩ :=
        plan_terminal_withdrawal_native_spec program_id accounts ma inputs.master inputs.request
          layout.token_start inputs.hints rent (some (.Native wp)) pub hPub hWPlan
      cases he
      have : va' = va := Result.ok_injective (hv.symm.trans hVIdx); subst va'
      have : da' = da := Result.ok_injective (hd.symm.trans hDIdx); subst da'
      obtain ⟨_, _, hPos, _, _, _, _, _, _, _, hKey, hNe, _, _, _, _, _, _, _, _, _, _, _, hAmt, _⟩ :=
        plan_native_withdrawal_spec pkNe pkEq program_id ma.key inputs.master.identity va da dest
          pub.amount (some hints) rent wp hPlan
      rw [← hKey] at hAddr
      rw [hAmt] at hCd hDb
      rw [hIsW, hFee] at hFPlan
      obtain ⟨raw, _, hRaw, _, _, _, hAmtRaw, _⟩ := plan_terminal_fee_after_withdrawal_native_spec
        program_id accounts ma inputs.master inputs.request layout.token_start inputs.hints wp fp rent hFPlan
      rw [hAmtRaw] at hCp hDb
      obtain ⟨amt, addr, va'', pa', payout, hints', fp'', he', hFeeData, hv', hp, hPAddr, _, hRawPlan⟩ :=
        plan_terminal_fee_native_spec program_id accounts ma inputs.master inputs.request
          layout.token_start inputs.hints true rent (.Native raw) hRaw
      cases he'
      unfold pair_forest.terminal_fee_v1 at hFeeData
      rw [hPub] at hFeeData
      obtain ⟨hUnits, hBytes⟩ := Prod.mk.inj (Result.ok_injective hFeeData)
      subst amt; subst addr
      have : va'' = va := Result.ok_injective (hv'.symm.trans hVIdx); subst va''
      simp only [↓reduceIte] at hp
      have : pa' = pa := Result.ok_injective (hp.symm.trans hPIdx); subst pa'
      obtain ⟨_, _, hFPos, _, _, _, _, _, _, _, hPKey, hPNe, _, _, _, _, _, _, _, _, _, _, _, hFAmt, _⟩ :=
        plan_native_withdrawal_spec pkNe pkEq program_id ma.key inputs.master.identity va pa payout
          pub.fee_amount (some hints') rent raw hRawPlan
      rw [← hPKey] at hPAddr
      rw [hFAmt] at hCp hDb
      subst vaultKey
      exact ⟨inputs, hLoad, hNat, Or.inl ⟨pub, da.key, hPub, by unfold exactDebit; rw [Nat.add_mul]; exact hDb,
        ⟨hPos, Ne.symm hNe, hAddr, hCd⟩, Or.inr ⟨pa.key, hDist, hFPos, Ne.symm hPNe, hPAddr, hCp⟩⟩⟩
    · exact False.elim (hBad (.terminalNoFeeTransfer clock rent inputs pub hMagic hLoad hNat hPub hNoFee))
    · exact False.elim (hBad (.terminalOtherNativeVault clock rent inputs layout va hMagic hLoad hNat hLay hVIdx hVNe))
    · exact False.elim (hBad (.terminalSpl clock rent inputs wp fp hMagic hLoad hNotNat hWNoNat hFNoNat))

#print axioms asq8_magic
#print axioms terminal_debit_paid
end AspisE2E.PortH.RuntimeNP
