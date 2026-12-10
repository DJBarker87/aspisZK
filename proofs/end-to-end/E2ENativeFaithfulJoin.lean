import E2ERuntimeFaithfulVaultEffect
import E2ENativeMultiIxSolvency
import E2ENativeWithdrawNonVacuity

/-!
# M-F1-9 Round 4: Unaided Soundness-Custody Join with R4 Derived from `RuntimeFaithfulPool33` and R3 Removed

Replaces BOTH:
1. **R4 (`RuntimePoolVaultEffect`)**: derived as a theorem (`runtimePoolVaultEffect33_of_faithful33`,
   `E2ERuntimeFaithfulVaultEffect.lean`) from the owner-adopted whole-entrypoint faithfulness row
   `AspisContracts.RuntimeFaithfulPool33` (`PoolInvocationEnv7.lean:441`, adopted 9 Dec 2026 with
   conditions discharged by `processTraceAt7_logged_writes_and_transfers_ok` at `:2012`) plus
   companion adopted rows (and 3 explicitly documented non-`RuntimeFaithfulPool33` facts:
   `ClusterRentMinAt`, `PoolLamportsCarried`, `UnsignedCopyTwoVaultReadback`).
2. **R3 ("at most one vault-touching top-level instruction per transaction")**: REMOVED in the
   multi-instruction join (`native_debits_backed_unaided_exhausted_faithful_multiIx` and
   `_with_kappa`), which lifts BOTH physical Native SOL vault conservation AND verifier debit-backing
   soundness over each committed transaction's ordered list of top-level instructions
   `t.1.instructions : List Execution21` (`Thread21`), allowing arbitrarily many vault-touching
   top-level instructions per transaction!

We also provide:
- The direct 1-to-1 single-step replacement (`native_debits_backed_unaided_exhausted_faithful` and
  `_with_kappa`) for exact BEFORE/AFTER comparison against Round 3's
  `native_debits_backed_unaided_exhausted`;
- Whole-premise 15-account non-vacuity (`faithful33_bundle_nativeWithdraw_nonvacuous_real15` and
  `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15`) relative to the
  explicitly listed SDK rows.

**Explicit scope limits**:
- Unaided adversary only (`adv : Adversary Bytes State EntryContext`, no honest-prover oracle /
  honest users' proofs; redirect is F2).
- Does NOT conclude "funds are safe", "no theft", or "no double spend" (M-F1-5 and M-F1-6 are open).

Zero `sorry`, zero new axioms, zero `native_decide`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.FaithfulJoin

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.State.Fold8
open AspisSequenceInvariants.NativeBounds32
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody
open AspisE2E.NativeJoin
open AspisE2E.Exhaustiveness
open AspisE2E.FaithfulVaultEffect

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. `VaultProjectedNativeTxClass33` & Solvency / Witness Backing -/

/-- Extends `VaultProjectedNativeTxClass` with `nonDebitingPoolTx` (derived for all 8
`PoolVaultDisjointCall` cases directly from `RuntimeFaithfulPool33` + adopted
`PoolCpiOwnerWriteRow` + adopted `poolFrame12`). -/
inductive VaultProjectedNativeTxClass33
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) : Prop where
  | base (hBase : VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit) :
      VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dep wit
  | nonDebitingPoolTx
      (hCommitted : t.1.committed = true)
      (hNonDeb : NonDebitingVaultTransition program_id vaultKey t.1.before t.1.after)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dep wit

/-- Oracle-linked counterpart of `VaultProjectedNativeTxClass33`. -/
def VaultProjectedOracleNativeTxClass33
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) (c : EntryContext) : Prop :=
  VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dep wit ∧
  (wit = 0 ∨
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
      (inputs : pair_forest.TerminalInputsV1),
      OracleTerminalVerifierCall H program_id accounts instruction_data c ∧
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      ( (∃ pub, inputs.request.public = .Withdrawal pub ∧
          (wit = pub.amount.val ∨ wit = pub.amount.val + pub.fee_amount.val)) ∨
        (∃ pub, inputs.request.public = .PrivateTransfer pub ∧
          wit = pub.fee_amount.val) ))

theorem vault_projected33_step_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin dep wit : Nat)
    (t : ObservedTransaction13)
    (hRentPos : 0 < rentMin)
    (hCls : VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dep wit)
    (hShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent : rentMin ≤ (t.1.before vaultKey).copied_lamports.val) :
    NativeVaultShape program_id (t.1.after vaultKey) ∧
    rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
    (t.1.before vaultKey).copied_lamports.val + dep * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + wit * NATIVE_SOL_UNIT := by
  cases hCls with
  | base hB =>
    exact vault_projected_layer2_all_kinds_additive program_id vaultKey rentMin dep wit t
      hRentPos hB hShape hRent
  | nonDebitingPoolTx _ hNonDeb hDep hWit =>
    obtain ⟨hAfterShape, hLe⟩ := hNonDeb hShape
    subst hDep; subst hWit
    exact ⟨hAfterShape, le_trans hRent hLe, by simpa using hLe⟩

theorem vault_projected33_sequence_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (fun t dw =>
      VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) ts deltas) :
    NativeVaultShape program_id (after vaultKey) ∧
    rentMin ≤ (after vaultKey).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion vaultKey deltas before after := by
  induction hClasses generalizing before with
  | nil =>
    rcases hThread with rfl
    exact ⟨hInitShape, hInitRent, by simp [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn]⟩
  | @cons t dw ts deltas hHead hTail ih =>
    rcases dw with ⟨d, w⟩
    rcases hThread with ⟨rfl, hRestThread⟩
    obtain ⟨hMidShape, hMidRent, hStep⟩ :=
      vault_projected33_step_solvency_additive program_id vaultKey rentMin d w t
        hRentPos hHead hInitShape hInitRent
    obtain ⟨hEndShape, hEndRent, hRest⟩ := ih t.1.after hMidShape hMidRent hRestThread
    refine ⟨hEndShape, hEndRent, ?_⟩
    unfold NativeAdditiveSolvencyConclusion at hRest ⊢
    simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
    omega

theorem vault_projected33_step_backed_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat)
    (runs : List (Submission Bytes State EntryContext Bool))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hrMem : r ∈ runs)
    (hrRep : r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hCls : VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin t dep wit r.context) :
    NativeDebitBackedByWitness D d wit r coins := by
  cases hCls.1 with
  | base hB =>
    exact vault_projected_step_backed_of_not_rustFails D d ContractAny H program_id vaultKey
      rentMin t dep wit runs r coins hrMem hrRep hno ⟨hB, hCls.2⟩
  | nonDebitingPoolTx _ _ _ hWit =>
    exact Or.inl hWit

private theorem shadow_reply_eq_fj
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

/-! ## 2. Pool-Call Exhaustiveness Derived Directly from `RuntimeFaithfulPool33` (NO R4 Hypothesis!) -/

/-- **Pool-Call Exhaustiveness from Adopted `RuntimeFaithfulPool33`**:
Given a top-level Pool invocation `root : Execution21` (`root.RootSuccess`) whose `processor.process_instruction`
succeeds and obeys `FaithfulPoolVaultBundle frozenSyscalls7` (with NO R4 hypothesis!), derives
`∃ dep wit, VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit`. -/
theorem pool_call_exhaustiveness_from_faithful33
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey)) :
    ∃ dep wit, VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit := by
  have hEff := runtimePoolVaultEffect33_of_faithful33 program_id vaultKey rentMin accounts instruction_data
    root hSucc hOk b
  have pkNe : PubkeyNeContract := pkNe_of_eqRow b.eqRow
  have pkEq : PubkeyEqContract := pkEq_of_eqRow b.eqRow
  have vecEmpty : VecIsEmptyContract := vecEmpty_of_stdlib
  obtain ⟨dep, wit, hCase⟩ :=
    process_instruction_native_vault_exhaustive pkNe vecEmpty program_id vaultKey
      accounts instruction_data hOk
  cases hCase with
  | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
    have hNatAll : ∀ inp,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
        vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
      intro inp hL
      have hEq := core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hLoad))
      rw [hEq]; exact hNat
    obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
      deposit_entrypoint_forward_run_layer1
        solana pkNe vecEmpty program_id accounts instruction_data rent () () hEntry hNatAll
    have hInEq : inputs' = inputs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
      exact core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hLoad))
    subst inputs'
    have hMEq : master' = master0 := Result.ok_injective (hM'.symm.trans hMaster0)
    rw [hMEq] at hPda'
    have hVK : plan1.vault = vaultKey := congrArg Prod.fst (Result.ok_injective (hPda'.symm.trans hVaultPda))
    obtain ⟨hBV, hAV⟩ := hEff.hDepositSync rent inputs plan1 infos source_after vault_after hShape hMagic hRent hFwd hVK
    exact ⟨dep, wit, .base (.nativeDeposit solana pkNe vecEmpty accounts instruction_data rent () ()
      inputs plan1 infos source_after vault_after rfl hEntry hFwd hVK hDep hWit hBV hAV)⟩
  | nativeWithdraw clock rent inputs pub mA vA dA lay wp
      hM hClk hRent hTerm hLoad hMa hNat hPub hW hNoF hLay hWPlan hVIdx hDIdx hVaultEq hTr hDep hWit =>
    have hAfterV := hEff.hWithdrawSync rent inputs mA vA dA lay wp hM hRent hLoad hMa hNat hW hNoF
      hLay hWPlan hVIdx hDIdx hTr hVaultEq
    exact ⟨dep, wit, .base (.nativeWithdraw solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA lay wp
      rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hNoF
      hLay hWPlan hVIdx hDIdx hVaultEq hDep hWit hAfterV)⟩
  | nativeTransferFee clock rent inputs pub mA vA pA lay fp
      hM hClk hRent hTerm hLoad hMa hNat hPub hNoW hHasF hLay hFPlan hVIdx hPIdx hVaultEq hTr hDep hWit =>
    have hAfterV := hEff.hTransferFeeSync rent inputs mA vA pA lay fp hM hRent hLoad hMa hNat hNoW hHasF
      hLay hFPlan hVIdx hPIdx hTr hVaultEq
    exact ⟨dep, wit, .base (.nativeTransferFee solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA pA lay fp
      rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hNoW hHasF
      hLay hFPlan hVIdx hPIdx hVaultEq hDep hWit hAfterV)⟩
  | nativeWithdrawFee clock rent inputs pub mA vA dA pA lay wp fp
      hM hClk hRent hTerm hLoad hMa hNat hPub hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hTrW hTrF hDep hWit =>
    obtain ⟨hAlias, hAfterV⟩ := hEff.hWithdrawFeeSync rent inputs mA vA dA pA lay wp fp hM hRent hLoad
      hMa hNat hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVaultEq
    exact ⟨dep, wit, .base (.nativeWithdrawFee solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA pA lay wp fp
      rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hW hHasF
      hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hAlias hDep hWit hAfterV)⟩
  | vaultDisjoint hDisj hDep hWit =>
    exact ⟨dep, wit, .nonDebitingPoolTx rfl (hEff.hDisjointNonDebiting hDisj) hDep hWit⟩

/-- Oracle-aligned pool-call exhaustiveness from `RuntimeFaithfulPool33` + R5 (with R5 quantified
over `∃ r ∈ runs` so non-terminal calls need NO campaign submission!). -/
theorem pool_call_oracle_exhaustiveness_from_faithful33
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (runs : List (Submission Bytes State EntryContext Bool))
    (hSucc : root.RootSuccess)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (hCpi : ∀ (slot : U64) (rent : solana_rent.Rent),
      pair_forest.process_pair_forest_terminal_with_host_v1 solana
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data slot rent () () = .ok (.Ok (), (), ()) →
      ∃ r ∈ runs, OracleTerminalVerifierCall H program_id accounts instruction_data r.context) :
    ∃ dep wit,
      VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit ∧
      (0 < wit → ∃ r ∈ runs,
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin (ixAsObservedTx root) dep wit r.context) := by
  have hEff := runtimePoolVaultEffect33_of_faithful33 program_id vaultKey rentMin accounts instruction_data
    root hSucc hOk b
  have pkNe : PubkeyNeContract := pkNe_of_eqRow b.eqRow
  have pkEq : PubkeyEqContract := pkEq_of_eqRow b.eqRow
  have vecEmpty : VecIsEmptyContract := vecEmpty_of_stdlib
  obtain ⟨dep, wit, hCase⟩ :=
    process_instruction_native_vault_exhaustive pkNe vecEmpty program_id vaultKey
      accounts instruction_data hOk
  cases hCase with
  | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
    have hNatAll : ∀ inp,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
        vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
      intro inp hL
      have hEq := core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hLoad))
      rw [hEq]; exact hNat
    obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
      deposit_entrypoint_forward_run_layer1
        solana pkNe vecEmpty program_id accounts instruction_data rent () () hEntry hNatAll
    have hInEq : inputs' = inputs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
      exact core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hLoad))
    subst inputs'
    have hMEq : master' = master0 := Result.ok_injective (hM'.symm.trans hMaster0)
    rw [hMEq] at hPda'
    have hVK : plan1.vault = vaultKey := congrArg Prod.fst (Result.ok_injective (hPda'.symm.trans hVaultPda))
    obtain ⟨hBV, hAV⟩ := hEff.hDepositSync rent inputs plan1 infos source_after vault_after hShape hMagic hRent hFwd hVK
    refine ⟨dep, wit, .base (.nativeDeposit solana pkNe vecEmpty accounts instruction_data rent () ()
      inputs plan1 infos source_after vault_after rfl hEntry hFwd hVK hDep hWit hBV hAV), fun hPos => by omega⟩
  | nativeWithdraw clock rent inputs pub mA vA dA lay wp
      hM hClk hRent hTerm hLoad hMa hNat hPub hW hNoF hLay hWPlan hVIdx hDIdx hVaultEq hTr hDep hWit =>
    have hAfterV := hEff.hWithdrawSync rent inputs mA vA dA lay wp hM hRent hLoad hMa hNat hW hNoF
      hLay hWPlan hVIdx hDIdx hTr hVaultEq
    have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
      .base (.nativeWithdraw solana
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA lay wp
        rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hNoF
        hLay hWPlan hVIdx hDIdx hVaultEq hDep hWit hAfterV)
    refine ⟨dep, wit, hBase, fun _ => ?_⟩
    obtain ⟨r, hrMem, hCall⟩ := hCpi clock.slot rent hTerm
    exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
      Or.inl ⟨pub, hPub, Or.inl hWit⟩⟩⟩
  | nativeTransferFee clock rent inputs pub mA vA pA lay fp
      hM hClk hRent hTerm hLoad hMa hNat hPub hNoW hHasF hLay hFPlan hVIdx hPIdx hVaultEq hTr hDep hWit =>
    have hAfterV := hEff.hTransferFeeSync rent inputs mA vA pA lay fp hM hRent hLoad hMa hNat hNoW hHasF
      hLay hFPlan hVIdx hPIdx hTr hVaultEq
    have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
      .base (.nativeTransferFee solana
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA pA lay fp
        rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hNoW hHasF
        hLay hFPlan hVIdx hPIdx hVaultEq hDep hWit hAfterV)
    refine ⟨dep, wit, hBase, fun _ => ?_⟩
    obtain ⟨r, hrMem, hCall⟩ := hCpi clock.slot rent hTerm
    exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
      Or.inr ⟨pub, hPub, hWit⟩⟩⟩
  | nativeWithdrawFee clock rent inputs pub mA vA dA pA lay wp fp
      hM hClk hRent hTerm hLoad hMa hNat hPub hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hTrW hTrF hDep hWit =>
    obtain ⟨hAlias, hAfterV⟩ := hEff.hWithdrawFeeSync rent inputs mA vA dA pA lay wp fp hM hRent hLoad
      hMa hNat hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVaultEq
    have hBase : VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx root) dep wit :=
      .base (.nativeWithdrawFee solana
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        pkNe pkEq accounts instruction_data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA pA lay wp fp
        rfl hEff.hRow (hEff.hRentEq rent hRent) hEff.hBeforeSync hTerm hLoad hMa hNat hPub hW hHasF
        hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hAlias hDep hWit hAfterV)
    refine ⟨dep, wit, hBase, fun _ => ?_⟩
    obtain ⟨r, hrMem, hCall⟩ := hCpi clock.slot rent hTerm
    exact ⟨r, hrMem, hBase, Or.inr ⟨accounts, instruction_data, inputs, hCall, hLoad,
      Or.inl ⟨pub, hPub, Or.inr hWit⟩⟩⟩
  | vaultDisjoint hDisj hDep hWit =>
    exact ⟨dep, wit, .nonDebitingPoolTx rfl (hEff.hDisjointNonDebiting hDisj) hDep hWit,
      fun hPos => by omega⟩

/-! ## 3. Single-Step AFTER Corollary (Direct 1-to-1 Replacement of Round 3: R4 Replaced by `RuntimeFaithfulPool33`) -/

/-- Direct 1-to-1 replacement of Round 3's `RuntimeOracleTxExecutionModel`: R4 (`RuntimePoolVaultEffect`)
is REMOVED and replaced by `FaithfulPoolVaultBundle frozenSyscalls7` (centered on adopted
`AspisContracts.RuntimeFaithfulPool33`) on the transaction's top-level Pool invocation `root`. -/
structure RuntimeFaithfulOracleTxModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (c : EntryContext) : Prop where
  hRollback : RuntimeAbortedRollback vaultKey t
  hOutside : RuntimeOutsideOwnership program_id vaultKey t
  hPoolCall :
    t.1.committed = true →
    ¬ txNoCallTo program_id t.1 →
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
      (root : Execution21),
      root.RootSuccess ∧
      root.pre = t.1.before ∧
      root.post vaultKey = t.1.after vaultKey ∧
      processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()) ∧
      Nonempty (FaithfulPoolVaultBundle frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data root) ∧
      RuntimePoolVerifierCpi H program_id accounts instruction_data c

def RuntimeFaithfulCampaignModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  List.Forall₂ (fun t r =>
    RuntimeFaithfulOracleTxModel H program_id vaultKey rentMin t r.context) ts runs

private theorem singleStep_tx_exhaustiveness_from_faithful33
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (c : EntryContext)
    (hShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hRt : RuntimeFaithfulOracleTxModel H program_id vaultKey rentMin t c) :
    ∃ dep wit, VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin t dep wit c := by
  cases hCom : t.1.committed with
  | false =>
    exact ⟨0, 0, .base (.failedTx hCom (hRt.hRollback hCom) rfl rfl), Or.inl rfl⟩
  | true =>
    by_cases hNo : txNoCallTo program_id t.1
    · exact ⟨0, 0, .base (.outsideDonation hCom hNo hRt.hOutside rfl rfl), Or.inl rfl⟩
    · obtain ⟨accounts, data, root, hSucc, hPreEq, hPostV, hOk, ⟨b⟩, hCpi⟩ := hRt.hPoolCall hCom hNo
      have hShapeRoot : NativeVaultShape program_id (root.pre vaultKey) := by rw [hPreEq]; exact hShape
      have hEff := runtimePoolVaultEffect33_of_faithful33 program_id vaultKey rentMin accounts data
        root hSucc hOk b
      have pkNe : PubkeyNeContract := pkNe_of_eqRow b.eqRow
      have pkEq : PubkeyEqContract := pkEq_of_eqRow b.eqRow
      have vecEmpty : VecIsEmptyContract := vecEmpty_of_stdlib
      obtain ⟨dep, wit, hCase⟩ :=
        process_instruction_native_vault_exhaustive pkNe vecEmpty program_id vaultKey
          accounts data hOk
      cases hCase with
      | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
        have hNatAll : ∀ inp,
            pair_forest.load_deposit_inputs_v1 program_id accounts data = .ok (.Ok inp) →
            vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
          intro inp hL
          have hEq := core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hLoad))
          rw [hEq]; exact hNat
        obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
          deposit_entrypoint_forward_run_layer1
            solana pkNe vecEmpty program_id accounts data rent () () hEntry hNatAll
        have hInEq : inputs' = inputs := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
          exact core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hLoad))
        subst inputs'
        have hMEq : master' = master0 := Result.ok_injective (hM'.symm.trans hMaster0)
        rw [hMEq] at hPda'
        have hVK : plan1.vault = vaultKey := congrArg Prod.fst (Result.ok_injective (hPda'.symm.trans hVaultPda))
        obtain ⟨hBV, hAV⟩ := hEff.hDepositSync rent inputs plan1 infos source_after vault_after hShapeRoot hMagic hRent hFwd hVK
        rw [hPreEq] at hBV
        rw [hPostV] at hAV
        exact ⟨dep, wit, .base (.nativeDeposit solana pkNe vecEmpty accounts data rent () ()
          inputs plan1 infos source_after vault_after hCom hEntry hFwd hVK hDep hWit hBV hAV), Or.inl hWit⟩
      | nativeWithdraw clock rent inputs pub mA vA dA lay wp
          hM hClk hRent hTerm hLoad hMa hNat hPub hW hNoF hLay hWPlan hVIdx hDIdx hVaultEq hTr hDep hWit =>
        have hAfterV := hEff.hWithdrawSync rent inputs mA vA dA lay wp hM hRent hLoad hMa hNat hW hNoF
          hLay hWPlan hVIdx hDIdx hTr hVaultEq
        rw [hPreEq, hPostV] at hAfterV
        have hBS : ∀ i acc lam, Slice.index_usize accounts i = .ok acc →
            solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
            (t.1.before acc.key).copied_lamports = lam := by
          intro i acc lam hi hl; rw [← hPreEq]; exact hEff.hBeforeSync i acc lam hi hl
        exact ⟨dep, wit, .base (.nativeWithdraw solana
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          pkNe pkEq accounts data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA lay wp
          hCom hEff.hRow (hEff.hRentEq rent hRent) hBS hTerm hLoad hMa hNat hPub hNoF
          hLay hWPlan hVIdx hDIdx hVaultEq hDep hWit hAfterV),
          Or.inr ⟨accounts, data, inputs, hCpi clock.slot rent hTerm, hLoad, Or.inl ⟨pub, hPub, Or.inl hWit⟩⟩⟩
      | nativeTransferFee clock rent inputs pub mA vA pA lay fp
          hM hClk hRent hTerm hLoad hMa hNat hPub hNoW hHasF hLay hFPlan hVIdx hPIdx hVaultEq hTr hDep hWit =>
        have hAfterV := hEff.hTransferFeeSync rent inputs mA vA pA lay fp hM hRent hLoad hMa hNat hNoW hHasF
          hLay hFPlan hVIdx hPIdx hTr hVaultEq
        rw [hPreEq, hPostV] at hAfterV
        have hBS : ∀ i acc lam, Slice.index_usize accounts i = .ok acc →
            solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
            (t.1.before acc.key).copied_lamports = lam := by
          intro i acc lam hi hl; rw [← hPreEq]; exact hEff.hBeforeSync i acc lam hi hl
        exact ⟨dep, wit, .base (.nativeTransferFee solana
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          pkNe pkEq accounts data clock.slot rent () () () () b.lamportPost inputs pub mA vA pA lay fp
          hCom hEff.hRow (hEff.hRentEq rent hRent) hBS hTerm hLoad hMa hNat hPub hNoW hHasF
          hLay hFPlan hVIdx hPIdx hVaultEq hDep hWit hAfterV),
          Or.inr ⟨accounts, data, inputs, hCpi clock.slot rent hTerm, hLoad, Or.inr ⟨pub, hPub, hWit⟩⟩⟩
      | nativeWithdrawFee clock rent inputs pub mA vA dA pA lay wp fp
          hM hClk hRent hTerm hLoad hMa hNat hPub hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hTrW hTrF hDep hWit =>
        obtain ⟨hAlias, hAfterV⟩ := hEff.hWithdrawFeeSync rent inputs mA vA dA pA lay wp fp hM hRent hLoad
          hMa hNat hW hHasF hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVaultEq
        rw [hPreEq] at hAlias
        rw [hPreEq, hPostV] at hAfterV
        have hBS : ∀ i acc lam, Slice.index_usize accounts i = .ok acc →
            solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
            (t.1.before acc.key).copied_lamports = lam := by
          intro i acc lam hi hl; rw [← hPreEq]; exact hEff.hBeforeSync i acc lam hi hl
        exact ⟨dep, wit, .base (.nativeWithdrawFee solana
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          pkNe pkEq accounts data clock.slot rent () () () () b.lamportPost inputs pub mA vA dA pA lay wp fp
          hCom hEff.hRow (hEff.hRentEq rent hRent) hBS hTerm hLoad hMa hNat hPub hW hHasF
          hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hAlias hDep hWit hAfterV),
          Or.inr ⟨accounts, data, inputs, hCpi clock.slot rent hTerm, hLoad, Or.inl ⟨pub, hPub, Or.inr hWit⟩⟩⟩
      | vaultDisjoint hDisj hDep hWit =>
        have hND : NonDebitingVaultTransition program_id vaultKey t.1.before t.1.after := by
          intro hS
          have h := hEff.hDisjointNonDebiting hDisj (by rw [hPreEq]; exact hS)
          rw [hPreEq, hPostV] at h; exact h
        exact ⟨dep, wit, .nonDebitingPoolTx hCom hND hDep hWit, Or.inl hWit⟩

private theorem faithful_campaign_exhaustiveness_list
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (before after : PhysicalAccountState)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hRt : RuntimeFaithfulCampaignModel H program_id vaultKey rentMin ts runs) :
    ∃ deltas : List (Nat × Nat),
      deltas.length = ts.length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) ts deltas ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        (ts.zip deltas) runs := by
  induction hRt generalizing before with
  | nil =>
    exact ⟨[], rfl, List.Forall₂.nil, List.Forall₂.nil⟩
  | @cons t r restTs restRuns hHead hTail ih =>
    obtain ⟨hPreEq, hTailThread⟩ := hThread
    subst hPreEq
    obtain ⟨dep, wit, hCls⟩ :=
      singleStep_tx_exhaustiveness_from_faithful33 H program_id vaultKey rentMin t r.context
        hInitShape hHead
    obtain ⟨hMidShape, hMidRent, _⟩ :=
      vault_projected33_step_solvency_additive program_id vaultKey rentMin dep wit t
        hRentPos hCls.1 hInitShape hInitRent
    obtain ⟨restDs, hLen, hRestBase, hRestOracle⟩ :=
      ih t.1.after hMidShape hMidRent hTailThread
    exact ⟨(dep, wit) :: restDs, by simp [hLen],
      List.Forall₂.cons hCls.1 hRestBase,
      List.Forall₂.cons hCls hRestOracle⟩

private theorem forall₂_backed_of_faithful33
    {D : LiteralByteProtocol.Decoder} {d : Input}
    {H : Bytes → State} {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {ts : List ObservedTransaction13} {deltas : List (Nat × Nat)}
    {runs : List (Submission Bytes State EntryContext Bool)}
    {coins : GSConcreteByteDecoderBank.RawCoins}
    (hlen : deltas.length = ts.length)
    (hall : List.Forall₂ (fun td r =>
      VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
      (ts.zip deltas) runs)
    (hStep : ∀ t dep wit r, r ∈ runs →
      VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin t dep wit r.context →
      NativeDebitBackedByWitness D d wit r coins) :
    List.Forall₂ (fun dw r => NativeDebitBackedByWitness D d dw.2 r coins) deltas runs := by
  have hgo : ∀ (ts' : List ObservedTransaction13) (deltas' : List (Nat × Nat))
      (runs' : List (Submission Bytes State EntryContext Bool)), deltas'.length = ts'.length →
      (∀ r, r ∈ runs' → r ∈ runs) →
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        (ts'.zip deltas') runs' →
      List.Forall₂ (fun dw r => NativeDebitBackedByWitness D d dw.2 r coins) deltas' runs' := by
    intro ts'
    induction ts' with
    | nil =>
      intro deltas' runs' hlen' _ hall'
      cases deltas' with
      | nil => cases hall'; exact .nil
      | cons _ _ => simp at hlen'
    | cons t ts' ih =>
      intro deltas' runs' hlen' hsub hall'
      cases deltas' with
      | nil => simp at hlen'
      | cons dw deltas' =>
        cases runs' with
        | nil => cases hall'
        | cons r runs' =>
          cases hall' with
          | cons hhead htail =>
            exact .cons
              (hStep t dw.1 dw.2 r (hsub r (List.mem_cons_self ..)) hhead)
              (ih deltas' runs' (by simpa using hlen')
                (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')) htail)
  exact hgo ts deltas runs hlen (fun _ hr => hr) hall

/-- **Single-Step AFTER Corollary (R4 Replaced by Adopted `RuntimeFaithfulPool33`, Absorbed Bound)**:
Exact 1-to-1 replacement of Round 3's `native_debits_backed_unaided_exhausted`:
replaces R4 (`RuntimePoolVaultEffect`) with `AspisContracts.RuntimeFaithfulPool33` (via
`FaithfulPoolVaultBundle frozenSyscalls7` inside `RuntimeFaithfulCampaignModel`). -/
theorem native_debits_backed_unaided_exhausted_faithful
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeFaithfulCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  have hEx : ∀ H, ∃ dl : List (Nat × Nat),
      dl.length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) (ts H) dl ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip dl) (campaignRuns D d adv k H) :=
    fun H => faithful_campaign_exhaustiveness_list H program_id vaultKey rentMin hRentPos (ts H)
      (campaignRuns D d adv k H) (before H) (after H) (hInitShape H) (hInitRent H) (hThread H) (hRuntime H)
  let deltas : (Bytes → State) → List (Nat × Nat) := fun H => Classical.choose (hEx H)
  have hDeltasSpec : ∀ H,
      (deltas H).length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) (ts H) (deltas H) ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip (deltas H)) (campaignRuns D d adv k H) :=
    fun H => Classical.choose_spec (hEx H)
  have hDet : ∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) := fun H =>
    vault_projected33_sequence_solvency_additive program_id vaultKey rentMin (ts H) (deltas H)
      (before H) (after H) hRentPos (hInitShape H) (hInitRent H) (hThread H) (hDeltasSpec H).2.1
  have hLe : e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hShape, hRent, hAdd⟩ := hDet H
      refine ⟨hShape, hRent, hAdd, ?_⟩
      exact forall₂_backed_of_faithful33 (hDeltasSpec H).1 (hDeltasSpec H).2.2
        fun t dep wit r hrMem hCls =>
          vault_projected33_step_backed_of_not_rustFails D d ContractAny H program_id vaultKey
            rentMin t dep wit (campaignRuns D d adv k H) r coins hrMem
            (shadow_reply_eq_fj _ _ adv H k [] [] [] r hrMem) hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨deltas, fun H => ⟨(hDeltasSpec H).1, (hDeltasSpec H).2.2⟩, hDet,
    le_trans hLe (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)⟩

/-- Unabsorbed `+ kappa (Q + k * 1111)` variant of `native_debits_backed_unaided_exhausted_faithful`. -/
theorem native_debits_backed_unaided_exhausted_faithful_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeFaithfulCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have hEx : ∀ H, ∃ dl : List (Nat × Nat),
      dl.length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) (ts H) dl ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip dl) (campaignRuns D d adv k H) :=
    fun H => faithful_campaign_exhaustiveness_list H program_id vaultKey rentMin hRentPos (ts H)
      (campaignRuns D d adv k H) (before H) (after H) (hInitShape H) (hInitRent H) (hThread H) (hRuntime H)
  let deltas : (Bytes → State) → List (Nat × Nat) := fun H => Classical.choose (hEx H)
  have hDeltasSpec : ∀ H,
      (deltas H).length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin t dw.1 dw.2) (ts H) (deltas H) ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip (deltas H)) (campaignRuns D d adv k H) :=
    fun H => Classical.choose_spec (hEx H)
  have hDet : ∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) := fun H =>
    vault_projected33_sequence_solvency_additive program_id vaultKey rentMin (ts H) (deltas H)
      (before H) (after H) hRentPos (hInitShape H) (hInitRent H) (hThread H) (hDeltasSpec H).2.1
  have hLe : e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hShape, hRent, hAdd⟩ := hDet H
      refine ⟨hShape, hRent, hAdd, ?_⟩
      exact forall₂_backed_of_faithful33 (hDeltasSpec H).1 (hDeltasSpec H).2.2
        fun t dep wit r hrMem hCls =>
          vault_projected33_step_backed_of_not_rustFails D d ContractAny H program_id vaultKey
            rentMin t dep wit (campaignRuns D d adv k H) r coins hrMem
            (shadow_reply_eq_fj _ _ adv H k [] [] [] r hrMem) hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨deltas, fun H => ⟨(hDeltasSpec H).1, (hDeltasSpec H).2.2⟩, hDet,
    le_trans hLe (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve
      adv k Q hk budget g)⟩

/-! ## 4. R3-FREE Multi-Instruction AFTER Corollary (BOTH R4 Derived from `RuntimeFaithfulPool33` AND R3 Removed!) -/

/-- Multi-instruction transaction class with `VaultProjectedNativeTxClass33` and per-debit
oracle backing against ANY submission `r ∈ runs` (completely removing R3: a single transaction
may contain arbitrarily many vault-touching top-level instructions!). -/
inductive VaultProjectedMultiIxOracleTxClass33
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (ixDeltas : List (Nat × Nat))
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop where
  | aborted
      (hAborted : t.1.committed = false)
      (hRollback : t.1.rolledBack vaultKey = t.1.before vaultKey)
      (hNil : ixDeltas = []) :
      VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDeltas runs
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : t.1.entry vaultKey = t.1.before vaultKey)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (hIxs : List.Forall₂ (fun e dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dw.1 dw.2 ∧
        (0 < dw.2 → ∃ r ∈ runs,
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            (ixAsObservedTx e) dw.1 dw.2 r.context)) t.1.instructions ixDeltas) :
      VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDeltas runs

/-- Per-top-level-instruction runtime model using adopted `RuntimeFaithfulPool33` in place of R4,
and requiring a campaign submission `r ∈ runs` ONLY on `ASQ8` terminal calls (NOT on non-Pool or
non-terminal instructions). -/
structure RuntimeMultiIxFaithfulIxModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (e : Execution21)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop where
  hOutside :
    AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
      program_id vaultKey true (executionNoCallTo program_id e) e.pre e.post
  hPoolCall :
    ¬ executionNoCallTo program_id e →
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8),
      e.RootSuccess ∧
      processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()) ∧
      Nonempty (FaithfulPoolVaultBundle frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data e) ∧
      (∀ (slot : U64) (rent : solana_rent.Rent),
        pair_forest.process_pair_forest_terminal_with_host_v1 solana
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          program_id accounts instruction_data slot rent () () = .ok (.Ok (), (), ()) →
        ∃ r ∈ runs, OracleTerminalVerifierCall H program_id accounts instruction_data r.context)

/-- **R3-FREE, R4-DERIVED Multi-Instruction Transaction Runtime Model**:
- R1: aborted transactions roll back `vaultKey` (`RuntimeAtomic6`);
- Preprocessing preserves `vaultKey` (`RUNTIME_CUSTODY21.preprocess13`);
- Committed `t.1.instructions` are state-threaded by `Thread21`;
- Every top-level instruction `e ∈ t.1.instructions` obeys `RuntimeMultiIxFaithfulIxModel`
  (R2 for non-Pool instructions; adopted `RuntimeFaithfulPool33` + R5 for Pool instructions).
**NO single-vault-instruction-per-tx restriction (R3 removed!) and NO R4 hypothesis!** -/
structure RuntimeMultiIxFaithfulTxModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop where
  hRollback : RuntimeAbortedRollback vaultKey t
  hPreprocess : t.1.committed = true → t.1.entry vaultKey = t.1.before vaultKey
  hThread : t.1.committed = true → Thread21 t.1.instructions t.1.entry t.1.tentative
  hIxs : t.1.committed = true →
    ∀ e ∈ t.1.instructions, RuntimeMultiIxFaithfulIxModel H program_id vaultKey rentMin e runs

/-- Multi-instruction bad event for an unaided campaign: fails if EITHER deterministic Native SOL
vault conservation fails OR any instruction debit `dw = (dep, wit)` in `(txIxDeltas H).flatten`
with `0 < wit` lacks an accepting `AspisX1` campaign submission `r ∈ runs` with a valid extracted
`SpendRelation.Rspend` witness. -/
def e2eNativeMultiIxDebitsBad
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (txIxDeltas : (Bytes → State) → List (List (Nat × Nat)))
    (before after : (Bytes → State) → PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ (NativeVaultShape program_id (after H vaultKey) ∧
     rentMin ≤ (after H vaultKey).copied_lamports.val ∧
     NativeAdditiveSolvencyConclusion vaultKey
       ((txIxDeltas H).map fun ds => (sumDeposited ds, sumWithdrawn ds)) (before H) (after H) ∧
     NativeAdditiveSolvencyConclusion vaultKey (txIxDeltas H).flatten (before H) (after H) ∧
     ∀ dw ∈ (txIxDeltas H).flatten,
       dw.2 = 0 ∨ ∃ r ∈ campaignRuns D d adv k H, NativeDebitBackedByWitness D d dw.2 r coins)

def e2eNativeMultiIxDebitsFailureMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (txIxDeltas : (Bytes → State) → List (List (Nat × Nat)))
    (before after : (Bytes → State) → PhysicalAccountState)
    (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (e2eNativeMultiIxDebitsBad D d program_id vaultKey rentMin adv k
        txIxDeltas before after
        (extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g) coins)))

private theorem multiIx33_ix_list_exhaust_and_solvency
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (es : List Execution21)
    (runs : List (Submission Bytes State EntryContext Bool))
    (before after : PhysicalAccountState)
    (hShape0 : NativeVaultShape program_id (before vaultKey))
    (hRent0 : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Thread21 es before after)
    (hIxs : ∀ e ∈ es, RuntimeMultiIxFaithfulIxModel H program_id vaultKey rentMin e runs) :
    ∃ ixDeltas : List (Nat × Nat),
      List.Forall₂ (fun e dw =>
        VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dw.1 dw.2 ∧
        (0 < dw.2 → ∃ r ∈ runs,
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            (ixAsObservedTx e) dw.1 dw.2 r.context)) es ixDeltas ∧
      NativeVaultShape program_id (after vaultKey) ∧
      rentMin ≤ (after vaultKey).copied_lamports.val ∧
      (before vaultKey).copied_lamports.val + sumDeposited ixDeltas * NATIVE_SOL_UNIT ≤
        (after vaultKey).copied_lamports.val + sumWithdrawn ixDeltas * NATIVE_SOL_UNIT := by
  induction es generalizing before with
  | nil =>
    cases hThread
    exact ⟨[], List.Forall₂.nil, hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | cons e rest ih =>
    cases hThread with
    | cons _ _ _ _ hPreEq hTailTh =>
      subst hPreEq
      have hRtE := hIxs e (List.mem_cons_self ..)
      obtain ⟨dep, wit, hBaseE, hOrE⟩ : ∃ dep wit,
          VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dep wit ∧
          (0 < wit → ∃ r ∈ runs,
            VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
              (ixAsObservedTx e) dep wit r.context) := by
        by_cases hNo : executionNoCallTo program_id e
        · have hTxNo : txNoCallTo program_id (ixAsObservedTx e).1 :=
            (txNoCallTo_ixAsObservedTx program_id e).mpr hNo
          refine ⟨0, 0, .base (.outsideDonation rfl hTxNo (fun hCom _ hOwn hData hPos =>
            hRtE.hOutside hCom hNo hOwn hData hPos) rfl rfl), fun hPos => by omega⟩
        · obtain ⟨accounts, data, hSucc, hOk, ⟨b⟩, hCpi⟩ := hRtE.hPoolCall hNo
          exact pool_call_oracle_exhaustiveness_from_faithful33 H program_id vaultKey rentMin
            accounts data e runs hSucc hOk b hShape0 hCpi
      obtain ⟨hMidShape, hMidRent, hStep⟩ :=
        vault_projected33_step_solvency_additive program_id vaultKey rentMin dep wit (ixAsObservedTx e)
          hRentPos hBaseE hShape0 hRent0
      obtain ⟨restDs, hRestF2, hEndShape, hEndRent, hRestSolv⟩ :=
        ih e.post hMidShape hMidRent hTailTh (fun e' he' => hIxs e' (List.mem_cons_of_mem _ he'))
      refine ⟨(dep, wit) :: restDs, List.Forall₂.cons ⟨hBaseE, hOrE⟩ hRestF2, hEndShape, hEndRent, ?_⟩
      simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
      simp only [ixAsObservedTx, Transaction21.after, ↓reduceIte] at hStep
      omega

private theorem multiIx33_tx_exhaust_and_solvency
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (t : ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (hShape0 : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent0 : rentMin ≤ (t.1.before vaultKey).copied_lamports.val)
    (hRt : RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t runs) :
    ∃ ixDeltas : List (Nat × Nat),
      VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDeltas runs ∧
      NativeVaultShape program_id (t.1.after vaultKey) ∧
      rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
      (t.1.before vaultKey).copied_lamports.val + sumDeposited ixDeltas * NATIVE_SOL_UNIT ≤
        (t.1.after vaultKey).copied_lamports.val + sumWithdrawn ixDeltas * NATIVE_SOL_UNIT := by
  cases hCom : t.1.committed with
  | false =>
    have hRb := hRt.hRollback hCom
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      simp [Transaction21.after, hCom, hRb]
    rw [hAfterEq]
    exact ⟨[], .aborted hCom hRb rfl, hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | true =>
    have hPre := hRt.hPreprocess hCom
    have hTh := hRt.hThread hCom
    have hShapeE : NativeVaultShape program_id (t.1.entry vaultKey) := by rw [hPre]; exact hShape0
    have hRentE : rentMin ≤ (t.1.entry vaultKey).copied_lamports.val := by rw [hPre]; exact hRent0
    obtain ⟨ixDeltas, hF2, hShapeT, hRentT, hSolv⟩ :=
      multiIx33_ix_list_exhaust_and_solvency H program_id vaultKey rentMin hRentPos
        t.1.instructions runs t.1.entry t.1.tentative hShapeE hRentE hTh (hRt.hIxs hCom)
    have hAfterEq : t.1.after vaultKey = t.1.tentative vaultKey := by
      simp [Transaction21.after, hCom]
    rw [hAfterEq]
    rw [hPre] at hSolv
    exact ⟨ixDeltas, .committed hCom hPre hTh hF2, hShapeT, hRentT, hSolv⟩

private theorem multiIx33_seq_exhaust_and_solvency
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (before after : PhysicalAccountState)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hRt : ∀ t ∈ ts, RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t runs) :
    ∃ txIxDeltas : List (List (Nat × Nat)),
      List.Forall₂ (fun t ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDs runs) ts txIxDeltas ∧
      NativeVaultShape program_id (after vaultKey) ∧
      rentMin ≤ (after vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey
        (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after ∧
      NativeAdditiveSolvencyConclusion vaultKey txIxDeltas.flatten before after := by
  have hMain :
      ∃ txIxDeltas : List (List (Nat × Nat)),
        List.Forall₂ (fun t ixDs =>
          VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDs runs) ts txIxDeltas ∧
        NativeVaultShape program_id (after vaultKey) ∧
        rentMin ≤ (after vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey
          (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after := by
    induction ts generalizing before with
    | nil =>
      cases hThread
      exact ⟨[], List.Forall₂.nil, hInitShape, hInitRent,
        by simp [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn]⟩
    | cons t rest ih =>
      obtain ⟨hPreEq, hTailTh⟩ := hThread
      subst hPreEq
      obtain ⟨ixDs, hCls, hMidShape, hMidRent, hStep⟩ :=
        multiIx33_tx_exhaust_and_solvency H program_id vaultKey rentMin hRentPos t runs
          hInitShape hInitRent (hRt t (List.mem_cons_self ..))
      obtain ⟨restDss, hRestF2, hEndShape, hEndRent, hRestSolv⟩ :=
        ih t.1.after hMidShape hMidRent hTailTh (fun t' ht' => hRt t' (List.mem_cons_of_mem _ ht'))
      refine ⟨ixDs :: restDss, List.Forall₂.cons hCls hRestF2, hEndShape, hEndRent, ?_⟩
      unfold NativeAdditiveSolvencyConclusion at hRestSolv ⊢
      simp only [List.map_cons, sumDeposited, sumWithdrawn, Nat.add_mul]
      omega
  obtain ⟨txIxDeltas, hF2, hEndShape, hEndRent, hMapSolv⟩ := hMain
  refine ⟨txIxDeltas, hF2, hEndShape, hEndRent, hMapSolv, ?_⟩
  unfold NativeAdditiveSolvencyConclusion at hMapSolv ⊢
  rw [← sumDeposited_map_eq_flatten, ← sumWithdrawn_map_eq_flatten]
  exact hMapSolv

private theorem multiIx33_flatten_debits_backed
    {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {H : Bytes → State} {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {ts : List ObservedTransaction13} {txIxDeltas : List (List (Nat × Nat))}
    {runs : List (Submission Bytes State EntryContext Bool)}
    {coins : GSConcreteByteDecoderBank.RawCoins}
    (hRep : ∀ r ∈ runs, r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hClasses : List.Forall₂ (fun t ixDs =>
      VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin t ixDs runs) ts txIxDeltas) :
    ∀ dw ∈ txIxDeltas.flatten,
      dw.2 = 0 ∨ ∃ r ∈ runs, NativeDebitBackedByWitness D d dw.2 r coins := by
  induction hClasses with
  | nil => intro _ hm; simp at hm
  | @cons t ixDs restTs restDss hHead hTail ih =>
    intro dw hMem
    simp only [List.flatten_cons, List.mem_append] at hMem
    rcases hMem with hInHead | hInTail
    · cases hHead with
      | aborted _ _ hNil => rw [hNil] at hInHead; simp at hInHead
      | committed _ _ _ hIxs =>
        have hOne : ∀ {es : List Execution21} {ds : List (Nat × Nat)},
            List.Forall₂ (fun e dw =>
              VaultProjectedNativeTxClass33 program_id vaultKey rentMin (ixAsObservedTx e) dw.1 dw.2 ∧
              (0 < dw.2 → ∃ r ∈ runs,
                VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
                  (ixAsObservedTx e) dw.1 dw.2 r.context)) es ds →
            ∀ dw ∈ ds, dw.2 = 0 ∨ ∃ r ∈ runs, NativeDebitBackedByWitness D d dw.2 r coins := by
          intro es ds hF2
          induction hF2 with
          | nil => intro _ hm; simp at hm
          | @cons e dw' es' ds' hH hT ih' =>
            intro dw'' hm
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hInT
            · by_cases hz : dw''.2 = 0
              · exact Or.inl hz
              · obtain ⟨r, hrMem, hOr⟩ := hH.2 (Nat.pos_of_ne_zero hz)
                exact Or.inr ⟨r, hrMem,
                  vault_projected33_step_backed_of_not_rustFails D d ContractAny H program_id
                    vaultKey rentMin (ixAsObservedTx e) dw''.1 dw''.2 runs r coins hrMem
                    (hRep r hrMem) hno hOr⟩
            · exact ih' dw'' hInT
        exact hOne hIxs dw hInHead
    · exact ih dw hInTail

/-- **R3-FREE, R4-DERIVED HEADLINE AFTER COROLLARY (Absorbed Bound `((Q : ℚ) + (k : ℚ)) / 2^100`)**:
For an unaided adversary (`adv : Adversary Bytes State EntryContext`, `1 ≤ k`, `ownReads ≤ Q`,
no honest-prover oracle) over an **arbitrary sequence of multi-instruction Solana transactions**
`ts H : List ObservedTransaction13` threaded by `Transactions13` — with:
- **ZERO** class-membership hypothesis (`NativeObservedTxClass` / `OracleNativeTxClass` removed),
- **ZERO** R4 hypothesis (`RuntimePoolVaultEffect` derived as a theorem from adopted
  `AspisContracts.RuntimeFaithfulPool33`!), AND
- **ZERO** R3 single-Pool-vault-step restriction (each committed transaction may contain
  arbitrarily many vault-touching top-level instructions in `t.1.instructions`!) —

derives the per-transaction instruction delta lists `txIxDeltas H` directly from
`AspisX2.processor.process_instruction` and proves:
1. Deterministic physical Native SOL vault conservation (`NativeVaultShape`, `rentMin ≤ lamports`,
   `NativeAdditiveSolvencyConclusion` for both per-tx net deltas and flattened instruction deltas);
2. Every debit across every instruction of every committed transaction is backed by an accepted
   `AspisX1` proof in `campaignRuns D d adv k H` and a valid extracted `SpendRelation.Rspend`
   witness, except with probability at most `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100`.

**Explicit scope limits**:
- Unaided adversary only (no honest-prover oracle / honest users' proofs; redirect is F2).
- Does NOT conclude "funds are safe", "no theft", or "no double spend" (M-F1-5 and M-F1-6 are open). -/
theorem native_debits_backed_unaided_exhausted_faithful_multiIx
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ txIxDeltas : (Bytes → State) → List (List (Nat × Nat)),
      (∀ H, List.Forall₂ (fun t ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin
          t ixDs (campaignRuns D d adv k H)) (ts H) (txIxDeltas H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey
          ((txIxDeltas H).map fun ds => (sumDeposited ds, sumWithdrawn ds)) (before H) (after H) ∧
        NativeAdditiveSolvencyConclusion vaultKey (txIxDeltas H).flatten (before H) (after H)) ∧
      e2eNativeMultiIxDebitsFailureMass D d program_id vaultKey rentMin adv k
        txIxDeltas before after g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  have hEx := fun H => multiIx33_seq_exhaust_and_solvency H program_id vaultKey rentMin hRentPos
    (ts H) (campaignRuns D d adv k H) (before H) (after H)
    (hInitShape H) (hInitRent H) (hThread H) (hRuntime H)
  let txIxDeltas : (Bytes → State) → List (List (Nat × Nat)) := fun H => Classical.choose (hEx H)
  have hSpec := fun H => Classical.choose_spec (hEx H)
  have hLe : e2eNativeMultiIxDebitsFailureMass D d program_id vaultKey rentMin adv k
      txIxDeltas before after g ≤ AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeMultiIxDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeMultiIxDebitsBad D d program_id vaultKey rentMin adv k
        txIxDeltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hCls, hShape, hRent, hMapSolv, hFlatSolv⟩ := hSpec H
      refine ⟨hShape, hRent, hMapSolv, hFlatSolv, ?_⟩
      exact multiIx33_flatten_debits_backed ContractAny
        (fun r hr => shadow_reply_eq_fj _ _ adv H k [] [] [] r hr)
        hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨txIxDeltas, fun H => (hSpec H).1,
    fun H => ⟨(hSpec H).2.1, (hSpec H).2.2.1, (hSpec H).2.2.2.1, (hSpec H).2.2.2.2⟩,
    le_trans hLe (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)⟩

/-- Unabsorbed `+ kappa (Q + k * 1111)` variant of `native_debits_backed_unaided_exhausted_faithful_multiIx`. -/
theorem native_debits_backed_unaided_exhausted_faithful_multiIx_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ txIxDeltas : (Bytes → State) → List (List (Nat × Nat)),
      (∀ H, List.Forall₂ (fun t ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin
          t ixDs (campaignRuns D d adv k H)) (ts H) (txIxDeltas H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey
          ((txIxDeltas H).map fun ds => (sumDeposited ds, sumWithdrawn ds)) (before H) (after H) ∧
        NativeAdditiveSolvencyConclusion vaultKey (txIxDeltas H).flatten (before H) (after H)) ∧
      e2eNativeMultiIxDebitsFailureMass D d program_id vaultKey rentMin adv k
        txIxDeltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have hEx := fun H => multiIx33_seq_exhaust_and_solvency H program_id vaultKey rentMin hRentPos
    (ts H) (campaignRuns D d adv k H) (before H) (after H)
    (hInitShape H) (hInitRent H) (hThread H) (hRuntime H)
  let txIxDeltas : (Bytes → State) → List (List (Nat × Nat)) := fun H => Classical.choose (hEx H)
  have hSpec := fun H => Classical.choose_spec (hEx H)
  have hLe : e2eNativeMultiIxDebitsFailureMass D d program_id vaultKey rentMin adv k
      txIxDeltas before after g ≤ AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeMultiIxDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeMultiIxDebitsBad D d program_id vaultKey rentMin adv k
        txIxDeltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hCls, hShape, hRent, hMapSolv, hFlatSolv⟩ := hSpec H
      refine ⟨hShape, hRent, hMapSolv, hFlatSolv, ?_⟩
      exact multiIx33_flatten_debits_backed ContractAny
        (fun r hr => shadow_reply_eq_fj _ _ adv H k [] [] [] r hr)
        hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨txIxDeltas, fun H => (hSpec H).1,
    fun H => ⟨(hSpec H).2.1, (hSpec H).2.2.1, (hSpec H).2.2.2.1, (hSpec H).2.2.2.2⟩,
    le_trans hLe (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve
      adv k Q hk budget g)⟩

/-! ## 5. Whole-Premise 15-Account Non-Vacuity for `RuntimeFaithfulPool33` + Multi-Ix
(Relative to the Listed SDK Rows) -/

/-- **Whole-Premise Non-Vacuity (RELATIVE TO the listed SDK rows)** of
`native_debits_backed_unaided_exhausted_faithful_multiIx` (and `_with_kappa`):
exhibits ONE concrete 15-account real-shaped withdrawal transaction `tx_of H` (`Entry15 a`,
`wit = 2`, `vault: 5_890_880 → 3_890_880`, `dest: 1_000_000 → 3_000_000`, `payer: 10_000_000 → 9_995_000`
via tx preprocessing), meeting EVERY premise of `FaithfulPoolVaultBundle frozenSyscalls7`
(including adopted `AspisContracts.RuntimeFaithfulPool33`), `RuntimeMultiIxFaithfulTxModel`, and
`native_debits_backed_unaided_exhausted_faithful_multiIx` with `ts H = [tx_of H]`, `k = 1`, `Q = 0`,
hitting the committed withdrawal `wit = 2` at an accepting oracle `H0`.

Zero constraints are placed on `transfer_lamports_v1` for any other `(toAcc, amt)`. -/
theorem native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (program_id sysId tokId : solana_pubkey.Pubkey)
    (hPoolNeSys : program_id ≠ sysId) (hPoolNeTok : program_id ≠ tokId)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (hLamInj : Function.Injective (fun i => (a i).lamports))
    (hDataInj : Function.Injective (fun i => (a i).data))
    (wire : Slice U8) (stackH : Usize)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (lam0 : Fin 15 → U64)
    (hLamAll : ∀ i : Fin 15, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam11 : lam0 11 = 5890880#u64)
    (hLam12 : lam0 12 = 1000000#u64)
    (hLam5 : lam0 5 = 10000000#u64)
    (cellBytes : PoolCellBytes)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hWireLen : ¬ Slice.len wire < 4#usize)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 81#u8 56#u8)
    (hClockGet : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hPub : inputs.request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hIndexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (hNextZero : inputs.hints.next_page = 0#u8)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hPage : pair_forest.validate_lane_current_page program_id (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1 solana ()
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), ()))
    (hVerify : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id (Entry15 a) inputs (LayoutNative15 header) clock.slot () = .ok (.Ok verified, ()))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data
      () (Array.to_slice verified.result_bytes) = .ok ())
    (hCellBytes11 : (cellBytes (a 11).data).val = [])
    (hDataVec : ∀ i : Fin 15, ∃ v : alloc.vec.Vec U8, v.deref = cellBytes (a i).data)
    (requestBytes : Array U8 388#usize)
    (hEncode : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      inputs.request = .ok (.Ok requestBytes))
    (c0 : AspisRefine.Stage2.EntryContext)
    (hC0Data : c0.data.val = requestBytes.val)
    (H0 : Bytes → State)
    (bytes0 : ResultBytes)
    (hAcceptH0 : Stage2.entry (Stage2.finish (dig H0)) c0.program_id c0.accounts c0.data c0.current_slot =
      .ok (.Ok bytes0))
    (g : Bytes → State) :
    ∃ (adv : Adversary Bytes State EntryContext)
      (ts : (Bytes → State) → List ObservedTransaction13)
      (beforeFn afterFn : (Bytes → State) → PhysicalAccountState)
      (txIxDeltas : (Bytes → State) → List (List (Nat × Nat))),
      (∀ H V, ownReads V id adv H 1 [] [] ≤ 0) ∧
      (∀ H, NativeVaultShape program_id (beforeFn H (a 11).key)) ∧
      (∀ H, 890880 ≤ (beforeFn H (a 11).key).copied_lamports.val) ∧
      (∀ H, Transactions13 (ts H) (beforeFn H) (afterFn H)) ∧
      (∀ H, ∀ t ∈ ts H,
        RuntimeMultiIxFaithfulTxModel H program_id (a 11).key 890880 t (campaignRuns D d adv 1 H)) ∧
      (∃ d0 w0, txIxDeltas H0 = [[(d0, w0)]] ∧ 2 ≤ w0) ∧
      (afterFn H0 (a 11).key).copied_lamports.val = 3890880 ∧
      (afterFn H0 (a 12).key).copied_lamports.val = 3000000 ∧
      e2eNativeMultiIxDebitsFailureMass D d program_id (a 11).key 890880 adv 1
        txIxDeltas beforeFn afterFn g ≤ ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100 := by
  -- 1. Forward evaluation of `process_instruction` on `Entry15 a`
  have hKeysVD : (a 11).key ≠ (a 12).key := fun h => by have := unique h; omega
  have hLay15 := layout_native_withdraw15 eqRow bytesRow program_id a inputs.lane inputs.hints
    header unique hIndexOne hNextZero hPage
  have hVLam : solana_account_info.AccountInfo.impl.lamports (a 11) = .ok 5890880#u64 := by
    rw [hLamAll 11, hLam11]
  have hDLam : solana_account_info.AccountInfo.impl.lamports (a 12) = .ok 1000000#u64 := by
    rw [hLamAll 12, hLam12]
  obtain ⟨_, hPlanW15, hPlanF15, hSettleW15⟩ :=
    native_withdraw15_plan_and_settle
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      eqRow program_id sysId a inputs.master inputs.request pub inputs.hints rent ()
      hKeysVD hPub hPubAmt hDestBytes hHintsVault
      hVOwn hVExec hVSig hVWr hVEmpty hDOwn hDEmpty hDWr hDExec
      hNat hAddr hSysId hRent hVLam hDLam hTrW
  let wplan15 : vault.NativeWithdrawalTransferPlanV1 := {
    vault := (a 11).key, destination := (a 12).key,
    amount := 2000000#u64, vault_before := 5890880#u64, vault_after := 3890880#u64,
    destination_before := 1000000#u64, destination_after := 3000000#u64
  }
  have hTermWith := terminal_entry_native_withdraw15
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    program_id a wire clock.slot rent () () () () () inputs header masterBytes marker readyMarker
    createdLen wplan15 verified hLoad hNat hIsW hNoFee hLay15 hPayer hCarrier hMasterBytes hMarkerPlan
    ⟨pub, hPub⟩ hPlanW15 hPlanF15 hMarkerCreate hVerify hSettleW15 hWrite hSetRet
  have hProcOk : processor.process_instruction program_id (Entry15 a) wire = .ok (.Ok ()) :=
    process_instruction_native_withdraw15 program_id a wire stackH clock rent
      hSetRetClear hStackH hTxLevel hWireLen hMagic hClockGet hRentGet hTermWith
  obtain ⟨log15, hLog15⟩ :=
    processAt7_success_logged frozenSyscalls7 program_id (Entry15 a) wire hProcOk
  -- 2. Construct concrete pre-state `stEntry` matching `EntryOwner8`, `EntryData`, `EntryLamports`
  let dataVecOf : Fin 15 → alloc.vec.Vec U8 := fun i => Classical.choose (hDataVec i)
  have hDataVecSpec : ∀ i : Fin 15, (dataVecOf i).deref = cellBytes (a i).data :=
    fun i => Classical.choose_spec (hDataVec i)
  let stEntry : PhysicalAccountState := fun k =>
    if h : ∃ i : Fin 15, (a i).key = k then
      let i := Classical.choose h
      { copied_owner := (a i).owner
        copied_lamports := lam0 i
        copied_data := dataVecOf i }
    else
      { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
  -- Pre-tx state `stBefore`: identical to `stEntry` except `payer` (`a 5`) had `+ 5000` lamports before fee preprocessing
  let stBefore : PhysicalAccountState := fun k =>
    if k = (a 5).key then
      { stEntry k with copied_lamports := 10005000#u64 }
    else stEntry k
  have hEntryAt : ∀ i : Fin 15,
      stEntry (a i).key = { copied_owner := (a i).owner, copied_lamports := lam0 i, copied_data := dataVecOf i } := by
    intro i
    have hex : ∃ j : Fin 15, (a j).key = (a i).key := ⟨i, rfl⟩
    simp only [stEntry, dif_pos hex]
    have hEq : Classical.choose hex = i := unique (Classical.choose_spec hex)
    rw [hEq]
  have hNe5_11 : (a 11).key ≠ (a 5).key := fun h => by have := unique h; omega
  have hNe5_12 : (a 12).key ≠ (a 5).key := fun h => by have := unique h; omega
  -- 3. Concrete post-state interpretations `(u0, s0, v0, w0, concreteNativePost)`
  let u0 : InvocationPostState := fun _ _ st => st
  let s0 : SignedInvocationPostState := fun _ _ _ st => st
  let v0 : InvocationPostState := fun _ _ st => st
  let w0 : WriteDataPostState := fun _ _ _ _ st => st
  let stPost : PhysicalAccountState :=
    fold32 u0 s0 v0 w0 concreteNativePost stEntry log15
  let poolIx : solana_instruction.Instruction :=
    { program_id := program_id, accounts := alloc.vec.Vec.new _, data := alloc.vec.Vec.new _ }
  let eWithdraw : Execution21 :=
    Execution21.call poolIx (Entry15 a) [] stEntry stPost true (.atom stEntry stPost)
  have hRootSucc : eWithdraw.RootSuccess := rfl
  -- 4. Build `FaithfulPoolVaultBundle frozenSyscalls7` for `eWithdraw`!
  have hFaith33 : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 program_id (Entry15 a) wire
      u0 s0 v0 w0 concreteNativePost eWithdraw := by
    intro _ log' hLog'
    have hEq : log' = log15 := congrArg Prod.snd (Result.ok_injective (hLog'.symm.trans hLog15))
    subst hEq; rfl
  have hEntry15Idx : ∀ (i : Usize) (acc : solana_account_info.AccountInfo),
      Slice.index_usize (Entry15 a) i = .ok acc → ∃ j : Fin 15, acc = a j := by
    intro i acc hi
    have hlt : i.val < 15 := by
      unfold Entry15 Slice.index_usize at hi
      by_cases h : i.val < 15
      · exact h
      · simp [Array.to_slice, Array.make, h] at hi
    have hCases : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize ∨ i = 4#usize ∨
        i = 5#usize ∨ i = 6#usize ∨ i = 7#usize ∨ i = 8#usize ∨ i = 9#usize ∨
        i = 10#usize ∨ i = 11#usize ∨ i = 12#usize ∨ i = 13#usize ∨ i = 14#usize := by
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
          i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
          i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
      rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (UScalar.eq_of_val_eq h)
      · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h))))))))))))))
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨1, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨2, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨3, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨4, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨5, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨6, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨7, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨8, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨9, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨10, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨11, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨12, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨13, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
    · exact ⟨14, Result.ok_injective (hi.symm.trans (by simp [Entry15, Slice.index_usize]))⟩
  have hEntryOwn : EntryOwner8 (Entry15 a) eWithdraw.pre := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := hEntry15Idx i acc hi
    change (a j).owner = (stEntry (a j).key).copied_owner
    rw [hEntryAt]
  have hEntryData : AspisContracts.EntryData cellBytes (Entry15 a) eWithdraw := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := hEntry15Idx i acc hi
    change cellBytes (a j).data = (stEntry (a j).key).copied_data.deref
    rw [hEntryAt, hDataVecSpec]
  have hEntryLam : AspisContracts.EntryLamports cellLamports (Entry15 a) eWithdraw := by
    intro i acc hi
    obtain ⟨j, rfl⟩ := hEntry15Idx i acc hi
    change cellLamports (a j).lamports = (stEntry (a j).key).copied_lamports
    rw [hEntryAt, ← lamportsCarried (a j) (lam0 j) (hLamAll j)]
  let hBundle : FaithfulPoolVaultBundle frozenSyscalls7 program_id (a 11).key 890880
      (Entry15 a) wire eWithdraw :=
    { u := u0, s := s0, v := v0, w := w0, lamportPost := concreteNativePost
      faithful33 := hFaith33
      lamportBoundary := concreteNativePost_satisfies_transferLamportsPoolFnV2
      writeFrame := fun _ _ _ _ _ _ _ => rfl
      ownerRow := fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl, le_refl _⟩, fun _ _ => ⟨rfl, rfl, le_refl _⟩,
        fun _ => ⟨rfl, rfl, le_refl _⟩⟩
      eqRow := eqRow
      clone := clone
      metas := metas
      builders := builders
      createExecute := createExecute
      createBoundary := createBoundary
      createMeta := createMeta
      allocateMeta := allocateMeta
      assignMeta := assignMeta
      transferMeta := transferMeta
      unsignedFrame := fun _ _ _ _ _ _ => rfl
      signedFrame := fun _ _ _ _ _ _ _ => rfl
      createFrame := fun _ _ _ _ _ _ _ _ _ => rfl
      invoke := invoke
      verifierBoundary := verifierBoundary
      verifierFrame := fun _ _ _ _ _ _ _ _ => rfl
      system := sysId, token := tokId, systemId := hSysId, tokenId := hTokId
      hPoolNeSys := hPoolNeSys, hPoolNeTok := hPoolNeTok
      entryOwner := hEntryOwn
      cellBytes := cellBytes, borrowCarried := borrowCarried, entryData := hEntryData
      cellLamports := cellLamports, entryLamports := hEntryLam
      lamportsCarried := lamportsCarried
      hRentEq := fun r' hr' => by
        have : r' = rent := core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hRentGet))
        subst this; exact ⟨890880#u64, hRent, le_refl _⟩
      hDepositReadback := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLd _ _ _ _ _ _ _ _ _ _ _ _ => by
        -- `ASQ8` wire (`hMagic`) can never satisfy `load_deposit_inputs_v1` (which requires `AS8D`!)
        have hEq := hasPoolMagic_eq hMagic (load_deposit_inputs_magic program_id (Entry15 a) wire _ hLd)
        exact False.elim (by revert hEq; decide) }
  -- 5. Compute exact post-state balances on `(a 11)` and `(a 12)` via `faithful33_withdraw_sync`!
  have hShapeBefore : NativeVaultShape program_id (stBefore (a 11).key) := by
    simp [stBefore, hNe5_11, hEntryAt, NativeVaultShape, hVOwn, hDataVecSpec, hCellBytes11]
  have hShapeEntry : NativeVaultShape program_id (stEntry (a 11).key) := by
    simp [hEntryAt, NativeVaultShape, hVOwn, hDataVecSpec, hCellBytes11]
  have hV11 : Slice.index_usize (Entry15 a) (LayoutNative15 header).token_start = .ok (a 11) := by
    simp [LayoutNative15, Entry15, Slice.index_usize]
  have hW11_1 : Std.Usize.wrapping_add 11#usize 1#usize = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have hD12 : Slice.index_usize (Entry15 a) (Std.Usize.wrapping_add (LayoutNative15 header).token_start 1#usize) = .ok (a 12) := by
    simp only [LayoutNative15, hW11_1]; simp [Entry15, Slice.index_usize]
  have hM0 : Slice.index_usize (Entry15 a) 0#usize = .ok (a 0) := by
    simp [Entry15, Slice.index_usize]
  have hPostV : stPost (a 11).key = concreteNativePost (a 11) (a 12) 2000000#u64 stEntry (a 11).key := by
    -- Instantiate `faithful33_withdraw_sync` on our concrete 15-account withdrawal!
    have hSync := faithful33_withdraw_sync frozenSyscalls7 program_id (a 11).key 890880
      (Entry15 a) wire eWithdraw hRootSucc hProcOk hBundle rent inputs (a 0) (a 11) (a 12)
      (LayoutNative15 header) wplan15 hMagic hRentGet hLoad hM0 hNat hIsW hNoFee
      (by rw [hIsW, hNoFee]; exact hLay15) hPlanW15 hV11 hD12 hTrW rfl
    exact hSync
  have hPost11Lam : (stPost (a 11).key).copied_lamports.val = 3890880 := by
    rw [hPostV]
    simp only [concreteNativePost, ↓reduceIte, hEntryAt, hLam11]
    decide
  have hPost12Lam : (stPost (a 12).key).copied_lamports.val = 3000000 := by
    -- Reduce `hLog15 : processTraceAt7 frozenSyscalls7 ... [] = .ok (.Ok (), log15)` directly to `run32`:
    have hRun : run32 solana program_id (Entry15 a) wire clock.slot rent () [] = .ok ((.Ok (), ()), log15) := by
      have hReqTx : processor.require_transaction_level_invocation_v1 stackH = .ok (.Ok ()) := by
        unfold processor.require_transaction_level_invocation_v1; simp [hTxLevel]
      obtain ⟨magic, hIdx, hMagicVal⟩ := hMagic
      have hArr : ∀ m0 m1 m2 m3 : U8,
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice U8))
            (Array.make 4#usize [m0, m1, m2, m3]) () =
            .ok (Array.to_slice (Array.make 4#usize [m0, m1, m2, m3])) := by
        intro m0 m1 m2 m3
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
      have hNe0 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
          (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8])) = .ok false := by
        rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
      have hNe1 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
          (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8])) = .ok false := by
        rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
      have hNe2 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
          (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8])) = .ok false := by
        rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
      have hEq3 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
          (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8])) = .ok true := by
        rw [slice_u8_eq_decide, hMagicVal]; simp only [Array.val_to_slice, Array.make_val]; congr 1
      have hBindOk : ∀ {α β : Type} (x : α) (f : α → Result β), (Result.ok x >>= f) = f x :=
        fun _ _ => by simp
      unfold processTraceAt7 dispatchTraceAt7 frozenSyscalls7 at hLog15
      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
        SeqRight.seqRight, StateT.bind, StateT.pure, StateT.lift, Pure.pure] at hLog15
      simp only [StateT.bind, StateT.pure, plain32, lift, hBindOk, hSetRetClear, hStackH, hReqTx,
        core.result.Result.Insts.CoreOpsTry.branch,
        hWireLen, ↓reduceIte, hIdx, hArr, hNe0, hNe1, hNe2, hEq3, hClockGet, hRentGet,
        Bool.false_eq_true, bind_ok] at hLog15
      cases hR : run32 solana program_id (Entry15 a) wire clock.slot rent () [] with
      | div => rw [hR] at hLog15; simp at hLog15
      | vis e k => rw [hR] at hLog15; simp at hLog15
      | ret pair =>
        rcases pair with ⟨⟨res, u⟩, log'⟩
        rw [hR] at hLog15
        cases res with
        | Err err => simp [StateT.bind, plain32, hBindOk, hSetRetClear] at hLog15
        | Ok _ =>
          simp [plain32] at hLog15
          subst hLog15; rfl
    obtain ⟨inp', lay', _, pl', fpl', _, r1, r2, _, _, m', _, l1, l2, l3, l4, hLd', hp32, hv32, hM', hs32, hf32, _, hw32⟩ :=
      run32_stages solana program_id (Entry15 a) wire clock.slot rent () () log15 hRun
    have hInpEq : inp' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLd'.symm.trans hLoad))
    subst inp'
    have hMEq : m' = a 0 := Result.ok_injective (hM'.symm.trans hM0)
    subst m'
    obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
    unfold prepareTrace at hp30
    obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
    obtain ⟨mP, isNP, hMP, hNP, hPW, hPF⟩ :=
      prepare_terminal_plans_exact (logged solana) program_id (Entry15 a) inputs rent ((), []) (r1, pre)
        lay' _ pl' fpl' _ hprep
    obtain ⟨isNL, hNL, hLay'⟩ :=
      prepare_layout_call (logged solana) program_id (Entry15 a) inputs rent ((), []) (r1, pre)
        lay' _ pl' fpl' _ hprep
    have : isNL = true := Result.ok_injective (hNL.symm.trans hNat); subst this
    have : isNP = true := Result.ok_injective (hNP.symm.trans hNat); subst this
    have : mP = a 0 := Result.ok_injective (hMP.symm.trans hM0); subst this
    have : lay' = LayoutNative15 header := by
      rw [hIsW, hNoFee] at hLay'
      exact core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay15))
    subst this
    have : pl' = some (.Native wplan15) := core.result.Result.Ok.inj (Result.ok_injective (hPW.symm.trans hPlanW15)); subst this
    have : fpl' = none := by
      unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPF
      rw [hNoFee] at hPF; simp only [Bool.false_eq_true, ↓reduceIte] at hPF
      exact (core.result.Result.Ok.inj (Result.ok_injective hPF)).symm
    subst this
    -- Because `u0, s0, v0, w0` are all identity functions, `fold32` on any lifted `Combined30` list is `id`!
    have hId30 : ∀ (st : PhysicalAccountState) (xs : List (Entry processor.SolanaPoolCpiRuntimeV1)),
        fold u0 s0 v0 w0 st xs = st := by
      intro st xs; induction xs generalizing st with
      | nil => rfl
      | cons e rs ih =>
        have hSt : effect u0 s0 v0 w0 st e = st := by cases e with | pool c => cases c <;> rfl | verifier c => cases c; rfl | WRITE => rfl
        simpa [fold, List.foldl_cons, hSt] using ih st
    have hL1Id : fold32 u0 s0 v0 w0 concreteNativePost stEntry l1 = stEntry := by
      rw [hl1_eq, List.nil_append, fold32_map_liftEntry30, hId30]
    obtain ⟨l2_30, _, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
    have hL2Id : fold32 u0 s0 v0 w0 concreteNativePost stEntry l2 = stEntry := by
      rw [hl2_eq, fold32_append, fold32_map_liftEntry30, hId30, hL1Id]
    obtain ⟨_, va, da, hva, hda, _, hl3⟩ :=
      settleTrace32_native_inv solana r1 r2 (Entry15 a) (a 0) (LayoutNative15 header).token_start wplan15 l2 l3 hs32
    have : va = a 11 := Result.ok_injective (hva.symm.trans hV11); subst this
    have : da = a 12 := Result.ok_injective (hda.symm.trans hD12); subst this
    obtain ⟨w30, _, hlOut⟩ := liftTrace30_inv _ l4 log15 _ hw32
    have hNe12_11 : (a 12).key ≠ (a 11).key := fun h => by have := unique h; omega
    change (fold32 u0 s0 v0 w0 concreteNativePost stEntry log15 (a 12).key).copied_lamports.val = 3000000
    rw [hlOut, fold32_append, fold32_map_liftEntry30, hId30, ← hf32.2, hl3, fold32_append, hL2Id]
    simp only [fold32, List.foldl_cons, List.foldl_nil, effect32, concreteNativePost,
      if_neg hNe12_11, ↓reduceIte, hEntryAt, hLam12, wplan15]
    decide
  -- 6. Build the 1-tx campaign `adv`, `ts`, `beforeFn`, `afterFn`!
  let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
  let tx_commit : ObservedTransaction13 :=
    ({ before := stBefore, entry := stEntry, tentative := stPost, rolledBack := stBefore,
       committed := true, instructions := [eWithdraw] }, [])
  let tx_abort : ObservedTransaction13 :=
    ({ before := stBefore, entry := stBefore, tentative := stBefore, rolledBack := stBefore,
       committed := false, instructions := [] }, [])
  let accepts : (Bytes → State) → Prop := fun H =>
    ∃ bytes : ResultBytes,
      Stage2.entry (Stage2.finish (dig H)) c0.program_id c0.accounts c0.data c0.current_slot =
        .ok (.Ok bytes)
  let ts : (Bytes → State) → List ObservedTransaction13 :=
    fun H => if accepts H then [tx_commit] else [tx_abort]
  let beforeFn : (Bytes → State) → PhysicalAccountState := fun _ => stBefore
  let afterFn : (Bytes → State) → PhysicalAccountState :=
    fun H => if accepts H then stPost else stBefore
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 1 [] [] ≤ 0 := by
    intro H V; simp [adv, ownReads, AspisV8R19.MemoizedProgramLaw.eval]
  have hInitShapeAll : ∀ H, NativeVaultShape program_id (beforeFn H (a 11).key) :=
    fun _ => hShapeBefore
  have hInitRentAll : ∀ H, 890880 ≤ (beforeFn H (a 11).key).copied_lamports.val := fun _ => by
    simp only [beforeFn, stBefore, if_neg hNe5_11, hEntryAt, hLam11]; decide
  have hThreadAll : ∀ H, Transactions13 (ts H) (beforeFn H) (afterFn H) := by
    intro H; by_cases hA : accepts H <;> simp [ts, beforeFn, afterFn, tx_commit, tx_abort, hA,
      Transactions13, Transaction21.after]
  have hRuntimeAll : ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id (a 11).key 890880 t (campaignRuns D d adv 1 H) := by
    intro H t ht
    by_cases hA : accepts H
    · simp only [ts, hA, ↓reduceIte, List.mem_singleton] at ht
      subst ht
      refine
        { hRollback := fun hF => by simp [tx_commit] at hF
          hPreprocess := fun _ => by simp [tx_commit, stBefore, if_neg hNe5_11]
          hThread := fun _ => Thread21.cons eWithdraw [] stEntry stPost rfl (Thread21.nil stPost)
          hIxs := fun _ e he => ?_ }
      simp only [tx_commit, List.mem_singleton] at he
      subst he
      have hNotNo : ¬ executionNoCallTo program_id eWithdraw := by
        intro hNo; exact hNo.1 rfl
      refine
        { hOutside := fun _ hNo => False.elim (hNotNo hNo)
          hPoolCall := fun _ => ⟨Entry15 a, wire, hRootSucc, hProcOk, ⟨hBundle⟩, ?_⟩ }
      intro slot rent' _
      obtain ⟨bytesH, hStageH⟩ := hA
      have hHeadMem : ∃ r ∈ campaignRuns D d adv 1 H, r.context = c0 := by
        unfold campaignRuns shadow
        exact ⟨_, List.mem_cons_self .., rfl⟩
      obtain ⟨r0, hr0Mem, hr0Ctx⟩ := hHeadMem
      refine ⟨r0, hr0Mem, ?_⟩
      rw [hr0Ctx]
      exact ⟨inputs, requestBytes, bytesH, hLoad, hEncode, hC0Data, hStageH⟩
    · simp only [ts, hA, ↓reduceIte, List.mem_singleton] at ht
      subst ht
      exact
        { hRollback := fun _ => rfl
          hPreprocess := fun hT => by simp [tx_abort] at hT
          hThread := fun hT => by simp [tx_abort] at hT
          hIxs := fun hT => by simp [tx_abort] at hT }
  obtain ⟨txIxDeltas, hClsAll, hDetAll, hMass⟩ :=
    native_debits_backed_unaided_exhausted_faithful_multiIx D d ContractAny ContractReserve
      program_id (a 11).key 890880 (by decide) adv 1 0 (le_refl 1) hBudget
      ts beforeFn afterFn hInitShapeAll hInitRentAll hThreadAll hRuntimeAll g
  have hAccH0 : accepts H0 := ⟨bytes0, hAcceptH0⟩
  have hTsH0 : ts H0 = [tx_commit] := by simp [ts, hAccH0]
  have hAfterH0 : afterFn H0 = stPost := by simp [afterFn, hAccH0]
  have hClsH0 := hClsAll H0
  rw [hTsH0] at hClsH0
  cases hD0 : txIxDeltas H0 with
  | nil => rw [hD0] at hClsH0; cases hClsH0
  | cons ixDs restDss =>
    rw [hD0] at hClsH0
    cases hClsH0 with
    | cons hHead hTail =>
      cases hTail
      cases hHead with
      | aborted hF => simp [tx_commit] at hF
      | committed _ _ _ hIxs =>
        cases hIxs with
        | @cons _ dw _ rest' hHeadIx hTailIx =>
          cases hTailIx
          have hSolvH0 := (hDetAll H0).2.2.2
          rw [hD0] at hSolvH0
          unfold NativeAdditiveSolvencyConclusion at hSolvH0
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, sumDeposited, sumWithdrawn,
            Nat.add_zero, hAfterH0, beforeFn, stBefore, if_neg hNe5_11, hEntryAt, hLam11, hPost11Lam,
            NATIVE_SOL_UNIT] at hSolvH0
          have h589 : (5890880#u64).val = 5890880 := by decide
          rw [h589] at hSolvH0
          have hWGe2 : 2 ≤ dw.2 := by omega
          exact ⟨adv, ts, beforeFn, afterFn, txIxDeltas,
            hBudget, hInitShapeAll, hInitRentAll, hThreadAll, hRuntimeAll,
            ⟨dw.1, dw.2, hD0, hWGe2⟩,
            by rw [hAfterH0]; exact hPost11Lam,
            by rw [hAfterH0]; exact hPost12Lam,
            hMass⟩

end AspisE2E.FaithfulJoin
end
