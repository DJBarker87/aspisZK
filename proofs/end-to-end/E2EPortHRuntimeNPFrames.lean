import E2EPortHRuntimeNPNonterminal

/-! Physical frames around the actual settlement. Adapted from the preparation and verifier arguments in E2EPortH8Native. -/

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

private theorem terminal_frame
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize)
    (l4 out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hW : terminalWrites32 accounts layout lane verified image created l4 = .ok (.Ok (), out))
    (st : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (hExcl : ∀ (la pa ma : solana_account_info.AccountInfo) (pi : Usize),
      Slice.index_usize accounts 2#usize = .ok la →
      (pi.val = 3 ∨ pi.val = 4) →
      Slice.index_usize accounts pi = .ok pa →
      Slice.index_usize accounts layout.marker_index = .ok ma →
      la.key ≠ key ∧ pa.key ≠ key ∧ ma.key ≠ key)
    (hPageIdx : ∀ (la : solana_account_info.AccountInfo) (pi : Usize) (pw : pair_forest.RootPageWriteV1) (pe : error.PoolV1ProgramError),
      Slice.index_usize accounts 2#usize = .ok la →
      ∀ pv, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok pv →
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root pv.verified_afterstate = .ok (pi, pw, pe) →
      pi.val = 3 ∨ pi.val = 4) :
    fold32 u s v w lamportPost st out key = fold32 u s v w lamportPost st l4 key := by
  obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW
  rw [hOutEq, fold32_append, fold32_map_liftEntry30]
  obtain ⟨la, pa, ma, pi, pw, pe, _, _, _, _, hla, hpa, hma, hpw, _, _, _, _, _, _, _, _, _, _, hFold, _⟩ :=
    terminalWrites_fold u s v w (fold32 u s v w lamportPost st l4) accounts layout lane verified image created [] w30 hW30
  obtain ⟨hl, hp, hm⟩ := hExcl la pa ma pi hla (hPageIdx la pi pw pe hla _ rfl hpw) hpa hma
  rw [hFold, terminalWritePost, writeFrame _ _ _ _ _ _ hm]
  cases pw <;> simp only [rootPagePost, writeFrame _ _ _ _ _ _ hp, writeFrame _ _ _ _ _ _ hl] <;> rfl

private theorem usize_wrapping_add_small (x y : Usize) (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
  omega

set_option maxHeartbeats 900000 in
theorem settlement_frames
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundleS (sp := sp) env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout)) :
    ∃ plan feePlan r1 r2 l2 l3 l4,
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
        inputs.master inputs.request layout.token_start inputs.hints true rent = .ok (.Ok plan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true plan rent = .ok (.Ok feePlan) ∧
      settleTrace32 solana r1 accounts masterAcc layout.token_start plan l2 =
        .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = () ∧ l3 = l4
       | some fp => feeTrace32 solana r2 accounts masterAcc layout.token_start inputs.withdrawal fp l3 =
           .ok ((.Ok (), ()), l4)) ∧
      (∀ (i : Usize) a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
        fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 a.key = root.pre a.key ∧
        root.post a.key = fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 a.key) ∧
      (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 ∧
      (Std.Usize.wrapping_add layout.token_start 2#usize).val = layout.token_start.val + 2 ∧
      (∀ i j x y, Slice.index_usize accounts i = .ok x →
        Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key) := by
  rcases processAt7_dispatch_faithful_f16S (sp := sp) env program_id accounts instruction_data
      b.u b.s b.v b.w b.lamportPost root hProc b.faithful33 with
    ⟨r, _, _, _, _, hPl, _, _⟩ | ⟨r, _, _, _, _, hPl, _, _⟩ |
    ⟨r, _, _, _, _, hPl, _, _⟩ | ⟨clock, rent', log, _, hRent', hRun, hLog, _⟩
  · exact absurd hLoad (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana program_id accounts instruction_data r () () hPl inputs)
  · exact absurd hLoad (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana program_id accounts instruction_data r () () hPl inputs)
  · exact absurd hLoad (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana program_id accounts instruction_data r () () hPl inputs)
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  have : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent)); subst rent'
  obtain ⟨inputs', layout', ready, plan, feePlan, created, r1, r2, verified, host1, master', image,
    l1, l2, l3, l4, hLoad', hp32, hv32, hMaster', hs32, hf32, _, hw32⟩ :=
    (run32_stagesS (sp := sp)) solana program_id accounts instruction_data clock.slot rent () () log hRun
  have : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad)); subst inputs'
  have : master' = masterAcc := Result.ok_injective (hMaster'.symm.trans hMaster); subst master'
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, isNatP, ma, payer, sysAcc, planned, hMasterP, hNatP, hma, hpayer, _, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨masterP2, isNatP2, hMasterP2, hNatP2, _, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay'⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  have : isNatL = true := Result.ok_injective (hNatL.symm.trans hNat); subst isNatL
  have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat); subst isNatP
  have : isNatP2 = true := Result.ok_injective (hNatP2.symm.trans hNat); subst isNatP2
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  have : masterP2 = masterAcc := Result.ok_injective (hMasterP2.symm.trans hMaster); subst masterP2
  have : layout' = layout := core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay)); subst layout'
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee true inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hTs1Val : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 := by
    exact usize_wrapping_add_small layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)
  have hTs2Val : (Std.Usize.wrapping_add layout.token_start 2#usize).val = layout.token_start.val + 2 := by
    exact usize_wrapping_add_small layout.token_start 2#usize (by change layout.token_start.val + 2 < 2 ^ 32; omega)
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame b.clone b.createMeta b.allocateMeta b.assignMeta b.transferMeta
      b.createExecute b.createBoundary b.s b.u b.unsignedFrame b.signedFrame b.createFrame
      b.v b.w root.pre () r1 pre program_id masterAcc ma payer sysAcc (terminalMarkerSeeds inputs)
      planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact (verifier_foldS (sp := sp)) b.metas b.invoke b.verifierBoundary b.u b.s b.v b.w b.verifierFrame
      (fold32 b.u b.s b.v b.w b.lamportPost root.pre l1) program_id accounts inputs layout
      clock.slot () host1 verified [] l2_30 hv30

  refine ⟨plan, feePlan, r1, r2, l2, l3, l4, hPlanW, hPlanF, hs32, ?_, ?_, hTs1Val, hTs2Val, unique⟩
  · cases feePlan <;> exact hf32
  intro i a hi ha
  constructor
  · rw [hL2Eq]
    exact hL1Frame _ (unique _ _ a payer ha hpayer (by omega)) (unique _ _ a ma ha hma (by omega))
  · rw [hEnd]
    exact terminal_frame b.writeFrame accounts layout inputs.lane verified image created l4 log hw32 root.pre a.key
      (fun la pa ma' pi hla hpi hpa hma' =>
        ⟨unique _ _ la a hla ha (by change (2 : Nat) ≠ i.val; omega),
         unique _ _ pa a hpa ha (by omega), unique _ _ ma' a hma' ha (by omega)⟩)
      (fun la pi pw pe _ _ _ htp =>
        (terminal_page_index_source program_id accounts inputs.lane inputs.withdrawal inputs.has_fee
          true inputs.hints layout hLay la.key _ pi pw pe htp).1)

#print axioms settlement_frames
end AspisE2E.PortH.RuntimeNP
