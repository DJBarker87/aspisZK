import AspisStateRawInitialize6
import AspisStateRawVaultFrame6
noncomputable section
namespace AspisRefine.State.RawInitialize6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "initialize_facts6" : tactic => withMainContext do
  let localExpr (n : Name) := Term.elabTerm (mkIdent n) none
  let locals (ns : List Name) := ns.toArray.mapM localExpr
  let fst (e : Expr) := do whnf (← mkAppM ``Prod.fst #[e])
  let snd (e : Expr) := do whnf (← mkAppM ``Prod.snd #[e])
  let add (n : String) (proof : Expr) : TacticM Unit := do
    let proofName := mkIdent (Name.mkSimple n)
    let proofSyntax ← Term.exprToSyntax proof
    evalTactic (← `(tactic| (have $proofName:ident := $proofSyntax)))
  let ctx ← getLCtx
  for d in ctx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    unless lhs.isAppOf ``pair_forest.create_initialize_lane_if_needed_v1 ||
      lhs.isAppOf ``processor.initialize_vault_account ||
      lhs.isAppOf ``processor.create_or_allocate_pda_copy_owner_and_account_v1 do continue
    let args := lhs.getAppArgs
    let returned := rhs.getAppArgs.back!
    let answer ← fst returned
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let value := answer.getAppArgs.back!
    let after ← snd returned
    if lhs.isAppOf ``pair_forest.create_initialize_lane_if_needed_v1 then
      let numeral ← whnf (← mkAppM ``UScalar.val #[args[5]!])
      let n := numeral.natLit!
      let preArgs ← locals [`eqRow,`clone,`builders,`transfer,`u,`s,`v,`w,`ur,`sr,`cr,`visible,`before,`pool,`accounts,`unique]
      let partialApp ← mkAppM ``lane_retained6 (preArgs ++ #[args[4]!,args[5]!])
      let type ← whnf (← inferType partialApp)
      let bound ← Term.elabTerm (← `(by decide)) (some type.bindingDomain!)
      let proof ← mkAppM ``lane_retained6 (preArgs ++ #[args[4]!,args[5]!,bound,args[6]!,← fst value,← snd value,
        ← fst args[7]!,← fst after,← snd args[7]!,← snd after,mkFVar d.fvarId])
      add s!"laneFacts{n}" proof
      let copyName := mkIdent (Name.mkSimple s!"laneCopy{n}")
      let copy ← Term.exprToSyntax (← snd value)
      evalTactic (← `(tactic| let $copyName := $copy))
    if lhs.isAppOf ``processor.initialize_vault_account then
      let preArgs ← locals [`clone,`builders,`metas,`transfer,`u,`s,`v,`w,`ur,`sr,`unsignedCopy,`before]
      add "vaultFacts6" (← mkAppM ``vault_frame6 (preArgs ++ #[← fst args[2]!,← fst after,← snd args[2]!,← snd after] ++ #[args[3]!,args[4]!,args[5]!,args[6]!,args[7]!,args[8]!,args[10]!,args[9]!,args[11]!,mkFVar d.fvarId]))
    if lhs.isAppOf ``processor.create_or_allocate_pda_copy_owner_and_account_v1 then
      let tail := #[← fst args[2]!,← fst after,← snd args[2]!,← snd after,args[3]!,args[5]!,args[6]!,args[4]!,args[7]!,args[8]!,args[9]!,← fst value,← snd value,mkFVar d.fvarId]
      let targetName := mkIdent `masterTarget6
      let target ← Term.exprToSyntax args[5]!
      evalTactic (← `(tactic| let $targetName := $target))
      let valueName := mkIdent `masterValue6
      let copied ← Term.exprToSyntax (← snd value)
      evalTactic (← `(tactic| let $valueName := $copied))
      add "masterCopy6" (← mkAppM ``owner_copy_endpoint6 ((← locals [`clone,`u,`s,`v,`w,`visible,`before]) ++ tail))
      add "masterFrame6" (← mkAppM ``owner_copy_frame6 ((← locals [`clone,`builders,`transfer,`u,`s,`v,`w,`ur,`sr,`cr,`before]) ++ tail))

macro "take_initialize_lane6 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨answer6,rt6⟩,call6,$h⟩ := bind_ok_inv _ _ _ $h
  dsimp only [Aeneas.Std.uncurry] at *
  rcases answer6 with value6 | err6
  all_goals first
  | (have bad6 := congrArg Prod.fst (Result.ok_injective $h); cases bad6)
  | (rcases value6 with ⟨owner6,copy6⟩; simp only [bind_ok] at *)))

theorem initialize_retained_copies6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (plan : pair_forest.InitializePlanV1) (created : pair_forest.InitializeCreatedV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (r,[]) =
      .ok (.Ok created,(a,calls))) :
    ∀ slot account copied, slot.val < 9 → Slice.index_usize accounts slot = .ok account →
      Array.index_usize created.created slot = .ok copied →
      match copied with
      | none => fold u s v w before (calls.map Entry.pool) account.key = before account.key
      | some copy => fold u s v w before (calls.map Entry.pool) account.key = copy := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨ma,hma,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨mint,hmint,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨vault,hvault,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨token,htoken,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨payer,hpayer,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨system,hsystem,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨createMaster,hcreate,h⟩ := bind_ok_inv _ _ _ h
  cases createMaster with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    take_initialize_lane6 h
    obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨result,rt⟩,vaultCreation,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases result with
    | Err e =>
      have bad := congrArg Prod.fst (Result.ok_injective h)
      cases bad
    | Ok done =>
      cases done
      have he := Result.ok_injective h
      cases he
      simp only [Aeneas.Std.lift] at *
      simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,
        pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] at *
      initialize_facts6
      intro slot account copied bound input indexed
      have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
        slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
      rcases casesSlot with hs | hs | hs | hs | hs | hs | hs | hs | hs
      · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 0#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts1).1 0#usize account input (by decide) (by decide)]
        rw [(laneFacts0).1 0#usize account input (by decide) (by decide)]
        rfl
      · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 1#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 1#usize account input (by decide) (by decide)]
        rw [(laneFacts1).1 1#usize account input (by decide) (by decide)]
        change match laneCopy0 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy0 with
        | none =>
          rw [(laneFacts0).2.2 hc]
          rfl
        | some copy =>
          apply (laneFacts0).2.1 account _ copy hc
          have indexEq := initialize_lane_index 0#usize 1#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 2#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 2#usize account input (by decide) (by decide)]
        rw [(laneFacts2).1 2#usize account input (by decide) (by decide)]
        change match laneCopy1 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy1 with
        | none =>
          rw [(laneFacts1).2.2 hc]
          rw [(laneFacts0).1 2#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts1).2.1 account _ copy hc
          have indexEq := initialize_lane_index 1#usize 2#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 3#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 3#usize account input (by decide) (by decide)]
        rw [(laneFacts3).1 3#usize account input (by decide) (by decide)]
        change match laneCopy2 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy2 with
        | none =>
          rw [(laneFacts2).2.2 hc]
          rw [(laneFacts1).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 3#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts2).2.1 account _ copy hc
          have indexEq := initialize_lane_index 2#usize 3#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 4#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 4#usize account input (by decide) (by decide)]
        rw [(laneFacts4).1 4#usize account input (by decide) (by decide)]
        change match laneCopy3 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy3 with
        | none =>
          rw [(laneFacts3).2.2 hc]
          rw [(laneFacts2).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 4#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts3).2.1 account _ copy hc
          have indexEq := initialize_lane_index 3#usize 4#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 5#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 5#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 5#usize account input (by decide) (by decide)]
        rw [(laneFacts5).1 5#usize account input (by decide) (by decide)]
        change match laneCopy4 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy4 with
        | none =>
          rw [(laneFacts4).2.2 hc]
          rw [(laneFacts3).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 5#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts4).2.1 account _ copy hc
          have indexEq := initialize_lane_index 4#usize 5#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 6#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 6#usize account input (by decide) (by decide)]
        rw [(laneFacts6).1 6#usize account input (by decide) (by decide)]
        change match laneCopy5 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy5 with
        | none =>
          rw [(laneFacts5).2.2 hc]
          rw [(laneFacts4).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 6#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts5).2.1 account _ copy hc
          have indexEq := initialize_lane_index 5#usize 6#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 7#usize 10#usize account _ (by decide) input (by assumption))]
        rw [(laneFacts7).1 7#usize account input (by decide) (by decide)]
        change match laneCopy6 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy6 with
        | none =>
          rw [(laneFacts6).2.2 hc]
          rw [(laneFacts5).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 7#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 7#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts6).2.1 account _ copy hc
          have indexEq := initialize_lane_index 6#usize 7#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
      · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using hs
        subst slot
        simp only [Array.index_usize,Array.make] at indexed
        have copiedEq := Result.ok_injective indexed
        subst copied
        rw [vaultFacts6 account.key
          (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
          (unique_accounts_disjoint eqRow accounts unique 8#usize 10#usize account _ (by decide) input (by assumption))]
        change match laneCopy7 with
          | none => fold u s v w before _ account.key = before account.key
          | some copy => fold u s v w before _ account.key = copy
        cases hc : laneCopy7 with
        | none =>
          rw [(laneFacts7).2.2 hc]
          rw [(laneFacts6).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 8#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 8#usize account input (by decide) (by decide)]
          rfl
        | some copy =>
          apply (laneFacts7).2.1 account _ copy hc
          have indexEq := initialize_lane_index 7#usize 8#usize (by decide) (by decide)
          simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
          rwa [indexEq]
  | true =>
    simp only [ite_true,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨mintBytes,hbytes,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨made,rt⟩,masterCreation,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
      have bad := congrArg Prod.fst (Result.ok_injective h)
      cases bad
    | Ok value =>
      rcases value with ⟨owner,copy⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      take_initialize_lane6 h
      obtain ⟨payerOwner,howner,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨result,rt⟩,vaultCreation,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases result with
      | Err e =>
        have bad := congrArg Prod.fst (Result.ok_injective h)
        cases bad
      | Ok done =>
        cases done
        have he := Result.ok_injective h
        cases he
        simp only [Aeneas.Std.lift] at *
        simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX,
          pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] at *
        initialize_facts6
        intro slot account copied bound input indexed
        have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
          slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
        rcases casesSlot with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 0#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 0#usize account input (by decide) (by decide)]
          rw [(laneFacts0).1 0#usize account input (by decide) (by decide)]
          change fold u s v w before _ account.key = masterValue6
          have same : masterTarget6 = account := Result.ok_injective
            ((show Slice.index_usize accounts 0#usize = .ok masterTarget6 from by assumption).symm.trans input)
          rw [← same]
          exact masterCopy6
        · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 1#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 1#usize account input (by decide) (by decide)]
          rw [(laneFacts1).1 1#usize account input (by decide) (by decide)]
          change match laneCopy0 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy0 with
          | none =>
            rw [(laneFacts0).2.2 hc]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 1#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 1#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts0).2.1 account _ copy hc
            have indexEq := initialize_lane_index 0#usize 1#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 2#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 2#usize account input (by decide) (by decide)]
          rw [(laneFacts2).1 2#usize account input (by decide) (by decide)]
          change match laneCopy1 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy1 with
          | none =>
            rw [(laneFacts1).2.2 hc]
            rw [(laneFacts0).1 2#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 2#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 2#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts1).2.1 account _ copy hc
            have indexEq := initialize_lane_index 1#usize 2#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 3#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 3#usize account input (by decide) (by decide)]
          rw [(laneFacts3).1 3#usize account input (by decide) (by decide)]
          change match laneCopy2 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy2 with
          | none =>
            rw [(laneFacts2).2.2 hc]
            rw [(laneFacts1).1 3#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 3#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 3#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 3#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts2).2.1 account _ copy hc
            have indexEq := initialize_lane_index 2#usize 3#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 4#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 4#usize account input (by decide) (by decide)]
          rw [(laneFacts4).1 4#usize account input (by decide) (by decide)]
          change match laneCopy3 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy3 with
          | none =>
            rw [(laneFacts3).2.2 hc]
            rw [(laneFacts2).1 4#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 4#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 4#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 4#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 4#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts3).2.1 account _ copy hc
            have indexEq := initialize_lane_index 3#usize 4#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 5#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 5#usize account input (by decide) (by decide)]
          rw [(laneFacts5).1 5#usize account input (by decide) (by decide)]
          change match laneCopy4 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy4 with
          | none =>
            rw [(laneFacts4).2.2 hc]
            rw [(laneFacts3).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 5#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 5#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 5#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 5#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts4).2.1 account _ copy hc
            have indexEq := initialize_lane_index 4#usize 5#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 6#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 6#usize account input (by decide) (by decide)]
          rw [(laneFacts6).1 6#usize account input (by decide) (by decide)]
          change match laneCopy5 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy5 with
          | none =>
            rw [(laneFacts5).2.2 hc]
            rw [(laneFacts4).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 6#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 6#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 6#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 6#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts5).2.1 account _ copy hc
            have indexEq := initialize_lane_index 5#usize 6#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 7#usize 10#usize account _ (by decide) input (by assumption))]
          rw [(laneFacts7).1 7#usize account input (by decide) (by decide)]
          change match laneCopy6 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy6 with
          | none =>
            rw [(laneFacts6).2.2 hc]
            rw [(laneFacts5).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts4).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 7#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 7#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 7#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 7#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts6).2.1 account _ copy hc
            have indexEq := initialize_lane_index 6#usize 7#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]
        · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using hs
          subst slot
          simp only [Array.index_usize,Array.make] at indexed
          have copiedEq := Result.ok_injective indexed
          subst copied
          rw [vaultFacts6 account.key
            (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
            (unique_accounts_disjoint eqRow accounts unique 8#usize 10#usize account _ (by decide) input (by assumption))]
          change match laneCopy7 with
            | none => fold u s v w before _ account.key = before account.key
            | some copy => fold u s v w before _ account.key = copy
          cases hc : laneCopy7 with
          | none =>
            rw [(laneFacts7).2.2 hc]
            rw [(laneFacts6).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts5).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts4).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts3).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts2).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts1).1 8#usize account input (by decide) (by decide)]
            rw [(laneFacts0).1 8#usize account input (by decide) (by decide)]
            exact masterFrame6 account.key
              (unique_accounts_disjoint eqRow accounts unique 8#usize 12#usize account _ (by decide) input (by assumption))
              (unique_accounts_disjoint eqRow accounts unique 8#usize 0#usize account _ (by decide) input (by assumption))
          | some copy =>
            apply (laneFacts7).2.1 account _ copy hc
            have indexEq := initialize_lane_index 7#usize 8#usize (by decide) (by decide)
            simp only [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX] at indexEq
            rwa [indexEq]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_retained_copies6
#print axioms initialize_retained_copies6
end AspisRefine.State.RawInitialize6
end
