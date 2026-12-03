import AspisRolloverSysEq30

/-! Round 30. The four conjuncts that `Antecedent30` adds to `Antecedent26
.rollover`, for the witness root: `pool ≠ system` is a hypothesis; the next page
is System-owned at the entry state; the read-back of the created copy (the copy
returned by the helper at the actual source values is `CreatedPage30`, the
post-state at the new page of the single System call); and the metas of the
System call are the payer and the new page. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix26 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem extras30 (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a)
    (systemToken : system ≠ c.token) (nextOwner : (c.a 3).owner = system)
    (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) (data : Slice U8)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (laneSlice : Slice U8)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry30 c.a) data = .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry30 c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump,4#usize,11#usize)))
    (asRef : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key = .ok laneSlice)
    (createOk : processor.create_or_allocate_pda_copy_v1 solana () (c.a 9) (c.a 3) (c.a 10) 8256#usize c.pool
      (PageSeeds30 laneSlice 1#u64 bump) = .ok (.Ok (CreatedPage30 c.pool c.lam),())) :
    PageSystemOwned30 system c.a (RolloverRoot30 c) ∧ ReadBack30 c.pool system c.a data (RolloverRoot30 c) ∧
    SysMetas30 system c.a (RolloverRoot30 c) := by
  refine ⟨?_,?_,?_⟩
  · change (b30 c (c.a 3).key).copied_owner = system
    unfold b30
    rw [entry_world_at30 c.a d c.cells c.lamports c.rest 3 (by omega)]
    exact nextOwner
  · intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hshape inputs' next' bump' s' loaded' selected' hs'
      copy' created'
    have sysEq := sys_eq30 system c systemToken entryIx b w2 sys tok rest hroot hshape
    subst sysEq
    have inputsEq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (loaded'.symm.trans loadOk))
    subst inputsEq
    have sel := core.result.Result.Ok.inj (Result.ok_injective (selected'.symm.trans selectOk))
    have mode := congrArg Prod.fst sel
    obtain ⟨-,hn,hb⟩ := pair_forest.PairForestDepositPageModeV1.FreshRollover.inj mode
    subst hn hb
    have sEq : s' = laneSlice := Result.ok_injective (hs'.symm.trans asRef)
    subst sEq
    have copyEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (created'.symm.trans createOk)))
    subst copyEq
    refine ⟨sysCall30 c,rfl,?_⟩
    change b'30 c (c.a 3).key = CreatedPage30 c.pool c.lam
    simp [b'30]
  · intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
    have sysEq := sys_eq30 system c systemToken entryIx b w2 sys tok rest hroot hshape
    subst sysEq
    have pEq : p = sysCall30 c := by simpa using mem
    subst pEq
    simp only [sysCall30,Execution21.call.injEq] at hp
    obtain ⟨hix,-⟩ := hp
    subst hix
    exact metas.2.2 m hm

#print axioms extras30
end AspisRefine.BorrowFix30
end
