import AspisGenesisSysAntecedent38

/-! Round 38. Two facts about the witness root `GenesisSysRoot38`. First, the only
decomposition of the root whose prefix has the shape of System calls is the single System
call (`sys_eq38`): the entry body is the System call, the Token call and two writes, and
the Token call is not a System call (`system ≠ token`). Second, the three conjuncts that
`AntecedentB38` adds to `Antecedent26 .genesis` hold of the witness root (`extras38`):
the page is System-owned at the entry state; the read-back of the created copy (the copy the
helper returns at the actual source values is `CreatedPage30`, the post-state at the new
page of the single System call); and the metas of the System call address the payer and the
page. `pool ≠ system` is a hypothesis of the witness. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix26 AspisRefine.BorrowFix28
open AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem tokenCall_program38 (c : Ctx38) : (Plan14 c.token c.V).instruction.program_id = c.token := rfl

theorem sys_eq38 (system : solana_pubkey.Pubkey) (c : Ctx38) (systemToken : system ≠ c.token)
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21)
    (hroot : GenesisSysRoot38 c = .call entryIx (Entry26 (layout26 .genesis) c.a) [] b w2 true (Body26 sys tok rest))
    (hshape : PrefixShape26 system (c.a 8) (c.a 2) (SystemInfos26 (layout26 .genesis) c.a)
      .CreateOrAllocateSystemOwned sys) :
    sys = [sysCall38 c] := by
  unfold GenesisSysRoot38 at hroot
  have hbody := (Execution21.call.inj hroot).2.2.2.2.2.2
  unfold Body26 at hbody
  clear hroot
  revert hbody hshape
  induction sys using List.rec with
  | nil =>
    intro hshape hbody
    exfalso
    have := hshape.1
    simp at this
  | cons p ps _ =>
    intro hshape hbody
    cases ps with
    | nil =>
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp := hbody.1
      simp [← hp]
    | cons p2 ps2 =>
      exfalso
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp2 := hbody.2.1
      obtain ⟨-,all⟩ := hshape
      obtain ⟨ix,signers,b0,c0,body0,hq,program,-⟩ := all p2 (by simp)
      rw [← hp2] at hq
      simp only [tokenCall38,Execution21.call.injEq] at hq
      obtain ⟨hix,-⟩ := hq
      rw [← hix,tokenCall_program38] at program
      exact systemToken program.symm

#print axioms sys_eq38

theorem extras38 (system : solana_pubkey.Pubkey) (c : Ctx38) (d : Distinct28 c.a)
    (systemToken : system ≠ c.token) (nextOwner : (c.a 2).owner = system)
    (metas : SystemMetas30 c.ix (c.a 8).key (c.a 2).key) (data : Slice U8)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (laneSlice : Slice U8)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry28 c.a) data = .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry28 c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)))
    (asRef : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key = .ok laneSlice)
    (createOk : processor.create_or_allocate_pda_copy_v1 solana () (c.a 8) (c.a 2) (c.a 9) 8256#usize c.pool
      (PageSeeds30 laneSlice 0#u64 bump) = .ok (.Ok (CreatedPage30 c.pool c.lam),())) :
    PageSystemOwned38 system c.a (GenesisSysRoot38 c) ∧ ReadBack38 c.pool system c.a data (GenesisSysRoot38 c) ∧
    SysMetas38 system c.a (GenesisSysRoot38 c) := by
  refine ⟨?_,?_,?_⟩
  · change (b38 c (c.a 2).key).copied_owner = system
    unfold b38
    rw [entry_world_at28 c.a d c.cells c.lamports c.rest 2 (by omega)]
    exact nextOwner
  · intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hshape inputs' bump' s' loaded' selected' hs'
      copy' created'
    have sysEq := sys_eq38 system c systemToken entryIx b w2 sys tok rest hroot hshape
    subst sysEq
    have inputsEq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (loaded'.symm.trans loadOk))
    subst inputsEq
    have sel := core.result.Result.Ok.inj (Result.ok_injective (selected'.symm.trans selectOk))
    have mode := congrArg Prod.fst sel
    obtain ⟨-,hb⟩ := pair_forest.PairForestDepositPageModeV1.FreshGenesis.inj mode
    subst hb
    have sEq : s' = laneSlice := Result.ok_injective (hs'.symm.trans asRef)
    subst sEq
    have copyEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (created'.symm.trans createOk)))
    subst copyEq
    refine ⟨sysCall38 c,rfl,?_⟩
    change b'38 c (c.a 2).key = CreatedPage30 c.pool c.lam
    simp [b'38]
  · intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
    have sysEq := sys_eq38 system c systemToken entryIx b w2 sys tok rest hroot hshape
    subst sysEq
    have pEq : p = sysCall38 c := by simpa using mem
    subst pEq
    simp only [sysCall38,Execution21.call.injEq] at hp
    obtain ⟨hix,-⟩ := hp
    subst hix
    exact metas.2.2 m hm

#print axioms extras38
end AspisRefine.BorrowFix38
end
