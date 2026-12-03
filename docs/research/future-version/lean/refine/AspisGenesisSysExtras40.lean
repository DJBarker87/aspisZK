import AspisGenesisSysStatement40
import AspisGenesisSysAntecedent39
import AspisGenesisSysSites39
import AspisGenesisSysSatisfier38

/-! Round 40. The conjuncts that `AntecedentB40` adds to `Antecedent26 .genesis` hold of the
genesis tree `GenesisRoot39 c` whose System leg is any list of one to three System calls
(`LegFacts39`): the page is System-owned at the entry state; the read-back of the created copy
and the metas bound, both on the canonical decomposition. The decomposition of `GenesisRoot39 c`
is unique (`body_unique40`): the System calls of the leg are the maximal System prefix, and the
Token node calls `token ≠ system`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix38
open AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem tokenNotSystem40 (system : solana_pubkey.Pubkey) (c : Ctx39) (systemToken : system ≠ c.token) :
    ¬ IsSystemCall40 system (tokenCall39 c) := by
  intro h
  have h' : (Plan14 c.token c.V).instruction.program_id = system := h
  exact systemToken (h'.symm.trans rfl)

/-- The decomposition of `GenesisRoot39 c` in which `sys` is the maximal System prefix is the
tree's own. -/
theorem canonical_root40 (system : solana_pubkey.Pubkey) (c : Ctx39) (systemToken : system ≠ c.token)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c)))
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21)
    (hroot : GenesisRoot39 c = .call entryIx (Entry26 (layout26 .genesis) c.a) [] b w2 true (Body26 sys tok rest))
    (hnot : ¬ IsSystemCall40 system tok)
    (hshape : PrefixShape26 system (c.a 8) (c.a 2) (SystemInfos26 (layout26 .genesis) c.a)
      .CreateOrAllocateSystemOwned sys) :
    sys = sys39 c := by
  unfold GenesisRoot39 at hroot
  have hbody := (Execution21.call.inj hroot).2.2.2.2.2.2
  have mine : CanonicalSplit40 system (sys39 c) (tokenCall39 c) :=
    canonical_of_shape40 legf.shape (tokenNotSystem40 system c systemToken)
  exact (body_unique40 system sys (sys39 c) tok (tokenCall39 c) rest _ hbody.symm
    (canonical_of_shape40 hshape hnot) mine).1

theorem extras40 (system : solana_pubkey.Pubkey) (c : Ctx39) (d : Distinct28 c.a)
    (systemToken : system ≠ c.token) (nextOwner : (c.a 2).owner = system)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c))) (data : Slice U8)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (laneSlice : Slice U8)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry28 c.a) data = .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry28 c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)))
    (asRef : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key = .ok laneSlice)
    (createOk : processor.create_or_allocate_pda_copy_v1 solana () (c.a 8) (c.a 2) (c.a 9) 8256#usize c.pool
      (PageSeeds30 laneSlice 0#u64 bump) = .ok (.Ok (CreatedPage30 c.pool c.lam),())) :
    PageSystemOwned38 system c.a (GenesisRoot39 c) ∧ ReadBack40 c.pool system c.a data (GenesisRoot39 c) ∧
    SysMetas40 system c.a (GenesisRoot39 c) := by
  refine ⟨?_,?_,?_⟩
  · change (b39 c (c.a 2).key).copied_owner = system
    unfold b39
    rw [entry_world_at28 c.a d c.cells c.lamports c.rest 2 (by omega)]
    exact nextOwner
  · intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hnot hshape inputs' bump' s' loaded' selected' hs'
      copy' created'
    have sysEq := canonical_root40 system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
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
    have nonempty : sys39 c ≠ [] := by
      intro e
      have h1 : (sys39 c).length = 1 ∨ (sys39 c).length = 2 ∨ (sys39 c).length = 3 := legf.shape.1
      rw [e] at h1
      simp at h1
    obtain ⟨q,qlast⟩ : ∃ q, (sys39 c).getLast? = some q := by
      cases h : (sys39 c).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) nonempty
      | some q => exact ⟨q,rfl⟩
    refine ⟨q,qlast,?_⟩
    have post := chain_last30 (sys39 c) (b39 c) (c.leg (b39 c)).fin q legf.chain qlast
    rw [post]
    exact legf.page
  · intro entryIx b w2 sys tok rest hroot hnot hshape p mem ix infos signers b' c' success body hp m hm
    have sysEq := canonical_root40 system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
    subst sysEq
    exact legf.metas p mem ix infos signers b' c' success body hp m hm

#print axioms canonical_root40
#print axioms extras40
end AspisRefine.BorrowFix40G
end
