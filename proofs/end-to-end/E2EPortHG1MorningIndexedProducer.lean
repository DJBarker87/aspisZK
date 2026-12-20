import E2EPortHG1MorningInitProducer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The precise returned copy of the signed creation or assign record
for the indicated slot key. -/
def IndexedInitCopyRecord (key : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (call : CallRecord RS) : Prop :=
  ∃ b a ix infos seeds owner,
    call = .invoke_signed_copy_owner_and_account_v1 b a ix infos seeds 0#usize 1#usize (.Ok (owner, copy)) ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds 0#usize 1#usize = .ok (.Ok (owner, copy)) ∧
    ((∃ payer amount space newOwner,
      solana_system_interface.instruction.create_account payer key amount space newOwner = .ok ix) ∨
    ∃ newOwner, solana_system_interface.instruction.assign key newOwner = .ok ix) ∧
    ∃ account, Slice.index_usize infos 1#usize = .ok account ∧ account.key = key

theorem IndexedInitCopyRecord.forget {key : solana_pubkey.Pubkey} {copy : account_write.AccountCopyV1}
    {record : CallRecord RS} (indexed : IndexedInitCopyRecord key copy record) : InitCopyRecord key copy record := by
  obtain ⟨before, after, ix, infos, seeds, owner, shape, returned, built, _⟩ := indexed
  exact ⟨before, after, ix, infos, seeds, owner, shape, returned, built⟩

private theorem index1_of_cloned_target (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {target payerCopy targetCopy sysCopy : solana_account_info.AccountInfo}
    {release : solana_account_info.AccountInfo → Unit}
    (cloned : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone target = .ok (targetCopy, release))
    {infos : Slice solana_account_info.AccountInfo}
    (assembled : lift (Array.to_slice (Array.make 3#usize [payerCopy, targetCopy, sysCopy])) = .ok infos) :
    ∃ account, Slice.index_usize infos 1#usize = .ok account ∧ account.key = target.key := by
  have same := clone _ _ _ cloned
  have sliceEq := Result.ok_injective assembled
  rw [← sliceEq]
  refine ⟨target, ?_, rfl⟩
  simp [Array.to_slice, Slice.index_usize, Slice.from_val, Array.make, same]

/-- The producer is the final record of this exact helper return. -/
def ProducedIndexedInitCopy (key : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (log : List (CallRecord RS)) : Prop :=
  ∃ earlier record, log = earlier ++ [record] ∧ IndexedInitCopyRecord key copy record

set_option hygiene false in
macro "indexedInitProducerLeaf" : tactic => `(tactic|
  first
  | (obtain ⟨raw, emitted⟩ := logged_copyOA_inv h
     refine ⟨_, _, emitted, ⟨_, _, _, _, _, _, rfl, raw, ?_, ?_⟩⟩
     · first | exact .inl ⟨_, _, _, _, by assumption⟩ | exact .inr ⟨_, by assumption⟩
     · exact index1_of_cloned_target clone (by assumption) (by assumption))
  | (have hh := Result.ok_injective h
     simp only [Prod.mk.injEq] at hh
     obtain ⟨rfl, rfl⟩ := hh
     first | exact (hr : False).elim | exact absurd hr (by assumption)))

set_option hygiene false in
macro "indexedInitProducerStep" : tactic => `(tactic|
  first
  | indexedInitProducerLeaf
  | (obtain ⟨_a, hm, h⟩ := bindInv h
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩; subst hxy)
     try dsimp only [Aeneas.Std.uncurry] at h
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 1500000 in
theorem prim_produces_indexed_init_copy
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {st st' : LS} {payer account sysacct : solana_account_info.AccountInfo} {payerOwner pool : solana_pubkey.Pubkey}
    {size : Usize} {seeds : Slice (Slice U8)} {owner : solana_pubkey.Pubkey} {copy : account_write.AccountCopyV1}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer payerOwner account sysacct
      size pool seeds = .ok (.Ok (owner, copy), st')) :
    ProducedIndexedInitCopy account.key copy st'.2 := by
  have hr : resOk ((core.result.Result.Ok (owner, copy) : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)) := trivial
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  repeat' indexedInitProducerStep

private theorem prim_produces_indexed_init_copy_on_reply
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {st st' : LS} {payer account sysacct : solana_account_info.AccountInfo} {payerOwner pool : solana_pubkey.Pubkey}
    {size : Usize} {seeds : Slice (Slice U8)} {answer}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer payerOwner account sysacct
      size pool seeds = .ok (answer, st')) :
    ∀ owner copy, answer = .Ok (owner, copy) → ProducedIndexedInitCopy account.key copy st'.2 := by
  intro owner copy returned
  subst answer
  exact prim_produces_indexed_init_copy clone h

set_option hygiene false in
macro "indexedLaneProducerLeaf" : tactic => `(tactic|
  first
  | (obtain ⟨matched, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
     rw [← core.result.Result.Ok.inj matched]
     intro copy atCopy
     first
     | (cases atCopy; all_goals fail "created case")
     | (have aligned := Option.some.inj atCopy
        subst copy
        exact ⟨_, by assumption, hProducer _ _ rfl⟩))
  | (have hh := Result.ok_injective h
     simp only [Prod.mk.injEq] at hh
     obtain ⟨rfl, rfl⟩ := hh
     exact absurd hr (by assumption)))

set_option hygiene false in
macro "indexedLaneProducerStep" : tactic => `(tactic|
  first
  | indexedLaneProducerLeaf
  | (obtain ⟨_a, hm, h⟩ := bindInv h
     try (have e := Result.ok_injective hm; subst e)
     try (have hProducer := prim_produces_indexed_init_copy_on_reply clone hm; rcases _a with ⟨_, _⟩; dsimp only at hProducer)
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩; subst hxy)
     try dsimp only [Aeneas.Std.uncurry] at h
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

/-- The successful lane helper adds a copy at the actual root account
position only if its signed call returned that exact copy. -/
def IndexedInitSlotProducer (accounts : Slice solana_account_info.AccountInfo) (i : Usize)
    (copied : Option account_write.AccountCopyV1) (log : List (CallRecord RS)) : Prop :=
  ∀ copy, copied = some copy → ∃ account, Slice.index_usize accounts i = .ok account ∧
    ProducedIndexedInitCopy account.key copy log

set_option maxHeartbeats 1500000 in
theorem lane_native_indexed_producer
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer}
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st
      = .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitSlotProducer accounts
      (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) reply.2 st'.2 := by
  intro hr reply accepted
  subst answer
  unfold IndexedInitSlotProducer
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  repeat' indexedLaneProducerStep

set_option maxHeartbeats 1500000 in
theorem lane_spl_indexed_producer
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer}
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st
      = .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitSlotProducer accounts
      (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) reply.2 st'.2 := by
  intro hr reply accepted
  subst answer
  unfold IndexedInitSlotProducer
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  repeat' indexedLaneProducerStep

#print axioms lane_native_indexed_producer
#print axioms lane_spl_indexed_producer

#print axioms prim_produces_indexed_init_copy
end AspisE2E.PortH.L5
