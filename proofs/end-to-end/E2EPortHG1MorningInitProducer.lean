import E2EPortHL5Lane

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
def InitCopyRecord (key : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (call : CallRecord RS) : Prop :=
  ∃ b a ix infos seeds owner,
    call = .invoke_signed_copy_owner_and_account_v1 b a ix infos seeds 0#usize 1#usize (.Ok (owner, copy)) ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds 0#usize 1#usize = .ok (.Ok (owner, copy)) ∧
    ((∃ payer amount space newOwner,
      solana_system_interface.instruction.create_account payer key amount space newOwner = .ok ix) ∨
    ∃ newOwner, solana_system_interface.instruction.assign key newOwner = .ok ix)

/-- The producer is the final record of this exact helper return. -/
def ProducedInitCopy (key : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (log : List (CallRecord RS)) : Prop :=
  ∃ earlier record, log = earlier ++ [record] ∧ InitCopyRecord key copy record

set_option hygiene false in
macro "initProducerLeaf" : tactic => `(tactic|
  first
  | (obtain ⟨raw, emitted⟩ := logged_copyOA_inv h
     refine ⟨_, _, emitted, ⟨_, _, _, _, _, _, rfl, raw, ?_⟩⟩
     first | exact .inl ⟨_, _, _, _, by assumption⟩ | exact .inr ⟨_, by assumption⟩)
  | (have hh := Result.ok_injective h
     simp only [Prod.mk.injEq] at hh
     obtain ⟨rfl, rfl⟩ := hh
     first | exact (hr : False).elim | exact absurd hr (by assumption)))

set_option hygiene false in
macro "initProducerStep" : tactic => `(tactic|
  first
  | initProducerLeaf
  | (obtain ⟨_a, hm, h⟩ := bindInv h
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩; subst hxy)
     try dsimp only [Aeneas.Std.uncurry] at h
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 1500000 in
theorem prim_produces_init_copy
    {st st' : LS} {payer account sysacct : solana_account_info.AccountInfo} {payerOwner pool : solana_pubkey.Pubkey}
    {size : Usize} {seeds : Slice (Slice U8)} {owner : solana_pubkey.Pubkey} {copy : account_write.AccountCopyV1}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer payerOwner account sysacct
      size pool seeds = .ok (.Ok (owner, copy), st')) :
    ProducedInitCopy account.key copy st'.2 := by
  have hr : resOk ((core.result.Result.Ok (owner, copy) : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)) := trivial
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  repeat' initProducerStep

private theorem prim_produces_init_copy_on_reply
    {st st' : LS} {payer account sysacct : solana_account_info.AccountInfo} {payerOwner pool : solana_pubkey.Pubkey}
    {size : Usize} {seeds : Slice (Slice U8)} {answer}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer payerOwner account sysacct
      size pool seeds = .ok (answer, st')) :
    ∀ owner copy, answer = .Ok (owner, copy) → ProducedInitCopy account.key copy st'.2 := by
  intro owner copy returned
  subst answer
  exact prim_produces_init_copy h

set_option hygiene false in
macro "laneProducerLeaf" : tactic => `(tactic|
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
macro "laneProducerStep" : tactic => `(tactic|
  first
  | laneProducerLeaf
  | (obtain ⟨_a, hm, h⟩ := bindInv h
     try (have e := Result.ok_injective hm; subst e)
     try (have hProducer := prim_produces_init_copy_on_reply hm; rcases _a with ⟨_, _⟩; dsimp only at hProducer)
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩; subst hxy)
     try dsimp only [Aeneas.Std.uncurry] at h
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

/-- The successful lane helper adds a copy at the actual root account
position only if its signed call returned that exact copy. -/
def InitSlotProducer (accounts : Slice solana_account_info.AccountInfo) (i : Usize)
    (copied : Option account_write.AccountCopyV1) (log : List (CallRecord RS)) : Prop :=
  ∀ copy, copied = some copy → ∃ account, Slice.index_usize accounts i = .ok account ∧
    ProducedInitCopy account.key copy log

set_option maxHeartbeats 1500000 in
theorem lane_native_producer
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer}
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st
      = .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → InitSlotProducer accounts
      (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) reply.2 st'.2 := by
  intro hr reply accepted
  subst answer
  unfold InitSlotProducer
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  repeat' laneProducerStep

set_option maxHeartbeats 1500000 in
theorem lane_spl_producer
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer}
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st
      = .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → InitSlotProducer accounts
      (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) reply.2 st'.2 := by
  intro hr reply accepted
  subst answer
  unfold InitSlotProducer
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  repeat' laneProducerStep

#print axioms lane_native_producer
#print axioms lane_spl_producer

#print axioms prim_produces_init_copy
end AspisE2E.PortH.L5
