import E2EPortHG1MorningIndexedProducer
import E2EPortHL5Accts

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

/-- Keep the exact producing log split for each present slot, indexed by
its original position in the initializer's copy array. -/
def IndexedInitCopiesProduced (accounts : Slice solana_account_info.AccountInfo)
    (copies : List (Option account_write.AccountCopyV1)) (log : List (CallRecord RS)) : Prop :=
  ∀ i copy, copies[i.val]? = some (some copy) →
    ∃ account earlier record later, Slice.index_usize accounts i = .ok account ∧
      log = earlier ++ record :: later ∧ IndexedInitCopyRecord account.key copy record

theorem IndexedInitCopiesProduced.prefix {accounts : Slice solana_account_info.AccountInfo}
    {copies : List (Option account_write.AccountCopyV1)} {before after : List (CallRecord RS)}
    (retained : IndexedInitCopiesProduced accounts copies before) (prefixLog : before <+: after) :
    IndexedInitCopiesProduced accounts copies after := by
  obtain ⟨suffix, rfl⟩ := prefixLog
  intro i copy found
  obtain ⟨account, earlier, record, later, slot, written, producing⟩ := retained i copy found
  exact ⟨account, earlier, record, later ++ suffix, slot, by rw [written, List.append_assoc]; rfl, producing⟩

private theorem IndexedInitCopiesProduced.push {accounts : Slice solana_account_info.AccountInfo}
    {copies : List (Option account_write.AccountCopyV1)} {before after : List (CallRecord RS)}
    {copied : Option account_write.AccountCopyV1} (i : Usize) (position : i.val = copies.length)
    (retained : IndexedInitCopiesProduced accounts copies before) (prefixLog : before <+: after)
    (current : IndexedInitSlotProducer accounts i copied after) :
    IndexedInitCopiesProduced accounts (copies ++ [copied]) after := by
  intro j copy found
  by_cases prior : j.val < copies.length
  · rw [List.getElem?_append_left prior] at found
    exact (retained.prefix prefixLog) j copy found
  · have valid := (List.getElem?_eq_some_iff.mp found).1
    have jpos : j.val = copies.length := by simp only [List.length_append, List.length_singleton] at valid; omega
    have same : j = i := UScalar.eq_of_val_eq (jpos.trans position.symm)
    subst j
    rw [position, List.getElem?_append_right (le_refl _), Nat.sub_self] at found
    obtain ⟨account, atAccount, earlier, record, last, producing⟩ := current copy (Option.some.inj found)
    exact ⟨account, earlier, record, [], atAccount, last, producing⟩

theorem produced_indexed_init_copies_nil (accounts : Slice solana_account_info.AccountInfo)
    (log : List (CallRecord RS)) : IndexedInitCopiesProduced accounts [] log := by
  intro _ _ impossible
  cases impossible

theorem master_indexed_producer_step
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {st st' : LS} {answer} {payer account system : solana_account_info.AccountInfo} {payerOwner : solana_pubkey.Pubkey}
    {seeds : Slice (Slice U8)}
    (atMaster : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok account)
    (run : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer payerOwner account system
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES pool seeds = .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitCopiesProduced accounts [some reply.2] st'.2 := by
  intro _ reply returned
  obtain ⟨owner, copy⟩ := reply
  subst answer
  apply IndexedInitCopiesProduced.push pair_forest.FOREST_MASTER_ACCOUNT_INDEX
    (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; rfl)
    (produced_indexed_init_copies_nil accounts st'.2) (List.prefix_refl _)
  intro c same
  cases same
  exact ⟨account, atMaster, prim_produces_indexed_init_copy clone run⟩

private theorem lane_indexed_producer_step
    {accounts : Slice solana_account_info.AccountInfo} {lane : Usize} {st st' : LS}
    {answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError} {copies : List (Option account_write.AccountCopyV1)}
    (retained : IndexedInitCopiesProduced accounts copies st.2)
    (position : (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val = copies.length)
    (prefixLog : resOk answer → st.2 <+: st'.2)
    (produced : resOk answer → ∀ reply, answer = .Ok reply → IndexedInitSlotProducer accounts
      (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) reply.2 st'.2) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitCopiesProduced accounts (copies ++ [reply.2]) st'.2 := by
  intro hr reply returned
  exact retained.push _ position (prefixLog hr) (produced hr reply returned)

theorem native_lane_indexed_copies_step
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer} {copies : List (Option account_write.AccountCopyV1)}
    (retained : IndexedInitCopiesProduced accounts copies st.2)
    (position : (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val = copies.length)
    (run : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st =
      .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitCopiesProduced accounts (copies ++ [reply.2]) st'.2 :=
  lane_indexed_producer_step retained position
    (pair_forest_create_native_initialize_lane_if_needed_v1_pres (logPrefixPres solana _) (List.prefix_refl _) run)
    (lane_native_indexed_producer clone run)

theorem spl_lane_indexed_copies_step
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {payerOwner : Option solana_pubkey.Pubkey}
    {st st' : LS} {answer} {copies : List (Option account_write.AccountCopyV1)}
    (retained : IndexedInitCopiesProduced accounts copies st.2)
    (position : (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val = copies.length)
    (run : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane payerOwner st =
      .ok (answer, st')) :
    resOk answer → ∀ reply, answer = .Ok reply → IndexedInitCopiesProduced accounts (copies ++ [reply.2]) st'.2 :=
  lane_indexed_producer_step retained position
    (pair_forest_create_initialize_lane_if_needed_v1_pres (logPrefixPres solana _) (List.prefix_refl _) run)
    (lane_spl_indexed_producer clone run)

theorem produced_indexed_init_copy_none (accounts : Slice solana_account_info.AccountInfo)
    (log : List (CallRecord RS)) : IndexedInitCopiesProduced accounts [none] log := by
  apply IndexedInitCopiesProduced.push (0#usize) rfl (produced_indexed_init_copies_nil accounts log) (List.prefix_refl _)
  intro _ impossible
  cases impossible

end AspisE2E.PortH.L5
