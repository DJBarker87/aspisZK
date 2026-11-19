import AspisWithdrawComputationCorrection18
import AspisDepositObsConsistent14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix15


open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14

/-- A finite read table, deliberately independent of any SDK-success Obs.
It covers every role and permits repeated indices with identical results. -/
def Cells18 (a : Fin 17 → solana_account_info.AccountInfo) (images : Fin 17 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at18 (a : Fin 17 → solana_account_info.AccountInfo) (images : Fin 17 → Slice U8)
    (distinct : Function.Injective (fun i => (a i).data)) (i : Fin 17) :
    Cells18 a images (a i).data = images i := by
  unfold Cells18
  split
  next h => rw [distinct (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem finite_read_tables18 (a : Fin 17 → solana_account_info.AccountInfo)
    (images : Fin 17 → Slice U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (sites : List (Fin 17))
    (keys : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    Functional13 (Assignments14 sites a (fun i => Result.ok
      ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
    Functional13 (Assignments14 sites g (fun i => Result.ok (images i))) ∧
    Functional13 (Assignments14 sites (fun i => (a i).data) images) ∧
    Functional13 (Assignments14 sites a (fun i => Result.ok (a i,back i))) ∧
    (∀ i, Cells18 a images (a i).data = images i) := by
  have infos : Function.Injective a := fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,assignments_functional14 _ _ _ infos,
    cells_at18 a images handles⟩

/-- Positive load necessarily reaches the retained-checkpoint SDK boundary.
This does not assume that boundary succeeds in a constructed execution. -/
theorem withdraw_load_requires_checkpoint18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    ∃ c : Checkpoint18, CheckpointBoundary18 pool a c := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [at0,at1,bind_ok] at success
  accepted_steps success
  all_goals exact ⟨_,by assumption⟩

theorem checkpoint_requires_read18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (c : Checkpoint18)
    (success : CheckpointBoundary18 pool a c) :
    ∃ (g : Guard14) (r : Release14) (bytes : Slice U8),
      solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok g,r) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok bytes ∧
      ∃ decoded : Checkpoint18,
        aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 bytes = .ok (.Ok decoded) := by
  unfold CheckpointBoundary18 pair_forest.decode_terminal_checkpoint_box_v1 at success
  have inner : ∃ value, pair_forest.decode_retained_pair_forest_checkpoint_account_v1 pool (a 0).key (a 1) =
      .ok (.Ok value) := by
    accepted_steps success
    all_goals exact ⟨_,by assumption⟩
  obtain ⟨value,observed⟩ := inner
  unfold pair_forest.decode_retained_pair_forest_checkpoint_account_v1 at observed
  accepted_steps observed
  all_goals
    refine ⟨_,_,_,by assumption,by assumption,_,?_⟩
    apply mapped_source_ok10 <;> assumption

/-- Sufficient stage list for the exact missing handler-success equation.
These are local precursor hypotheses, not an adopted contract or satisfier. -/
theorem handler_from_stages18
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (load : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs))
    (prepare : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,some plan,none),runtime))
    (verify : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,()))
    (settle : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified
      marker.encoded_marker none = .ok (.Ok ()))
    (returned : solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()) :
    pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  simp only [pair_forest.process_pair_forest_terminal_v1,pair_forest.process_pair_forest_terminal_with_host_v1,
    load,prepare,verify,at0,settle,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker,
    writes,lift,bind_ok,uncurry_apply_pair]
  simp only [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1,
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data,
    returned,bind_ok]


#print axioms cells_at18
#print axioms finite_read_tables18
#print axioms withdraw_load_requires_checkpoint18
#print axioms checkpoint_requires_read18
#print axioms handler_from_stages18
end AspisRefine.BorrowFix18
end
