import AspisWithdrawPrepare24
import AspisDepositVault16
import AspisWithdrawSourceSteps24

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1

theorem verifier_ranges24 (a : Fin 17 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) ⟨7#usize,9#usize⟩ = .ok (Registry18 a) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) ⟨16#usize,17#usize⟩ = .ok (VerifierCheckpoint18 a) := by
  constructor <;> simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Entry18,Registry18,VerifierCheckpoint18,List.slice,Slice.eq_iff]

theorem host_dispatch24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (success : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 a) (a 9) (a 10)
      (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok auth,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok (.Ok auth,()) := by
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at success
  obtain ⟨result,dispatched,done⟩ := bind_ok_inv _ _ _ success
  have resultEq := congrArg Prod.fst (Result.ok_injective done)
  dsimp only at resultEq
  rw [resultEq] at dispatched
  unfold pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 at dispatched
  clear success done resultEq
  have success := dispatched
  accepted_steps24 success
  all_goals
    have same := Result.ok_injective success
    try dsimp only at same
    refine ⟨_,by assumption,?_⟩
    have observed : ∃ out,
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime _
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok out ∧ out.1 = .Ok auth :=
      ⟨_,by assumption,same⟩
    obtain ⟨⟨r,hostValue⟩,call,eq⟩ := observed
    cases hostValue
    dsimp only at eq
    rw [eq] at call
    exact call

theorem verify_dispatch24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated,()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at9 : Slice.index_usize (Entry18 a) 9#usize = .ok (a 9) := by simp [Entry18,Slice.index_usize]
  have at10 : Slice.index_usize (Entry18 a) 10#usize = .ok (a 10) := by simp [Entry18,Slice.index_usize]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1 at success
  simp only [Layout18,at0,at1,at2,at9,at10,w7,w16,(verifier_ranges24 a).1,(verifier_ranges24 a).2,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    apply host_dispatch24
    first | assumption | simpa only [Subsingleton.elim (α := Unit) _ ()] using (by assumption)

#print axioms verifier_ranges24
#print axioms host_dispatch24
#print axioms verify_dispatch24
end AspisRefine.BorrowFix24
end
