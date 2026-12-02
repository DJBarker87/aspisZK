import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Exact additional row instance reached by the next-lane continuation.
Candidate C remains separate from the adopted rows and from Closed. -/
def CandidateCAt21 (result : TerminalResult18) : Prop :=
  core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
    (some 2#u64) (some result.verified_afterstate.next_pair_index) = .ok true

/-- Success of the actual next-lane helper forces the displayed primitive
Option comparison. No success is inferred from an opaque declaration. -/
theorem next_requires_candidate21 (lane next : Lane12) (result : TerminalResult18)
    (index : lane.tree.next_leaf_index = 1#u64)
    (success : pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next)) :
    CandidateCAt21 result := by
  have add : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  unfold pair_forest.next_pair_forest_lane_v1 at success
  simp only [index,add,lift,bind_ok,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.Option.Insts.CoreCmpPartialEqOption] at success
  unfold CandidateCAt21
  obtain ⟨x,hx,h1⟩ := bind_ok_inv _ _ _ success
  obtain ⟨b,hb,hxb⟩ := bind_ok_inv _ _ _ hx
  have hxv := Result.ok_injective hxb
  by_cases hxt : x = true
  · rw [if_pos hxt] at h1
    obtain ⟨pe,_,h2⟩ := bind_ok_inv _ _ _ h1
    have := Result.ok_injective h2
    cases this
  · cases b with
    | true => exact hb
    | false => exact absurd (hxv.symm.trans (by simp)) hxt

/-- The adopted-row inventory cannot silently supply C: applying the
separately proposed row gives its exact occurrence, conditional on the
plain expected next index. This theorem does not assert adoption. -/
theorem candidate_instance21 (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (result : TerminalResult18) (index : result.verified_afterstate.next_pair_index = 2#u64) :
    CandidateCAt21 result := by
  unfold CandidateCAt21
  rw [index,row]
  rfl

/-- The exact remaining positive continuation, excluded from Closed and Obs.
It names every source member still needed after the common preparation. -/
def VerifierContinuationBoundary21 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64) : Prop :=
  ∃ (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1),
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
      inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () = .ok (.Ok verified,())

#print axioms next_requires_candidate21
#print axioms candidate_instance21
#print axioms VerifierContinuationBoundary21
end AspisRefine.BorrowFix21
end
