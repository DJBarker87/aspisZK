import AspisStateSystemSigner9

/-! Status: target not yet established. The pair-forest marker is seeded from
its master PDA; it is not constructed with find_program_address. No curve or
no-private-key assertion is added. EntryOwner8 and RuntimeAtomic6 are named
UNADOPTED hypotheses and unused here. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

theorem seeded_call_success9 (program master : solana_pubkey.Pubkey) (text : Str)
    (raw : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError)
    (mapped : core.result.Result solana_pubkey.Pubkey error.PoolV1ProgramError)
    (address : solana_pubkey.Pubkey)
    (call : solana_pubkey.Pubkey.create_with_seed master text program = .ok raw)
    (map : core.result.Result.map_err
      nullifier.pool_v1_pair_forest_nullifier_marker_address.closure_1.Insts.CoreOpsFunctionFnOnceTuplePubkeyErrorPoolV1ProgramError
      raw () = .ok mapped)
    (branch : core.result.Result.Insts.CoreOpsTry.branch mapped = .ok (core.ops.control_flow.ControlFlow.Continue address)) :
    solana_pubkey.Pubkey.create_with_seed master text program = .ok (.Ok address) := by
  cases raw with
  | Ok a =>
    simp only [core.result.Result.map_err] at map
    have he := Result.ok_injective map
    cases he
    have same : a = address := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using branch
    simpa only [same] using call
  | Err e =>
    unfold core.result.Result.map_err at map
    obtain ⟨err,he,map⟩ := bind_ok_inv _ _ _ map
    have he := Result.ok_injective map
    cases he
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch

/-- Exact emitted address provenance. The signing base is `master`; the marker
address is the result of create_with_seed, whose API performs no PDA curve test. -/
theorem marker_address_is_seeded9
    (program master : solana_pubkey.Pubkey) (encoding seed : Array U8 32#usize)
    (address : solana_pubkey.Pubkey)
    (h : nullifier.pool_v1_pair_forest_nullifier_marker_address program master encoding =
      .ok (.Ok (address,seed))) :
    ∃ text, solana_pubkey.Pubkey.create_with_seed master text program = .ok (.Ok address) := by
  unfold nullifier.pool_v1_pair_forest_nullifier_marker_address at h
  unfold core.result.Result.map_err at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact ⟨_,seeded_call_success9 program master _ _ _ address (by assumption) (by assumption) (by assumption)⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @marker_address_is_seeded9
#print axioms marker_address_is_seeded9
end AspisRefine.State.Fold9
end
