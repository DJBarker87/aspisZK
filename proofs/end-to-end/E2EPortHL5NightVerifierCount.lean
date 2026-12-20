import E2EPortH1Chain
import AspisCombinedOrder30

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisE2E.PortH

private theorem logged_invocation_shape {V : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (v after : V) (initial out : List (VerifierRecord V))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (result : ReturnData × (V × List (VerifierRecord V)))
    (h : (loggedVerifier inst).invoke_for_return_data_v1 (v, initial) ix infos = .ok result)
    (state : result.2 = (after, out)) :
    ∃ ix infos ret, inst.invoke_for_return_data_v1 v ix infos = .ok (ret, after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos ret] := by
  unfold loggedVerifier at h
  obtain ⟨⟨ret, next⟩, called, h⟩ := bind_ok_inv _ _ _ h
  have eq := Result.ok_injective h
  subst result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj state
  exact ⟨ix, infos, ret, called, rfl⟩

/-- Every returned result of the translated verifier dispatch carries either
the incoming log or that log followed by its one verifier invocation. A
returned ProgramError can occur even after the invocation is logged. -/
theorem verifier_dispatch_log {V : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v, initial) =
      .ok (answer, (after, out))) :
    out = initial ∨ ∃ ix infos ret,
      inst.invoke_for_return_data_v1 v ix infos = .ok (ret, after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos ret] := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  accepted_steps h
  all_goals first
  | exact Or.inl (congrArg (fun p => p.2.2) (Result.ok_injective h)).symm
  | have state := congrArg Prod.snd (Result.ok_injective h)
    exact Or.inr (logged_invocation_shape inst v after initial out _ _ _ (by assumption) state)

#print axioms verifier_dispatch_log

end AspisE2E.PortH.L5.Night
