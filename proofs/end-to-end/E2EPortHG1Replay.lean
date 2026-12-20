import AspisCombinedOrder30

/-! Replay a translated verifier dispatch on its observed CPI answer.
The runtime may disagree on every other input. -/
namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30

set_option autoImplicit false
noncomputable section

private def Replay {α : Type} (z : α) (x y : Result α) : Prop :=
  x = .ok z → y = .ok z

private theorem replay_refl {α : Type} {z : α} {x : Result α} : Replay z x x := fun h => h

private theorem replay_bind {α β : Type} {z : β} {m : Result α} {f g : α → Result β}
    (tail : ∀ a, Replay z (f a) (g a)) :
    Replay z (m >>= f) (m >>= g) := by
  intro h
  obtain ⟨a, ha, ht⟩ := bind_ok_inv _ _ _ h
  rw [ha, bind_tc_eq, bind_ok]
  exact tail a ht

private theorem replay_call {V α : Type}
    {a b : pair_forest_dispatch.PairForestVerifierRuntimeV1 V}
    {v after : V} {initial out : List (VerifierRecord V)}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {k : ReturnData × (V × List (VerifierRecord V)) → Result (α × (V × List (VerifierRecord V)))}
    {z : α}
    (agree : ∀ i xs ans, out = initial ++ [.invoke_for_return_data v after i xs ans] →
      a.invoke_for_return_data_v1 v i xs = .ok (ans, after) →
      b.invoke_for_return_data_v1 v i xs = .ok (ans, after))
    (keep : ∀ r st, k (r, st) = .ok (z, (after, out)) → st = (after, out)) :
    Replay (z, (after, out))
      ((loggedVerifier a).invoke_for_return_data_v1 (v, initial) ix infos >>= k)
      ((loggedVerifier b).invoke_for_return_data_v1 (v, initial) ix infos >>= k) := by
  intro h
  obtain ⟨⟨r, st⟩, hc, ht⟩ := bind_ok_inv _ _ _ h
  rw [keep r st ht] at hc ht
  dsimp only [loggedVerifier] at hc ⊢
  obtain ⟨⟨ans, next⟩, ha, he⟩ := bind_ok_inv _ _ _ hc
  dsimp only [Aeneas.Std.uncurry] at he
  cases Result.ok_injective he
  simp only [agree ix infos r rfl ha, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]
  exact ht

/-- The only required response is the new record following the initial log.
Both successful and rejected program results are preserved when the outer
Aeneas computation returns. Calls that stop before the CPI need no agreement. -/
theorem verifier_dispatch_replay {V : Type}
    (a b : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (result : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (agree : ∀ ix infos ans, out = initial ++ [.invoke_for_return_data v after ix infos ans] →
      a.invoke_for_return_data_v1 v ix infos = .ok (ans, after) →
      b.invoke_for_return_data_v1 v ix infos = .ok (ans, after)) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier a)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (result, (after, out)) →
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier b)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (result, (after, out)) := by
  change Replay (result, (after, out))
    (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier a)
      plan proof master checkpoint lane registry program checkpoints (v, initial))
    (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier b)
      plan proof master checkpoint lane registry program checkpoints (v, initial))
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  repeat' first
    | (apply replay_bind; intro value; try casesm* _ × _)
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
    | split
    | apply replay_refl
  apply replay_call agree
  intro r st h
  dsimp only [Aeneas.Std.uncurry] at h
  accepted_steps h
  all_goals exact congrArg Prod.snd (Result.ok_injective h)

#print axioms verifier_dispatch_replay
end
end AspisE2E.PortH.G1
