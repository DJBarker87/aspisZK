import E2EPortHG1Replay

/-! Replay a translated verifier dispatch on its observed CPI answer.
The runtime may disagree on every other input. -/
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30

set_option autoImplicit false
noncomputable section


def callSites {V : Type} (log : List (VerifierRecord V)) :=
  log.map fun | .invoke_for_return_data _ _ ix infos _ => (ix, infos)

private def MatchBoth {α : Type} (x y : α) (P : Prop) (m n : Result α) : Prop :=
  m = .ok x → n = .ok y → P

private theorem same_result {α : Type} {x y : α} {P : Prop} {m : Result α}
    (eq : x = y → P) : MatchBoth x y P m m :=
  fun a b => eq (Result.ok_injective (a.symm.trans b))

private theorem both_bind {α β : Type} {x y : β} {P : Prop} {m : Result α}
    {f g : α → Result β} (tail : ∀ a, MatchBoth x y P (f a) (g a)) :
    MatchBoth x y P (m >>= f) (m >>= g) := by
  intro l r
  obtain ⟨v,hv,ht⟩ := bind_ok_inv _ _ _ l
  rw [hv, bind_tc_eq, bind_ok] at r
  exact tail v ht r

private theorem both_call {V α : Type}
    {a b : pair_forest_dispatch.PairForestVerifierRuntimeV1 V}
    {v w u : V} {initial xs ys : List (VerifierRecord V)}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {k : ReturnData × (V × List (VerifierRecord V)) → Result (α × (V × List (VerifierRecord V)))}
    {x y : α}
    (keep : ∀ r st z last, k (r, st) = .ok (z, last) → st = last) :
    MatchBoth (x, (w, xs)) (y, (u, ys)) (callSites xs = callSites ys)
      ((loggedVerifier a).invoke_for_return_data_v1 (v, initial) ix infos >>= k)
      ((loggedVerifier b).invoke_for_return_data_v1 (v, initial) ix infos >>= k) := by
  intro l r
  obtain ⟨⟨ra,sa⟩,ha,ta⟩ := bind_ok_inv _ _ _ l
  obtain ⟨⟨rb,sb⟩,hb,tb⟩ := bind_ok_inv _ _ _ r
  rw [keep _ _ _ _ ta] at ha
  rw [keep _ _ _ _ tb] at hb
  dsimp only [loggedVerifier] at ha hb
  obtain ⟨⟨_,_⟩,_,ea⟩ := bind_ok_inv _ _ _ ha
  obtain ⟨⟨_,_⟩,_,eb⟩ := bind_ok_inv _ _ _ hb
  dsimp only [Aeneas.Std.uncurry] at ea eb
  cases Result.ok_injective ea
  cases Result.ok_injective eb
  simp only [callSites, List.map_append, List.map_cons, List.map_nil]

theorem dispatch_call_sites {V : Type}
    (a b : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (result : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (other : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError) (final : V) (ys : List (VerifierRecord V)) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier a)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (result, (after, out)) →
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier b)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (other, (final, ys)) →
    callSites out = callSites ys := by
  change MatchBoth (result, (after, out)) (other, (final, ys)) (callSites out = callSites ys)
    (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier a)
      plan proof master checkpoint lane registry program checkpoints (v, initial))
    (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier b)
      plan proof master checkpoint lane registry program checkpoints (v, initial))
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  repeat' first
    | (with_reducible_and_instances apply both_bind; intro value; try casesm* _ × _)
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
    | (with_reducible_and_instances split)
    | (with_reducible_and_instances apply same_result; intro e; exact congrArg (fun r => callSites r.2.2) e)
  apply both_call
  intro r st z last h
  dsimp only [Aeneas.Std.uncurry] at h
  accepted_steps h
  all_goals exact congrArg Prod.snd (Result.ok_injective h)

#print axioms dispatch_call_sites
end
end AspisE2E.PortH.RuntimeNP
