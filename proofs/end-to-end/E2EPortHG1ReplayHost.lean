import E2EPortHG1ReplayStage

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS

set_option autoImplicit false
noncomputable section

private theorem replay_plain {R α β : Type} {m : Result α} {f g : α → Trace R β}
    {initial out : List (Entry R)} {z : β}
    (tail : ∀ x, f x initial = .ok (z, out) → g x initial = .ok (z, out)) :
    (plain m >>= f) initial = .ok (z, out) → (plain m >>= g) initial = .ok (z, out) := by
  dsimp only [StateT.instMonad, Bind.bind, plain]
  intro h
  obtain ⟨⟨x, l⟩, hp, ht⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, ha, he⟩ := bind_ok_inv _ _ _ hp
  cases Result.ok_injective he
  simp only [StateT.bind, hp, bind_tc_eq, bind_ok]
  exact tail _ ht

private theorem replay_suffix {R α β : Type} {m n : Trace R α} {f : α → Trace R β}
    {initial out : List (Entry R)} {z : β}
    (head : ∀ x, m initial = .ok (x, out) → n initial = .ok (x, out))
    (quiet : ∀ x l, f x l = .ok (z, out) → l = out) :
    (m >>= f) initial = .ok (z, out) → (n >>= f) initial = .ok (z, out) := by
  dsimp only [StateT.instMonad, Bind.bind]
  intro h
  obtain ⟨⟨x, l⟩, hm, ht⟩ := bind_ok_inv _ _ _ h
  rw [quiet x l ht] at hm ht
  simp only [StateT.bind, head x hm, bind_tc_eq, bind_ok]
  exact ht

private theorem plain_log {R α : Type} {m : Result α}
    {l out : List (Entry R)} {z : α} (h : plain m l = .ok (z, out)) : l = out := by
  unfold plain at h
  obtain ⟨_, _, he⟩ := bind_ok_inv _ _ _ h
  exact congrArg Prod.snd (Result.ok_injective he)

variable {R : Type} (a b : TerminalSpec)
    (pool : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo)
    (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (initial out : List (Entry R))

/-- A planning error returns unchanged. On a successful plan, replay the
single logged verifier invocation and retain its exact program result. -/
theorem dispatchTraceS_replay
    (result : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (agree : StageAgreement a b initial out) :
    dispatchTraceS a pool master checkpoint lane policy registry program proof checkpoints request slot
      initial = .ok (result, out) →
    dispatchTraceS b pool master checkpoint lane policy registry program proof checkpoints request slot
      initial = .ok (result, out) := by
  unfold dispatchTraceS
  apply replay_plain
  intro r
  apply replay_plain
  intro cf
  cases cf with
  | Break _ => exact fun h => h
  | Continue plan =>
    apply replay_suffix
    · rintro ⟨answer, ⟨⟩⟩
      exact verifierStageS_replay a b plan proof master checkpoint lane registry program checkpoints
        initial out answer agree
    · rintro ⟨answer, ⟨⟩⟩ l h
      exact plain_log h

/-- Keep the returned host state alongside the program result and log. -/
theorem hostVerifyS_replay (self after : Unit)
    (result : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (agree : StageAgreement a b initial out) :
    hostVerifyS a self pool master checkpoint lane policy registry program proof checkpoints request slot
      initial = .ok ((result, after), out) →
    hostVerifyS b self pool master checkpoint lane policy registry program proof checkpoints request slot
      initial = .ok ((result, after), out) := by
  unfold hostVerifyS
  apply replay_suffix
  · intro answer
    exact dispatchTraceS_replay a b pool master checkpoint lane policy registry program proof checkpoints
      request slot initial out answer agree
  · intro answer l h
    exact plain_log h

private theorem plain_bind_log {α β : Type} {l : List (Entry R)} {z : β}
    {m : Result α} {f : α → Trace R β}
    (keep : ∀ x, f x l = .ok (z, out) → l = out)
    (h : (plain m >>= f) l = .ok (z, out)) : l = out := by
  dsimp only [StateT.instMonad, Bind.bind] at h
  obtain ⟨⟨x, l'⟩, hp, ht⟩ := bind_ok_inv _ _ _ h
  rw [← plain_log hp] at ht
  exact keep x ht

/-- Replay both checkpoint layouts. The checks after the host call preserve
the log even when the authenticated result is rejected. -/
theorem verifyTraceS_replay
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (self after : Unit)
    (result : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (agree : StageAgreement a b initial out) :
    verifyTraceS a pool accounts inputs layout slot self initial = .ok ((result, after), out) →
    verifyTraceS b pool accounts inputs layout slot self initial = .ok ((result, after), out) := by
  unfold verifyTraceS
  iterate 7 (apply replay_plain; intro x)
  cases layout.verifier_checkpoint_index
  all_goals
    repeat (apply replay_plain; intro x)
    apply replay_suffix
    · rintro ⟨answer, st⟩
      exact hostVerifyS_replay a b _ _ _ _ _ _ _ _ _ _ _ initial out self st answer agree
    · rintro ⟨answer, st⟩ l
      dsimp only
      repeat' first
        | (apply plain_bind_log; intro y)
        | casesm core.ops.control_flow.ControlFlow _ _
        | apply plain_log

#print axioms verifyTraceS_replay
#print axioms dispatchTraceS_replay
#print axioms hostVerifyS_replay
end
end AspisE2E.PortH.G1
