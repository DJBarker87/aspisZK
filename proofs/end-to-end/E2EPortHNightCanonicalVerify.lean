import E2EPortHNightCanonicalDispatch
import E2EPortHNightSharedPrepareVerify

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

private theorem cut_plain {R A B : Type} (x : Result A)
    {k : A → VerifierHost → AspisRefine.Pool.Combined30.Trace R B} (log : List (Entry R))
    (tail : ∀ a, HasVerifierCut (fun host => k a host log)) :
    HasVerifierCut (fun host =>
      ((plain x : AspisRefine.Pool.Combined30.Trace R A) >>= fun a => k a host) log) := by
  simpa only [Bind.bind, StateT.bind, plain, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok]
    using cut_before x tail

private theorem verifierStage_cut {R : Type} (sp : TerminalSpec)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v : Unit) (log : List (Entry R)) :
    HasVerifierCut (fun host =>
      verifierStageS { sp with vr := host } plan proof master checkpoint lane registry program
        checkpoints v log) := by
  unfold verifierStageS collect
  exact cut_after _ (verifier_dispatch_cut plan proof master checkpoint lane
    registry program checkpoints (v, []))

private theorem dispatchTrace_cut {R : Type} (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey) (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo) (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (log : List (Entry R)) :
    HasVerifierCut (fun host =>
      dispatchTraceS { sp with vr := host } pool master checkpoint lane policy registry program
        proof checkpoints request slot log) := by
  unfold dispatchTraceS
  apply cut_plain
  intro r
  apply cut_plain
  intro cf
  cases cf with
  | Continue plan =>
    simp only [Bind.bind, StateT.bind]
    apply cut_after
    apply verifierStage_cut
  | Break _ => apply cut_const

private theorem hostVerify_cut {R : Type} (sp : TerminalSpec)
    (v : Unit) (pool : solana_pubkey.Pubkey) (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo) (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (log : List (Entry R)) :
    HasVerifierCut (fun host =>
      hostVerifyS { sp with vr := host } v pool master checkpoint lane policy registry program
        proof checkpoints request slot log) := by
  unfold hostVerifyS
  simp only [Bind.bind, StateT.bind]
  exact cut_after _ (dispatchTrace_cut sp _ _ _ _ _ _ _ _ _ _ _ _)

/-- Fix the cut in the native verification trace before choosing the verifier
host. This includes both checkpoint layouts and post-CPI validation errors. -/
theorem verifyTrace32_cut {R : Type} (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (v : Unit) (log : List (Entry32 R)) :
    HasVerifierCut (fun host =>
      verifyTrace32S { sp with vr := host } pool accounts inputs layout slot v log) := by
  unfold verifyTrace32S liftTrace30
  apply cut_after
  unfold verifyTraceS
  iterate 7 (apply cut_plain; intro value)
  cases layout.verifier_checkpoint_index
  all_goals
    repeat (apply cut_plain; intro value)
    simp only [Bind.bind, StateT.bind]
    apply cut_after
    apply hostVerify_cut

#print axioms verifyTrace32_cut

end AspisE2E.PortH.Night.Sha
