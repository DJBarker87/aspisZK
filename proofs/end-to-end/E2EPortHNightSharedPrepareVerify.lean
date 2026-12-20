import E2EPortHNightSharedVerification

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

private theorem hasReads_plain {R A B : Type} {n : Nat} (x : Result A)
    {k : A → Oracle → AspisRefine.Pool.Combined30.Trace R B} (log : List (Entry R))
    (tail : ∀ a, HasReads n (fun H => k a H log)) :
    HasReads n (fun H => ((plain x : AspisRefine.Pool.Combined30.Trace R A) >>= fun a => k a H) log) := by
  simpa only [Bind.bind, StateT.bind, plain, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok]
    using hasReads_before x tail

private theorem verifierStage_reads {R : Type} (dc : DataCells) (lc : LamportCells)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (host : Unit) (log : List (Entry R)) :
    HasReads 1585 (fun H =>
      verifierStageS (oracleSpec dc lc H) plan proof master checkpoint lane registry program checkpoints host log) := by
  unfold verifierStageS collect
  exact hasReads_after _ (verifier_dispatch_program dc lc plan proof master checkpoint lane
    registry program checkpoints (host, []))

private theorem dispatchTrace_reads {R : Type} (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo) (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (log : List (Entry R)) :
    HasReads 1585 (fun H =>
      dispatchTraceS (oracleSpec dc lc H) pool master checkpoint lane policy registry program proof
        checkpoints request slot log) := by
  unfold dispatchTraceS
  apply hasReads_plain
  intro r
  apply hasReads_plain
  intro cf
  cases cf with
  | Continue plan =>
    simp only [Bind.bind, StateT.bind]
    apply hasReads_after
    apply verifierStage_reads
  | Break _ => apply hasReads_const

private theorem hostVerify_reads {R : Type} (dc : DataCells) (lc : LamportCells)
    (host : Unit) (pool : solana_pubkey.Pubkey) (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo) (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (log : List (Entry R)) :
    HasReads 1585 (fun H =>
      hostVerifyS (oracleSpec dc lc H) host pool master checkpoint lane policy registry program proof
        checkpoints request slot log) := by
  unfold hostVerifyS
  simp only [Bind.bind, StateT.bind]
  exact hasReads_after _ (dispatchTrace_reads dc lc _ _ _ _ _ _ _ _ _ _ _ _)

theorem verifyTrace32_program {R : Type} (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host : Unit) (log : List (Entry32 R)) :
    HasReads 1585 (fun H =>
      verifyTrace32S (oracleSpec dc lc H) pool accounts inputs layout slot host log) := by
  unfold verifyTrace32S liftTrace30
  apply hasReads_after
  unfold verifyTraceS
  iterate 7 (apply hasReads_plain; intro value)
  cases layout.verifier_checkpoint_index
  all_goals
    repeat (apply hasReads_plain; intro value)
    simp only [Bind.bind, StateT.bind]
    apply hasReads_after
    apply hostVerify_reads

#print axioms verifyTrace32_program

end AspisE2E.PortH.Night.Sha
