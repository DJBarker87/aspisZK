import E2EHarvestPlanSlot
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

open AspisE2E.LeafTreeCore AspisRefine.Pool.Combined30 AspisRefine.State.MarkerFold33 AspisE2E.PortH
theorem stage_of_dispatch {sp : TerminalSpec} {R : Type}
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : dispatchTraceS sp pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok (.Ok answer, out)) :
    ∃ plan, pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot = .ok (.Ok plan) ∧
      verifierStageS sp plan proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint () initial = .ok ((.Ok answer, ()), out) := by
  unfold dispatchTraceS at h
  obtain ⟨r, hr, h⟩ := trace_lift_inv _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := trace_lift_inv _ _ _ _ h
  cases cf with
  | Break res =>
    dsimp only at h
    obtain ⟨a, ha, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hae : a = .Ok answer := (Prod.mk.inj (Result.ok_injective he)).1
    subst hae
    exact False.elim (from_residual_not_ok _ _ _ ha)
  | Continue val =>
    have hplan := try_branch_continue_inv r val hcf
    rw [hplan] at hr
    dsimp only at h
    obtain ⟨⟨r1, u⟩, l', hst, h2⟩ := trace_bind_inv _ _ _ _ h
    dsimp only at h2
    obtain ⟨hr1, hlog⟩ := trace_pure_ok_inv _ _ _ _ h2
    subst hr1; subst hlog
    exact ⟨val, hr, hst⟩

theorem dispatch_of_host {sp : TerminalSpec} {R : Type}
    (self : pair_forest.SolanaPairForestTerminalHostV1)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : hostVerifyS sp self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok ((.Ok answer, hostOut), out)) :
    dispatchTraceS sp pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok (.Ok answer, out) := by
  unfold hostVerifyS at h
  obtain ⟨r, l', hd, h⟩ := trace_bind_inv _ _ _ _ h
  obtain ⟨hr, hlog⟩ := trace_pure_ok_inv _ _ _ _ h
  have hra : r = .Ok answer := (Prod.mk.inj hr).1
  subst hra; subst hlog
  exact hd

theorem host_slot_unique {sp : TerminalSpec} {R : Type}
    (self : pair_forest.SolanaPairForestTerminalHostV1)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (other : U64) (otherAnswer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (otherOut : List (Entry R))
    (ha : hostVerifyS sp self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok ((.Ok answer, hostOut), out))
    (hb : hostVerifyS sp self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request other initial = .ok ((.Ok otherAnswer, hostOut), otherOut)) :
    answer = otherAnswer ∧ out = otherOut := by
  have a := dispatch_of_host (h := ha)
  have b := dispatch_of_host (h := hb)
  obtain ⟨x,hx,ax⟩ := stage_of_dispatch (h := a)
  obtain ⟨y,hy,ay⟩ := stage_of_dispatch (h := b)
  have same := plan_slot_unique (hp := hx) (hq := hy)
  subst y
  obtain ⟨e,f⟩ := Prod.mk.inj (Result.ok_injective (ax.symm.trans ay))
  exact ⟨core.result.Result.Ok.inj (Prod.mk.inj e).1, f⟩

#print axioms host_slot_unique
end AspisE2E.PortH.RuntimeNP
