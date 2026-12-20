import E2EPortHM1Trace
import E2EPortH2Tree

/-!
# E2EPortHM2PrefixS: the oracle-host verifier stages only append to the log

`verifierStageS`, `dispatchTraceS`, `hostVerifyS`, `verifyTraceS` (`L0 <+: init -> ... -> L0 <+: out`), the `TerminalSpec`
versions of the lemmas of `E2EPortHM2Prefix`.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Logged28 AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisRefine.Pool.Combined30 AspisRefine.State.Log5

theorem write_prefixS {R : Type} {account : solana_account_info.AccountInfo} {start stop : Usize}
    {bytes : Slice U8} {L0 init out : List (Entry R)}
    {ans : core.result.Result Unit solana_program_error.ProgramError}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.write account start stop bytes init = .ok (ans, out)) :
    L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨a, _, heq⟩ := bindInv h
  have h2 := Result.ok_injective heq
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact hQ.trans (List.prefix_append _ _)

theorem collectVer_prefixS {X : Type}
    {f : Result (core.result.Result X solana_program_error.ProgramError × (Unit × List (VerifierRecord Unit)))}
    {R : Type} {L0 init out : List (Entry R)} {res : core.result.Result X solana_program_error.ProgramError × Unit}
    (hQ : L0 <+: init) (h : collect f Entry.verifier init = .ok (res, out)) : L0 <+: out := by
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, hfe, h⟩ := bindInv h
  dsimp only [Aeneas.Std.uncurry] at h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact hQ.trans (List.prefix_append _ _)

theorem collectPool_prefixS {X : Type} {R : Type}
    {f : Result (core.result.Result X solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {L0 init out : List (Entry R)} {res : core.result.Result X solana_program_error.ProgramError × R}
    (hQ : L0 <+: init) (h : collect f Entry.pool init = .ok (res, out)) : L0 <+: out := by
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, hfe, h⟩ := bindInv h
  dsimp only [Aeneas.Std.uncurry] at h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact hQ.trans (List.prefix_append _ _)

syntax "tcallS" : tactic
syntax "tleafS" : tactic

set_option hygiene false in
macro_rules | `(tactic| tleafS) => `(tactic| (obtain ⟨hmm, rfl⟩ := plainInv h; exact hQ))
set_option hygiene false in
macro_rules | `(tactic| tcallS) => `(tactic| (have hQ := write_prefixS hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafS) => `(tactic| exact write_prefixS hQ h)

set_option hygiene false in
macro "tstepS" : tactic => `(tactic|
  first
  | (dsimp only [Aeneas.Std.uncurry] at h)
  | tleafS
  | (replace h := bindT h
     obtain ⟨_a, _s, hm, h⟩ := h
     try tcallS
     try (obtain ⟨hmm, rfl⟩ := plainInv hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (rcases branchInv _ _ hmm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 2000000 in
theorem verifierStageS_prefixS {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.solana_account_info.AccountInfo} {x6 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x9 : Unit} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.PortS.verifierStageS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.PortS.verifierStageS at h
  exact collectVer_prefixS hQ h

set_option hygiene false in
macro_rules | `(tactic| tcallS) => `(tactic| (have hQ := verifierStageS_prefixS hQ hm))

set_option maxHeartbeats 2000000 in
theorem dispatchTraceS_prefixS {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : solana_pubkey.Pubkey} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x6 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : AspisX2.solana_account_info.AccountInfo} {x9 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x10 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x11 : Aeneas.Std.U64} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.PortS.dispatchTraceS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.PortS.dispatchTraceS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepS

set_option hygiene false in
macro_rules | `(tactic| tcallS) => `(tactic| (have hQ := dispatchTraceS_prefixS hQ hm))

set_option maxHeartbeats 2000000 in
theorem hostVerifyS_prefixS {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : AspisX2.pair_forest.SolanaPairForestTerminalHostV1} {x2 : solana_pubkey.Pubkey} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.solana_account_info.AccountInfo} {x6 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x7 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x8 : AspisX2.solana_account_info.AccountInfo} {x9 : AspisX2.solana_account_info.AccountInfo} {x10 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x11 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x12 : Aeneas.Std.U64} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × AspisX2.pair_forest.SolanaPairForestTerminalHostV1}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.PortS.hostVerifyS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.PortS.hostVerifyS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepS

set_option hygiene false in
macro_rules | `(tactic| tcallS) => `(tactic| (have hQ := hostVerifyS_prefixS hQ hm))

set_option maxHeartbeats 2000000 in
theorem verifyTraceS_prefixS {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.TerminalInputsV1} {x4 : AspisX2.pair_forest.PairForestSpendLayoutV1} {x5 : Aeneas.Std.U64} {x6 : Unit} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest.TerminalVerifiedV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.PortS.verifyTraceS x0 x1 x2 x3 x4 x5 x6 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.PortS.verifyTraceS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepS

set_option hygiene false in
macro_rules | `(tactic| tcallS) => `(tactic| (have hQ := verifyTraceS_prefixS hQ hm))

end AspisE2E.PortH.M2
