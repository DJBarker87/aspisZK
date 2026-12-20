import E2EPortHM2CkptB

/-!
# E2EPortHM2Prefix: the stage logs of the translated terminal handler are prefixes of its log

The row `ZeroAssignCpiLog` is stated on the whole log of a root's run.  The terminal handler of the checkpoint history
proof works with the stage logs `l1 ⊆ l2 ⊆ l3 ⊆ l4 ⊆ log`; this module proves the prefix facts needed to restrict the
row to a stage: `rootWrites`, `terminalWrites`, `verifierStage`, `dispatchTrace`, `hostVerify` and `verifyTrace`
only append to the log (`L0 <+: init → L0 <+: out`).  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Logged28 AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisRefine.Pool.Combined30 AspisRefine.State.Log5

theorem write_prefix {R : Type} {account : solana_account_info.AccountInfo} {start stop : Usize}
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

theorem collectVer_prefix {X : Type}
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

theorem collectPool_prefix {X : Type} {R : Type}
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

syntax "tcallP" : tactic
syntax "tleafP" : tactic

set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| (obtain ⟨hmm, rfl⟩ := plainInv h; exact hQ))
set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := write_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact write_prefix hQ h)

set_option hygiene false in
macro "tstepP" : tactic => `(tactic|
  first
  | tleafP
  | (replace h := bindT h
     obtain ⟨_a, _s, hm, h⟩ := h
     try tcallP
     try (obtain ⟨hmm, rfl⟩ := plainInv hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (rcases branchInv _ _ hmm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars))
  | (split at h; subst_vars)
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 2000000 in
theorem rootWrites_prefix {R : Type} {x0 : AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.pair_forest.RootPageWriteV1} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.rootWrites x0 x1 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.rootWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepP

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := rootWrites_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact rootWrites_prefix hQ h)

set_option maxHeartbeats 2000000 in
theorem terminalWrites_prefix {R : Type} {x0 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.pair_forest.PairForestSpendLayoutV1} {x2 : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1} {x3 : AspisX2.pair_forest.TerminalVerifiedV1} {x4 : Aeneas.Std.Array Aeneas.Std.U8 208#usize} {x5 : Option Aeneas.Std.Usize} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.terminalWrites x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.terminalWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepP

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := terminalWrites_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact terminalWrites_prefix hQ h)

set_option maxHeartbeats 2000000 in
theorem verifierStage_prefix {R : Type} {x0 : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1} {x1 : AspisX2.solana_account_info.AccountInfo} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x6 : AspisX2.solana_account_info.AccountInfo} {x7 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x8 : Unit} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.verifierStage x0 x1 x2 x3 x4 x5 x6 x7 x8 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.verifierStage at h
  exact collectVer_prefix hQ h

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := verifierStage_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact verifierStage_prefix hQ h)

set_option maxHeartbeats 2000000 in
theorem dispatchTrace_prefix {R : Type} {x0 : solana_pubkey.Pubkey} {x1 : AspisX2.solana_account_info.AccountInfo} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x5 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x6 : AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x9 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x10 : Aeneas.Std.U64} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.dispatchTrace x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.dispatchTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepP

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := dispatchTrace_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact dispatchTrace_prefix hQ h)

set_option maxHeartbeats 2000000 in
theorem hostVerify_prefix {R : Type} {x0 : AspisX2.pair_forest.SolanaPairForestTerminalHostV1} {x1 : solana_pubkey.Pubkey} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x6 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : AspisX2.solana_account_info.AccountInfo} {x9 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x10 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x11 : Aeneas.Std.U64} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × AspisX2.pair_forest.SolanaPairForestTerminalHostV1}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.hostVerify x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.hostVerify at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepP

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := hostVerify_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact hostVerify_prefix hQ h)

set_option maxHeartbeats 2000000 in
theorem verifyTrace_prefix {R : Type} {x0 : solana_pubkey.Pubkey} {x1 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x2 : AspisX2.pair_forest.TerminalInputsV1} {x3 : AspisX2.pair_forest.PairForestSpendLayoutV1} {x4 : Aeneas.Std.U64} {x5 : Unit} {L0 init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest.TerminalVerifiedV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : L0 <+: init) (h : AspisRefine.Pool.Combined30.verifyTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : L0 <+: out := by
  unfold AspisRefine.Pool.Combined30.verifyTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstepP

set_option hygiene false in
macro_rules | `(tactic| tcallP) => `(tactic| (have hQ := verifyTrace_prefix hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleafP) => `(tactic| exact verifyTrace_prefix hQ h)

end AspisE2E.PortH.M2
