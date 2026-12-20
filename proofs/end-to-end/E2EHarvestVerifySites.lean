import E2EHarvestHostSites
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
private theorem plain_log {R α : Type} {m : Result α}
    {l out : List (Entry R)} {z : α} (h : plain m l = .ok (z, out)) : l = out := by
  unfold plain at h
  obtain ⟨_, _, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact congrArg Prod.snd (Result.ok_injective he)

private theorem plain_bind_log {R α β : Type} {out : List (Entry R)} {l : List (Entry R)} {z : β}
    {m : Result α} {f : α → Trace R β}
    (keep : ∀ x, f x l = .ok (z, out) → l = out)
    (h : (plain m >>= f) l = .ok (z, out)) : l = out := by
  dsimp only [StateT.instMonad, Bind.bind] at h
  obtain ⟨⟨x, l'⟩, hp, ht⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rw [← plain_log hp] at ht
  exact keep x ht

set_option maxHeartbeats 1200000 in
theorem verify_slot_sites {sp dest : TerminalSpec} {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (other : U64) (otherVerified : pair_forest.TerminalVerifiedV1) (otherOut : List (Entry R))
    (a : verifyTraceS sp pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2))
    (b : verifyTraceS dest pool accounts inputs layout other () l1 = .ok ((.Ok otherVerified, host1), otherOut)) :
    traceSites l2 = traceSites otherOut := by
  unfold verifyTraceS at a b
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
  obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
  cases Result.ok_injective (hx.symm.trans hy)
  cases hi : layout.verifier_checkpoint_index with
  | none =>
    rw [hi] at a b
    dsimp only at a b
    obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
    obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
    cases Result.ok_injective (hx.symm.trans hy)
    obtain ⟨⟨ra, ua⟩, la, hosta, a⟩ := trace_bind_inv _ _ _ _ a
    cases ua
    obtain ⟨cfa, brancha, a⟩ := trace_lift_inv _ _ _ _ a
    cases cfa
    case Break res =>
      obtain ⟨err, bad, last⟩ := trace_lift_inv _ _ _ _ a
      obtain ⟨hp, _⟩ := trace_pure_ok_inv _ _ _ _ last
      have eq : err = .Ok verified := (Prod.mk.inj hp).1
      subst err
      exact False.elim (from_residual_not_ok _ _ _ bad)
    rename_i autha
    have hra := try_branch_continue_inv ra autha brancha
    subst ra
    obtain ⟨⟨rb, ub⟩, lb, hostb, b⟩ := trace_bind_inv _ _ _ _ b
    cases ub
    obtain ⟨cfb, branchb, b⟩ := trace_lift_inv _ _ _ _ b
    cases cfb
    case Break res =>
      obtain ⟨err, bad, last⟩ := trace_lift_inv _ _ _ _ b
      obtain ⟨hp, _⟩ := trace_pure_ok_inv _ _ _ _ last
      have eq : err = .Ok otherVerified := (Prod.mk.inj hp).1
      subst err
      exact False.elim (from_residual_not_ok _ _ _ bad)
    rename_i authb
    have hrb := try_branch_continue_inv rb authb branchb
    subst rb
    have ha : la = l2 := by
      revert a
      repeat' first
        | (apply plain_bind_log; intro y)
        | casesm core.ops.control_flow.ControlFlow _ _
        | apply plain_log
    have hb : lb = otherOut := by
      revert b
      repeat' first
        | (apply plain_bind_log; intro y)
        | casesm core.ops.control_flow.ControlFlow _ _
        | apply plain_log
    rw [← ha, ← hb]
    exact host_slot_sites (ha := hosta) (hb := hostb)
  | some idx =>
    rw [hi] at a b
    dsimp only at a b
    obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
    obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
    cases Result.ok_injective (hx.symm.trans hy)
    obtain ⟨x, hx, a⟩ := trace_lift_inv _ _ _ _ a
    obtain ⟨y, hy, b⟩ := trace_lift_inv _ _ _ _ b
    cases Result.ok_injective (hx.symm.trans hy)
    obtain ⟨⟨ra, ua⟩, la, hosta, a⟩ := trace_bind_inv _ _ _ _ a
    cases ua
    obtain ⟨cfa, brancha, a⟩ := trace_lift_inv _ _ _ _ a
    cases cfa
    case Break res =>
      obtain ⟨err, bad, last⟩ := trace_lift_inv _ _ _ _ a
      obtain ⟨hp, _⟩ := trace_pure_ok_inv _ _ _ _ last
      have eq : err = .Ok verified := (Prod.mk.inj hp).1
      subst err
      exact False.elim (from_residual_not_ok _ _ _ bad)
    rename_i autha
    have hra := try_branch_continue_inv ra autha brancha
    subst ra
    obtain ⟨⟨rb, ub⟩, lb, hostb, b⟩ := trace_bind_inv _ _ _ _ b
    cases ub
    obtain ⟨cfb, branchb, b⟩ := trace_lift_inv _ _ _ _ b
    cases cfb
    case Break res =>
      obtain ⟨err, bad, last⟩ := trace_lift_inv _ _ _ _ b
      obtain ⟨hp, _⟩ := trace_pure_ok_inv _ _ _ _ last
      have eq : err = .Ok otherVerified := (Prod.mk.inj hp).1
      subst err
      exact False.elim (from_residual_not_ok _ _ _ bad)
    rename_i authb
    have hrb := try_branch_continue_inv rb authb branchb
    subst rb
    have ha : la = l2 := by
      revert a
      repeat' first
        | (apply plain_bind_log; intro y)
        | casesm core.ops.control_flow.ControlFlow _ _
        | apply plain_log
    have hb : lb = otherOut := by
      revert b
      repeat' first
        | (apply plain_bind_log; intro y)
        | casesm core.ops.control_flow.ControlFlow _ _
        | apply plain_log
    rw [← ha, ← hb]
    exact host_slot_sites (ha := hosta) (hb := hostb)
#print axioms verify_slot_sites
end AspisE2E.PortH.RuntimeNP
