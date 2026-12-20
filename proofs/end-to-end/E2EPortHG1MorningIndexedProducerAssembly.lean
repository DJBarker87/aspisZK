import E2EPortHG1MorningIndexedProducerList

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private theorem init_lane_position (lane : Usize) (small : lane.val < 8) :
    (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val = lane.val + 1 := by
  have one : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX.val = 1 := by
    unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
    rfl
  have ample : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
  rw [Usize.wrapping_add_val_eq, one, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem init_lane_pos_at (lane : Usize) (size : Nat) (small : lane.val < 8)
    (position : lane.val + 1 = size) :
    (Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val = size :=
  (init_lane_position lane small).trans position

open Lean Elab Tactic Meta

/- Select the step by the exact head of the extracted call, avoiding
unfolding unrelated routines during proof search. -/
set_option hygiene false in
elab "captureIndexedInitCopyCall" hRead:ident : tactic => withoutRecover <| withMainContext do
  let read ← getLocalDeclFromUserName hRead.getId
  let eqn ← instantiateMVars read.type
  let head := eqn.getAppArgs[1]!.getAppFn.constName?
  match head with
  | some ``pair_forest.create_native_initialize_lane_if_needed_v1 =>
    evalTactic (← `(tactic|
      first
      | have hP := native_lane_indexed_copies_step clone (run := $hRead) hcur (init_lane_pos_at _ _ (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; rfl))
      | have hP := native_lane_indexed_copies_step clone (run := $hRead) (produced_indexed_init_copy_none accounts _) (init_lane_pos_at _ _ (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; rfl))))
  | some ``pair_forest.create_initialize_lane_if_needed_v1 =>
    evalTactic (← `(tactic|
      first
      | have hP := spl_lane_indexed_copies_step clone (run := $hRead) hcur (init_lane_pos_at _ _ (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; rfl))
      | have hP := spl_lane_indexed_copies_step clone (run := $hRead) (produced_indexed_init_copy_none accounts _) (init_lane_pos_at _ _ (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; rfl))))
  | some ``processor.create_or_allocate_pda_copy_owner_and_account_v1 =>
    evalTactic (← `(tactic| have hP := master_indexed_producer_step clone (accounts := accounts) (run := $hRead) (by assumption)))
  | some ``processor.initialize_native_vault_account =>
    evalTactic (← `(tactic| have hP := fun hr => hcur.prefix
      (processor_initialize_native_vault_account_pres (logPrefixPres solana _) (List.prefix_refl _) $hRead hr)))
  | some ``processor.initialize_vault_account =>
    evalTactic (← `(tactic| have hP := fun hr => hcur.prefix
      (processor_initialize_vault_account_pres (logPrefixPres solana _) (List.prefix_refl _) $hRead hr)))
  | some ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch =>
    evalTactic (← `(tactic| rcases branchInv _ _ $hRead with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩))
  | some ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual =>
    evalTactic (← `(tactic| have hnr := fromResidualNotOk _ _ _ $hRead))
  | _ => throwError "No initializer copy or vault call"

set_option hygiene false in
macro "captureIndexedInitCopyLeaf" : tactic => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   first
   | exact (hr : False).elim
   | exact absurd hr (by assumption)
   | contradiction
   | (simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at *
      subst_vars
      exact ⟨_, rfl, _, hcur, rfl⟩)))

set_option hygiene false in
elab "captureIndexedInitCopyReturn" hRead:ident : tactic => withoutRecover <| withMainContext do
  let read ← getLocalDeclFromUserName hRead.getId
  let eqn ← instantiateMVars read.type
  unless eqn.getAppArgs[1]!.getAppFn == eqn.getAppArgs[2]!.getAppFn do
    throwError "This initializer equation still has an unevaluated step"
  evalTactic (← `(tactic| captureIndexedInitCopyLeaf))

set_option hygiene false in
elab "captureIndexedInitCopyBind" hRead:ident : tactic => withoutRecover <| withMainContext do
  let read ← getLocalDeclFromUserName hRead.getId
  let eqn ← instantiateMVars read.type
  unless eqn.getAppArgs[1]!.getAppFn.isConstOf ``Aeneas.Std.bind do
    throwError "This initializer step is not a bind"
  evalTactic (← `(tactic| replace h := bindInv $hRead))

set_option hygiene false in
macro "captureIndexedInitAdvance" : tactic => `(tactic|
  first
  | (replace hcur := hP trivial _ rfl; clear hP)
  | (replace hcur := hP trivial; clear hP))

set_option hygiene false in
macro "captureIndexedInitCopyStep" : tactic => `(tactic|
  first
  | captureIndexedInitCopyReturn h
  | (captureIndexedInitCopyBind h
     obtain ⟨_a, hm, h⟩ := h
     try captureIndexedInitCopyCall hm
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩; subst hxy)
     try captureIndexedInitAdvance)
  | (split at h; subst_vars; try captureIndexedInitAdvance)
  | (dsimp only [Aeneas.Std.uncurry] at h; try captureIndexedInitAdvance))

set_option maxHeartbeats 260000 in
theorem native_init_copies_indexed
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} (rent : solana_rent.Rent) {rt : RS} {answer} {st' : LS}
    (h : pair_forest.create_native_initialize_accounts_v1 (logged solana) pool accounts plan rent (rt, []) = .ok (answer, st')) :
    resOk answer → ∃ cr, answer = .Ok cr ∧ ∃ copies, IndexedInitCopiesProduced accounts copies st'.2 ∧ cr.created.val = copies := by
  intro hr
  have hcur := produced_indexed_init_copies_nil accounts []
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  repeat' captureIndexedInitCopyStep

set_option maxHeartbeats 260000 in
theorem spl_init_copies_indexed
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {rt : RS} {answer} {st' : LS}
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (rt, []) = .ok (answer, st')) :
    resOk answer → ∃ cr, answer = .Ok cr ∧ ∃ copies, IndexedInitCopiesProduced accounts copies st'.2 ∧ cr.created.val = copies := by
  intro hr
  have hcur := produced_indexed_init_copies_nil accounts []
  unfold pair_forest.create_initialize_accounts_v1 at h
  repeat' captureIndexedInitCopyStep

#print axioms native_init_copies_indexed
#print axioms spl_init_copies_indexed
end AspisE2E.PortH.L5
