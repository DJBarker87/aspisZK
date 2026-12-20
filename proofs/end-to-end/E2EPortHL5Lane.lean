import E2EPortHL5Prim

/-!
# E2EPortHL5Lane: slot results of the lane functions, native and SPL

`SlotOK` is the shape of one slot's contribution to the log and to `created`: either no CPI and `created[j] = none`, or a creation
segment `PrimSeg` on the slot account's key (payer = the payer account) with `created[j]` a copy and the account System-owned with
`data_is_empty` before.  `laneN_shape` / `laneS_shape` prove it for `create_native_initialize_lane_if_needed_v1` and
`create_initialize_lane_if_needed_v1` with the logged runtime.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def SlotOK (sys : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (po : solana_pubkey.Pubkey)
    (payIdx idx nb : Usize) (S : List (CallRecord RS)) (cp : Option account_write.AccountCopyV1) : Prop :=
  (S = [] ∧ cp = none) ∨
  (∃ a pa, cp.isSome = true ∧ Slice.index_usize accounts idx = .ok a ∧ Slice.index_usize accounts payIdx = .ok pa ∧
    PrimSeg sys pa.key a.key (UScalar.cast UScalarTy.U64 nb) po S ∧
    a.owner = sys ∧ solana_account_info.AccountInfo.data_is_empty a = .ok true)

theorem prim_shape' (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {st : LS} {payer : solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey}
    {account sysacct : solana_account_info.AccountInfo} {nb : Usize} {owner : solana_pubkey.Pubkey}
    {seeds : Slice (Slice U8)} {r} {st' : LS}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer po account sysacct nb owner seeds
      = .ok (r, st')) :
    resOk r → ED system payer.key account.key (UScalar.cast UScalarTy.U64 nb) owner st.2 st' ∧
      (account.owner = system ∧ solana_account_info.AccountInfo.data_is_empty account = .ok true) := by
  obtain ⟨rt, L0⟩ := st
  exact prim_shape eqRow hB hSys h

syntax "lcall" : tactic
syntax "lleaf" : tactic

set_option hygiene false in
macro_rules | `(tactic| lcall) => `(tactic| (have hP := prim_shape' eqRow hB hSys hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| lleaf) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   first | exact (hr : False).elim | exact absurd hr (by assumption)))
-- no creation: the log is unchanged
set_option hygiene false in
macro_rules | `(tactic| lleaf) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   exact ⟨[], by simp, fun created hc => by cases hc; exact Or.inl ⟨rfl, rfl⟩⟩))
-- creation
set_option hygiene false in
macro_rules | `(tactic| lleaf) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   obtain ⟨⟨S, hS, hseg⟩, hf1, hf2⟩ := hcur
   exact ⟨S, hS, fun created hc => by
     cases hc
     exact Or.inr ⟨_, _, rfl, by assumption, by assumption, hseg, hf1, hf2⟩⟩))


set_option hygiene false in
macro "lstep" : tactic => `(tactic|
  first
  | lleaf
  | (replace h := bindInv h
     obtain ⟨_a, hm, h⟩ := h
     try (have e := Result.ok_injective hm; subst e)
     try (have e768 := Result.ok_injective (hm.symm.trans AspisE2E.LeafTreeCore.lane_bytes_const_768); subst e768)
     try lcall
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars)
     try (have hcur := hP trivial; clear hP))
  | (split at h; subst_vars; try (have hcur := hP trivial; clear hP))
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 2000000 in
theorem laneN_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st : LS} {r} {st' : LS}
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∃ S, st'.2 = st.2 ++ S ∧ ∀ created, r = .Ok created →
      SlotOK system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX
        (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) 768#usize S created.2 := by
  intro hr
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  repeat' lstep

set_option maxHeartbeats 2000000 in
theorem laneS_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st : LS} {r} {st' : LS}
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∃ S, st'.2 = st.2 ++ S ∧ ∀ created, r = .Ok created →
      SlotOK system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX
        (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane) 768#usize S created.2 := by
  intro hr
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  repeat' lstep


end AspisE2E.PortH.L5
