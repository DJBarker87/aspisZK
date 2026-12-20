import E2EPortHL5SatBridge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable

namespace Nine.Input
variable {n : Nine} (x : Input n)

structure PdaFlags (a : AI) : Prop where
  writable : a.is_writable = true
  signer : a.is_signer = false
  executable : a.executable = false

/-- Address, metadata and balance observations for the selected native plan. -/
structure Addresses : Prop where
  master : pair_forest.pool_v1_pair_forest_master_address n.pool x.mint =
    .ok (x.plan.expected_master, x.plan.master_bump)
  lane : ∀ i : Fin 8, pair_forest.pool_v1_pair_forest_lane_address n.pool x.plan.expected_master
    (U8.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok (.Ok ((n.atLane i).key, x.bump i))
  vaultKey : ∃ b, vault.pool_v1_native_vault_address n.pool x.plan.expected_master = .ok (x.va.key, b)
  masterFlags : PdaFlags x.ma
  laneFlags : ∀ i, PdaFlags (x.la i)
  vaultFlags : PdaFlags x.va
  owned : x.va.owner = n.pool
  noData : solana_account_info.AccountInfo.data_is_empty x.va = .ok true
  balance : ∃ a m, solana_account_info.AccountInfo.impl.lamports x.va = .ok a ∧
    solana_rent.Rent.minimum_balance x.rent 0#usize = .ok m ∧ ¬ a < m

theorem fresh_plan {idx : Usize} {a : AI} {seed : Signer} {f : Fixture}
    (hf : f ∈ n.jobs) (h : n.Selected x.accounts x.pa x.sy x.cells idx seed f a)
    (flags : PdaFlags a) (bytes : Usize) :
    processor.plan_fresh_program_pda a n.pool f.key bytes = .ok (.Ok .CreateOrAllocateSystemOwned) := by
  have e := x.emptyTargets f hf
  have ho := x.owners _ _ h.entry
  have ed := x.entryData _ _ h.entry
  rw [h.key, e] at ho ed
  change a.owner = n.sys at ho
  have he : solana_account_info.AccountInfo.data_is_empty a = .ok true := by
    rw [h.data, ed]
    have hzero : (empty n.sys).copied_data.deref.val = [] := n.first.before_empty f.key
    rw [hzero]; simp
  have eq := x.paFlags.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eq
  simp [processor.plan_fresh_program_pda, h.key, flags.executable, flags.signer, flags.writable,
    ho, x.paFlags.id, n.diff, he, eq, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, bind_ok]

variable (p : x.Addresses)
include p

theorem vault_plan :
    processor.plan_native_vault_initialization n.pool x.plan.expected_master x.va x.rent =
      .ok (.Ok .InitializedEmpty) := by
  obtain ⟨b, hb⟩ := p.vaultKey
  obtain ⟨a, m, ha, hm, h⟩ := p.balance
  change ¬ a.val < m.val at h
  have eq := x.paFlags.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eq
  simp [processor.plan_native_vault_initialization, processor.require_initialized_native_vault,
    hb, p.vaultFlags.executable, p.vaultFlags.signer, p.vaultFlags.writable,
    p.owned, x.paFlags.id, Ne.symm n.diff, p.noData, ha, hm, h, eq, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.uncurry]

theorem lane_plan (i : Fin 8) :
    pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la i)
        (U8.ofNatCore i.val (by have := i.isLt; scalar_tac)) =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump i)) := by
  have h := x.fresh_plan (n.atLane_mem i) (x.laneInput i) (p.laneFlags i) 768#usize
  simp only [pair_forest.plan_initialize_lane_v1, p.lane i, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.uncurry, AspisE2E.LeafTreeCore.lane_bytes_const_768, h]

omit p in
private theorem eight_eq {α : Type} (f : Fin 8 → α) (v : Array α 8#usize)
    (h : ∀ i, Array.index_usize v (laneId i) = .ok (f i)) :
    Array.make 8#usize [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] = v := by
  apply Aeneas.Std.Array.ext
  rw [Array.make_val]
  have hv : v.val.length = 8 := v.property
  apply List.ext_getElem
  · rw [hv]; rfl
  · intro i _ hi
    have hi8 : i < 8 := by omega
    have e := h ⟨i, hi8⟩
    have idval : (laneId ⟨i, hi8⟩).val = i := rfl
    simp only [Array.index_usize, Array.getElem?_Usize_eq, idval,
      List.getElem?_eq_getElem hi, ok.injEq] at e
    rw [e]
    interval_cases i <;> rfl

theorem planner :
    pair_forest.plan_native_initialize_accounts_v1 n.pool x.accounts x.rent = .ok (.Ok x.plan) := by
  have hm : processor.plan_fresh_program_pda x.ma n.pool x.plan.expected_master 384#usize =
      .ok (.Ok .CreateOrAllocateSystemOwned) := by
    rw [x.expected]
    exact x.fresh_plan (f := n.first) (List.mem_cons_self ..) x.masterInput p.masterFlags _
  have a0 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize) = .ok (x.la 0) := (x.laneInput 0).entry
  have l0 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 0) 0#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 0)) := x.lane_plan p 0
  have a1 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize) = .ok (x.la 1) := (x.laneInput 1).entry
  have l1 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 1) 1#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 1)) := x.lane_plan p 1
  have a2 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize) = .ok (x.la 2) := (x.laneInput 2).entry
  have l2 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 2) 2#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 2)) := x.lane_plan p 2
  have a3 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize) = .ok (x.la 3) := (x.laneInput 3).entry
  have l3 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 3) 3#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 3)) := x.lane_plan p 3
  have a4 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize) = .ok (x.la 4) := (x.laneInput 4).entry
  have l4 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 4) 4#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 4)) := x.lane_plan p 4
  have a5 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize) = .ok (x.la 5) := (x.laneInput 5).entry
  have l5 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 5) 5#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 5)) := x.lane_plan p 5
  have a6 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize) = .ok (x.la 6) := (x.laneInput 6).entry
  have l6 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 6) 6#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 6)) := x.lane_plan p 6
  have a7 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize) = .ok (x.la 7) := (x.laneInput 7).entry
  have l7 : pair_forest.plan_initialize_lane_v1 n.pool x.plan.expected_master (x.la 7) 7#u8 =
      .ok (.Ok (.CreateOrAllocateSystemOwned, x.bump 7)) := x.lane_plan p 7
  simp only [pair_forest.plan_native_initialize_accounts_v1, x.masterInput.entry, x.vaAt,
    x.native, p.master, Aeneas.Std.uncurry, bind_ok, lift,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    hm, core.result.Result.Insts.CoreOpsTry.branch, x.vault_plan p,
    a0,l0,a1,l1,a2,l2,a3,l3,a4,l4,a5,l5,a6,l6,a7,l7]
  rw [eight_eq x.bump _ x.bumps, eight_eq (fun _ => processor.FreshPdaPreparationV1.CreateOrAllocateSystemOwned) _ x.lanePrep,
      ← x.masterPrep, ← x.vaultPrep]

#print axioms planner
end Nine.Input
end AspisE2E.PortH.L5.Sat
