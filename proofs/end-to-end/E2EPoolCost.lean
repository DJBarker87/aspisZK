import E2EPoolCostProofs
import E2EPoolCostAudit
import E2EExtractorCost

/-!
# E2EPoolCost — Poseidon2 query cost of the Aeneas-extracted Pool (M-F1-7 Phase E, task POOLCOST)

The counted mirrors (`E2EPoolCostMirrors`, generated from the extracted `AspisX2.Funs`) execute the
SAME text as the extracted Pool code; the only counter increment is `tick`, executed by the mirror of
`aspis_statement.poseidon2.permute_optimized_untraced` (one call of the real permutation function).
`E2EPoolCostProofs` proves `SimCost` for every definition on the Poseidon2 path: whenever the
ORIGINAL returns `ok a`, the mirror returns `ok (a, s')` with the same `a` and `s' ≤ s + N`.
`E2EPoolCostAudit` checks mechanically that the mirrors cover exactly the definitions reaching the
permutation.

Per-instruction counts (proved upper bounds, under the adopted slice-iterator projection contract
`FieldProjection2 view`, needed only for the note commitment's chunk iteration):

| entry point | bound |
|---|---|
| `merkle_node_compress_v3`, `pool_v1_tree_parent` | 1 |
| `note_commitment` (18 field words, 3 chunks of 8) | 3 |
| `pool_v1_pair_forest_global_root_v1` | 7 |
| `process_pair_forest_checkpoint_with_runtime_v1` | 7 |
| `process_pair_forest_deposit_with_runtime_v1` | 64 = 20 + 3 + 1 + 20 + 20 |
| `process_pair_forest_initialize_with_runtime_v1`, `..native_initialize..` | 0 |
| `processor.process_instruction` (all instruction kinds) | 64 |
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace AspisE2E.PoolCost

open AspisX2 Aeneas Aeneas.Std Result ControlFlow Error
open AspisContracts.CoreSliceIteratorModel

/-- One accepted execution of the Pool entry point `processor.process_instruction`. -/
structure PoolRun where
  program_id : solana_pubkey.Pubkey
  accounts : Slice solana_account_info.AccountInfo
  data : Slice Std.U8
  result : core.result.Result Unit solana_program_error.ProgramError
  accepted : processor.process_instruction program_id accounts data = Result.ok result

/-- The counted mirror, started at count `0`, returns the same result with some final count `≤ 64`. -/
theorem pool_run_cost (view : FieldView2) (proj : FieldProjection2 view) (r : PoolRun) :
    ∃ n : Nat, (C.processor.process_instruction r.program_id r.accounts r.data).run 0
      = Result.ok (r.result, n) ∧ n ≤ 64 := by
  obtain ⟨s', h1, h2⟩ := sim_processor_process_instruction view proj r.program_id r.accounts r.data
    0 r.result r.accepted
  exact ⟨s', h1, by omega⟩

/-- The number of permutation calls of the real Pool code on an accepted run (the count of the
counted mirror run from `0`, which is uniquely determined). -/
def PoolRun.count (view : FieldView2) (proj : FieldProjection2 view) (r : PoolRun) : Nat :=
  Classical.choose (pool_run_cost view proj r)

theorem PoolRun.count_spec (view : FieldView2) (proj : FieldProjection2 view) (r : PoolRun) :
    (C.processor.process_instruction r.program_id r.accounts r.data).run 0
      = Result.ok (r.result, r.count view proj) :=
  (Classical.choose_spec (pool_run_cost view proj r)).1

theorem PoolRun.count_le (view : FieldView2) (proj : FieldProjection2 view) (r : PoolRun) :
    r.count view proj ≤ 64 :=
  (Classical.choose_spec (pool_run_cost view proj r)).2

/-- Accounting of the reduction `B = (A, Pool, E)` over `k` committed transactions: the extractor's
instrumented count on each accepted spend (`E2EExtractorCost`), the counted Pool execution of each
committed transaction, and the single modelling hypothesis `total_le`:

* `total_le` : the reduction's Poseidon2 oracle queries `Q_P_tot` do not exceed the adversary's
  `Q_P` plus the permutation calls executed by the extractor and by the Pool on the committed
  transactions (the reduction answers every permutation call of the real code by at most one oracle
  query and makes no other queries).

The Pool term is now computed from the executions (`PoolRun.count`) and bounded (`count_le`); it is
no longer an assumed field. -/
structure ReductionQueryAccountV2 (view : FieldView2) (proj : FieldProjection2 view)
    (Q_P k Q_P_tot : Nat) where
  inst : Fin k → ExtractorCost.SpendInstance
  pool : Fin k → PoolRun
  total_le : Q_P_tot ≤ Q_P + (∑ i, (inst i).countBounded.1) + ∑ i, (pool i).count view proj

theorem ReductionQueryAccountV2.bound {view : FieldView2} {proj : FieldProjection2 view}
    {Q_P k Q_P_tot : Nat} (a : ReductionQueryAccountV2 view proj Q_P k Q_P_tot) :
    Q_P_tot ≤ Q_P + 8064 * k := by
  have h1 := ExtractorCost.extractor_total_le k a.inst
  have h2 : (∑ i, (a.pool i).count view proj) ≤ ∑ _i : Fin k, 64 :=
    Finset.sum_le_sum fun i _ => (a.pool i).count_le view proj
  have h3 : (∑ _i : Fin k, 64) = 64 * k := by simp [mul_comm]
  have := a.total_le
  omega

/-- The campaign-level shape used by `E2ECampaignConservation` (`8081 ≥ 8064`). -/
theorem ReductionQueryAccountV2.bound_8081 {view : FieldView2} {proj : FieldProjection2 view}
    {Q_P k Q_P_tot : Nat} (a : ReductionQueryAccountV2 view proj Q_P k Q_P_tot) :
    Q_P_tot ≤ Q_P + 8081 * k := by
  have := a.bound
  omega

/-- Existential packaging used by the campaign theorems: some projection view of the (adopted)
slice-iterator contract and a reduction account for it. -/
def QueryAccount (Q_P k Q_P_tot : Nat) : Prop :=
  ∃ (view : FieldView2) (proj : FieldProjection2 view),
    Nonempty (ReductionQueryAccountV2 view proj Q_P k Q_P_tot)

theorem QueryAccount.bound {Q_P k Q_P_tot : Nat} (h : QueryAccount Q_P k Q_P_tot) :
    Q_P_tot ≤ Q_P + 8064 * k := by
  obtain ⟨view, proj, ⟨a⟩⟩ := h
  exact a.bound

#print axioms pool_run_cost
#print axioms PoolRun.count_le
#print axioms ReductionQueryAccountV2.bound
#print axioms QueryAccount.bound
#print axioms sim_processor_process_instruction
#print axioms sim_pair_forest_process_pair_forest_deposit_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_initialize_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_native_initialize_with_runtime_v1
#print axioms sim_aspis_statement_spend_note_commitment
#print axioms sim_aspis_statement_pool_v1_format_pool_v1_tree_parent
#print axioms sim_pair_forest_pool_v1_pair_forest_global_root_v1

end AspisE2E.PoolCost
