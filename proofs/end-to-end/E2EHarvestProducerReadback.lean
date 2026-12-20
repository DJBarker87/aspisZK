import E2EHarvestCopyPreservation
import E2EPortHG1MorningInitProducer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig


abbrev ProducerRelation := solana_pubkey.Pubkey → account_write.AccountCopyV1 → CallRecord RS → Prop

/-- Physical observation at the producing call only. The state is computed
from exactly the records preceding that occurrence in the initializer. -/
def ProducerReadbackFor (produces : ProducerRelation) {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    (st : PhysicalAccountState) (log : List (Entry Unit)) : Prop :=
  ∀ earlier record later key copy,
    log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
    produces key copy record →
    let before := fold rows.unsigned rows.signed rows.verifier rows.writePost st (earlier.map Entry.pool)
    let post := poolEffect rows.unsigned rows.signed before record
    (post key).copied_owner = copy.copied_owner ∧
    (post key).copied_data.deref.val.length = copy.copied_data.deref.val.length

abbrev ProducerReadback {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam) :=
  ProducerReadbackFor InitCopyRecord rows

theorem created_readback_from_producers {producer : ProducerRelation}
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    (st : PhysicalAccountState) (calls : List (CallRecord RS))
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost st (calls.map Entry.pool))
    (hok : ∀ e ∈ calls.map Entry.pool, EntryCpiOk e)
    (foreign : ∀ c, Entry.pool c ∈ calls.map Entry.pool → (instruction c).program_id ≠ pool)
    (wr : List (Entry Unit))
    (read : ProducerReadbackFor producer rows st (calls.map Entry.pool ++ wr))
    {ac : Slice solana_account_info.AccountInfo} {cr : pair_forest.InitializeCreatedV1}
    {rent : solana_rent.Rent}
    (checked : pair_forest.require_initialize_accounts_zeroed_v1 pool ac cr rent = .ok (.Ok ()))
    (produced : ∀ (i : Usize) copy, cr.created.val[i.val]? = some (some copy) →
      ∃ account earlier record later, Slice.index_usize ac i = .ok account ∧
        calls = earlier ++ record :: later ∧ producer account.key copy record) :
    CreatedReadbackShape ac cr
      (fold rows.unsigned rows.signed rows.verifier rows.writePost st (calls.map Entry.pool)) := by
  intro i nb hm copy present a hi
  obtain ⟨a', earlier, record, later, ha, split, producer⟩ := produced i copy present
  have eq := Result.ok_injective (ha.symm.trans hi)
  subst a'
  have owner := (init_created_copies_shape rows.eqRow checked i nb hm copy present a hi).1
  refine readback_survives rows st calls hz hok foreign a.key copy owner
    (earlier ++ [record]) later (by rw [split, List.append_assoc]; rfl) ?_
  have immediate := read earlier record (later.map Entry.pool ++ wr) a.key copy
    (by rw [split, List.map_append, List.append_assoc]; rfl) producer
  rw [List.map_append, fold_cat]
  exact immediate

#print axioms created_readback_from_producers
end AspisE2E.PortH.L5
