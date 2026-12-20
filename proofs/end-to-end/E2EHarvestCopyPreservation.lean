import E2EPortHG1MorningInitialReadback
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

/-- A copy checked as Pool-owned only needs physical agreement immediately
after its own CPI. The rest of the initializer CPI log preserves both fields. -/
theorem readback_survives
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    (st : PhysicalAccountState) (calls : List (CallRecord RS))
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost st (calls.map Entry.pool))
    (hok : ∀ e ∈ calls.map Entry.pool, EntryCpiOk e)
    (foreign : ∀ c, Entry.pool c ∈ calls.map Entry.pool → (instruction c).program_id ≠ pool)
    (key : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (owner : copy.copied_owner = pool)
    (earlier suffix : List (CallRecord RS)) (split : calls = earlier ++ suffix)
    (read : let post := fold rows.unsigned rows.signed rows.verifier rows.writePost st (earlier.map Entry.pool)
            (post key).copied_owner = copy.copied_owner ∧
            (post key).copied_data.deref.val.length = copy.copied_data.deref.val.length) :
    let post := fold rows.unsigned rows.signed rows.verifier rows.writePost st (calls.map Entry.pool)
    (post key).copied_owner = copy.copied_owner ∧
    (post key).copied_data.deref.val.length = copy.copied_data.deref.val.length := by
  subst calls
  rw [List.map_append] at hz hok foreign ⊢
  rw [fold_cat]
  have tail := ((zeroAssignCpiLog_append pool rows.unsigned rows.signed rows.verifier
    rows.writePost st _ _).mp hz).2
  obtain ⟨own, data⟩ := (fold_preserves_unwritten_pool_key_ofRow pool rows.unsigned rows.signed
    rows.verifier rows.writePost rows.ownerRow rows.writeFrame _ (suffix.map Entry.pool) key tail
    (fun e he => hok e (List.mem_append_right _ he)) (by
      intro e he
      obtain ⟨call, _, rfl⟩ := List.mem_map.mp he
      exact foreign call (List.mem_append_right _ he))).1 (read.1.trans owner)
  exact ⟨own.trans owner.symm, by rw [data]; exact read.2⟩

#print axioms readback_survives
end AspisE2E.PortH.L5
