import E2EHarvestInitChildren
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



open AspisRefine.BorrowFix1


open AspisE2E.PortH.L5.Sat

/-- The runtime copy contract is applied only to a reached child with
the indices and seeds of this occurrence. -/
def CopyAtInit (children : List Execution21) (i : Nat) (child : Execution21)
    (key : solana_pubkey.Pubkey) (record : CallRecord RS) : Prop :=
  match record with
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds oi ai _ =>
    (∃ account, Slice.index_usize infos ai = .ok account ∧ account.key = key) ∧
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      children i ix infos seeds oi ai child
  | _ => False

theorem readback_of_thread
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {before middle : PhysicalAccountState} {children : List Execution21}
    (log : List (Entry Unit))
    (thread : Thread21 children before middle)
    (matched : List.Forall₂ (initChild rows.unsigned rows.signed) (invokes log) children)
    (copyAt : ∀ earlier record later key copy child,
      log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
      InitCopyRecord key copy record →
      ReachedCall children earlier.length record.instruction record.infos child →
      CopyAtInit children earlier.length child key record) :
    ProducerReadback rows before log := by
  intro earlier record later key copy split source
  have ok : record.succeeded = true := by
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := source
    rfl
  rw [split] at matched
  obtain ⟨child, reached, post⟩ := reached_init_copy (v := rows.verifier) (w := rows.writePost)
    earlier record later thread matched ok
  have atCall := copyAt earlier record later key copy child split source reached
  obtain ⟨b, a, instr, infos, seeds, owner, rfl, raw, _⟩ := source
  obtain ⟨⟨account, index, eq⟩, contract⟩ := atCall
  have observed := contract reached owner copy account raw index
  rw [eq, post] at observed
  rw [← observed]
  exact ⟨rfl, rfl⟩

theorem readback_of_reached_occurrences
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {atom invoke} {ix accounts signers before after success body}
    (log : List (Entry Unit))
    (valid : (Execution21.call ix accounts signers before after success body).Valid atom invoke)
    (order : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (matched : List.Forall₂ (initChild rows.unsigned rows.signed) (invokes log) (directCalls22 body))
    (copyAt : ∀ earlier record later key copy child,
      log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
      InitCopyRecord key copy record →
      ReachedCall (directCalls22 body) earlier.length record.instruction record.infos child →
      CopyAtInit (directCalls22 body) earlier.length child key record) :
    ProducerReadback rows before log := by
  obtain ⟨suffix, ordered⟩ := order
  obtain ⟨middle, thread⟩ := rootChildren_thread valid ordered
  exact readback_of_thread rows log thread matched copyAt

#print axioms readback_of_thread
#print axioms readback_of_reached_occurrences
end AspisE2E.PortH.L5
